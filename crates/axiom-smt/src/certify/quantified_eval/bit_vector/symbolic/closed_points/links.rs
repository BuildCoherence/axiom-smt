//! Propose projections for closed forall-exists implications. Match outputs
//! linked by an equality, then walk their defining expressions backwards.
//! The guess has no proof status. The caller checks the original matrix.

use super::*;
use crate::query::quantified::OriginalQueryView;
use crate::term::quantified::{OriginalNodeId as Id, OriginalNodeView};
use crate::term::BitVectorOperator;

struct Search<'a> {
    snapshot: &'a QuerySnapshot,
    view: OriginalQueryView<'a>,
    control: &'a CheckControl,
    left: usize,
    universal: usize,
    alias: Vec<usize>,
    definitions: Vec<Option<Id>>,
    assignments: Vec<Option<usize>>,
    trail: Vec<usize>,
}

impl<'a> Search<'a> {
    fn node(&mut self, id: Id) -> Option<OriginalNodeView<'a>> {
        self.left = self.left.checked_sub(1)?;
        self.control.poll().ok()?;
        self.view.node(id).ok()
    }

    fn variable(&self, kind: OriginalKind) -> Option<usize> {
        let OriginalKind::Bound(index) = kind else {
            return None;
        };
        let position = self.alias.len().checked_sub(index as usize + 1)?;
        Some(self.alias[position])
    }

    fn equations(&mut self, root: Id, alternatives: &mut Vec<Id>) -> Option<Vec<(Id, Id)>> {
        let mut stack = vec![root];
        let mut pairs = Vec::new();
        while let Some(id) = stack.pop() {
            let node = self.node(id)?;
            if node.arguments.len() > self.left.saturating_sub(stack.len()) {
                return None;
            }
            match node.kind {
                OriginalKind::Ground(Operator::And) => stack.extend(node.arguments.iter().rev()),
                OriginalKind::Ground(Operator::Or) if alternatives.is_empty() => {
                    alternatives.push(id);
                }
                OriginalKind::Ground(Operator::Equal) => {
                    let &[a, b] = node.arguments else { return None };
                    pairs.push((a, b));
                }
                _ => return None,
            }
        }
        Some(pairs)
    }

    fn undo(&mut self, start: usize) {
        while self.trail.len() > start {
            if let Some(index) = self.trail.pop() {
                self.assignments[index] = None;
            }
        }
    }

    fn relate(&mut self, inner: Id, outer: Id, depth: usize) -> Option<()> {
        if depth > 48 {
            return None;
        }
        let a = self.node(inner)?;
        let b = self.node(outer)?;
        if a.sort != b.sort {
            return None;
        }
        if let Some(i) = self.variable(a.kind) {
            let j = self.variable(b.kind)?;
            if i < self.universal || j >= self.universal {
                return None;
            }
            if let Some(known) = self.assignments[i] {
                return (known == j).then_some(());
            }
            self.assignments[i] = Some(j);
            self.trail.push(i);
            if let Some(lhs) = self.definitions[i] {
                self.relate(lhs, self.definitions[j]?, depth + 1)?;
            }
            return Some(());
        }
        let OriginalKind::Ground(op) = a.kind else {
            return None;
        };
        if a.kind != b.kind || a.arguments.len() != b.arguments.len() {
            return None;
        }
        let before = self.trail.len();
        if a.arguments
            .iter()
            .zip(b.arguments)
            .all(|(&x, &y)| self.relate(x, y, depth + 1).is_some())
        {
            return Some(());
        }
        let Operator::BitVector(op) = op else {
            return None;
        };
        if a.arguments.len() != 2
            || !matches!(
                self.snapshot.bit_vector_descriptor(op)?.operator,
                Some(
                    BitVectorOperator::Add
                        | BitVectorOperator::AndBits
                        | BitVectorOperator::Multiply
                )
            )
        {
            return None;
        }
        self.undo(before);
        self.relate(a.arguments[0], b.arguments[1], depth + 1)?;
        self.relate(a.arguments[1], b.arguments[0], depth + 1)
    }

    fn run(&mut self, body: Id) -> Option<Vec<Option<usize>>> {
        let node = self.node(body)?;
        let &[premise, conclusion] = node.arguments else {
            return None;
        };
        if node.kind != OriginalKind::Ground(Operator::Implies) {
            return None;
        }
        let mut choices = Vec::new();
        let mut equations = self.equations(premise, &mut Vec::new())?;
        equations.extend(self.equations(conclusion, &mut choices)?);
        if choices.is_empty() {
            return None;
        }
        // Coalesce variable aliases before indexing either side's definitions.
        for &(a, b) in &equations {
            let (a, b) = (self.node(a)?, self.node(b)?);
            if let (Some(x), Some(y)) = (self.variable(a.kind), self.variable(b.kind)) {
                if (x < self.universal) != (y < self.universal) {
                    return None;
                }
                for v in &mut self.alias {
                    if *v == x {
                        *v = y;
                    }
                }
            }
        }
        for (a, b) in equations {
            let (x, y) = (self.node(a)?, self.node(b)?);
            match (self.variable(x.kind), self.variable(y.kind)) {
                (Some(i), None) => self.definitions[i] = Some(b),
                (None, Some(j)) => self.definitions[j] = Some(a),
                _ => {}
            }
        }
        // The reader can lower a disjunction to a chain of binary nodes.
        while let Some(choice) = choices.pop() {
            let node = self.node(choice)?;
            if node.kind == OriginalKind::Ground(Operator::Or) {
                if node.arguments.len() > self.left.saturating_sub(choices.len()) {
                    return None;
                }
                choices.extend(node.arguments.iter().rev());
                continue;
            }
            self.undo(0);
            let pairs = self.equations(choice, &mut Vec::new())?;
            if pairs
                .iter()
                .all(|&(a, b)| self.relate(a, b, 0).is_some() || self.relate(b, a, 0).is_some())
                && !self.trail.is_empty()
            {
                return Some(self.alias.iter().map(|&i| self.assignments[i]).collect());
            }
        }
        None
    }
}

pub(super) fn propose(
    snapshot: &QuerySnapshot,
    prefix: &Prefix,
    control: &CheckControl,
    remaining: &mut usize,
) -> Option<Vec<Option<usize>>> {
    let OriginalFormulaRef::Syntax(body) = prefix.body else {
        return None;
    };
    let count = prefix.binders.len();
    if count > 256 {
        return None;
    }
    let bound = (*remaining).min(8192);
    let mut search = Search {
        snapshot,
        view: snapshot.original_view().ok()?,
        control,
        left: bound,
        universal: prefix
            .binders
            .iter()
            .take_while(|(_, exists)| !exists)
            .count(),
        alias: (0..count).collect(),
        definitions: vec![None; count],
        assignments: vec![None; count],
        trail: Vec::new(),
    };
    let result = search.run(body);
    *remaining -= bound - search.left;
    result
}
