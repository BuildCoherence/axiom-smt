use super::prepare::Prepared;
use super::signature::DeclaredSort;
use super::{
    BoundAtom, Input, InputBase, InputChoice, InputConstructor, InputProjection, InputTerm,
    InputTester, Run,
};
use crate::check_control::CheckControl;
use crate::engine::euf::{FuncId, NodeId};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{AtomId, AtomKind, IrArena, IrId};
use crate::engine::lit::{Lit, Var};
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::{Combined, TheoryHub};
use crate::query::SnapshotDeclaration;
use crate::term::{Context, Declaration, Operator, Term};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BooleanOperation {
    Not,
    And,
    Or,
    Xor,
    Implies,
    Ite,
}

struct Gate {
    operation: BooleanOperation,
    output: Lit,
    arguments: Vec<Lit>,
    clauses: Vec<Vec<Lit>>,
}

struct Plan<'a> {
    context: &'a mut Context,
    control: &'a CheckControl,
    budget: usize,
    arena: IrArena,
    terms: Vec<InputTerm>,
    by_term: FxHashMap<Term, IrId>,
    by_id: FxHashMap<IrId, usize>,
    atoms: Vec<BoundAtom>,
    atoms_by_id: FxHashMap<AtomId, usize>,
    literals: FxHashMap<IrId, Lit>,
    observed: FxHashSet<IrId>,
    gates: Vec<Gate>,
    clauses: Vec<Vec<Lit>>,
    variables: u32,
    true_term: Term,
    false_term: Term,
}

impl<'a> Plan<'a> {
    fn new(
        context: &'a mut Context,
        control: &'a CheckControl,
        budget: usize,
    ) -> Result<Self, String> {
        let true_term = context.bool_const(true).map_err(|e| format!("{e:?}"))?;
        let false_term = context.bool_const(false).map_err(|e| format!("{e:?}"))?;
        let arena = IrArena::try_new(context.bool_sort()).map_err(|e| format!("{e:?}"))?;
        Ok(Self {
            context,
            control,
            budget,
            arena,
            terms: Vec::new(),
            by_term: FxHashMap::default(),
            by_id: FxHashMap::default(),
            atoms: Vec::new(),
            atoms_by_id: FxHashMap::default(),
            literals: FxHashMap::default(),
            observed: FxHashSet::default(),
            gates: Vec::new(),
            clauses: Vec::new(),
            variables: 0,
            true_term,
            false_term,
        })
    }

    fn capture(&mut self, root: Term) -> Result<IrId, String> {
        let mut pending = vec![(root, false)];
        while let Some((term, ready)) = pending.pop() {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            if self.by_term.contains_key(&term) {
                continue;
            }
            let view = self.context.term(term).map_err(|e| format!("{e:?}"))?;
            let arguments: Vec<_> = view.arguments().collect();
            if !ready {
                pending.push((term, true));
                pending.extend(arguments.iter().rev().map(|&child| (child, false)));
                continue;
            }
            if self.terms.len() >= self.budget {
                return Err(format!("encoding term bound {}", self.budget));
            }
            let operator = view.operator;
            let sort = view.sort;
            let arguments: Vec<_> = arguments.iter().map(|term| self.by_term[term]).collect();
            let signature = if let Operator::Apply(declaration) = operator {
                let view = self
                    .context
                    .declaration(declaration)
                    .map_err(|e| format!("{e:?}"))?;
                Some(SnapshotDeclaration {
                    name: view.name.into(),
                    arguments: view.arguments.to_vec(),
                    result: view.result,
                })
            } else {
                None
            };
            let id = self
                .arena
                .intern_captured(term, operator, sort, &arguments, signature.as_ref())
                .map_err(|e| format!("{e:?}"))?;
            self.by_term.insert(term, id);
            self.by_id.insert(id, self.terms.len());
            self.terms.push(InputTerm {
                id,
                term,
                sort,
                operator,
                arguments,
            });
        }
        Ok(self.by_term[&root])
    }

    fn atom(&mut self, id: AtomId) -> Result<Lit, String> {
        if let Some(&index) = self.atoms_by_id.get(&id) {
            return Ok(self.atoms[index].lit);
        }
        let kind = self.arena.atom(id).map_err(|e| format!("{e:?}"))?;
        let lit = Var(self.variables).pos();
        self.variables = self
            .variables
            .checked_add(1)
            .ok_or("SAT variable capacity")?;
        self.atoms_by_id.insert(id, self.atoms.len());
        self.atoms.push(BoundAtom { id, kind, lit });
        Ok(lit)
    }

    fn literal(&mut self, id: IrId) -> Result<Lit, String> {
        if let Some(&lit) = self.literals.get(&id) {
            return Ok(lit);
        }
        let term = &self.terms[self.by_id[&id]];
        let operator = term.operator;
        let arguments = term.arguments.clone();
        let lit = match operator {
            Operator::Distinct
                if arguments.len() == 2
                    && !self.observed.contains(&id)
                    && arguments
                        .iter()
                        .all(|id| self.terms[self.by_id[id]].arguments.is_empty()) =>
            {
                let atom = self
                    .arena
                    .intern_equality_atom(arguments[0], arguments[1])
                    .map_err(|e| format!("{e:?}"))?;
                !self.atom(atom)?
            }
            Operator::BoolConst(false) => {
                let true_id = self.by_term[&self.true_term];
                !self.literal(true_id)?
            }
            Operator::Equal if arguments.len() == 2 => {
                let atom = self
                    .arena
                    .intern_equality_atom(arguments[0], arguments[1])
                    .map_err(|e| format!("{e:?}"))?;
                self.atom(atom)?
            }
            _ => {
                let atom = self
                    .arena
                    .intern_boolean_atom(id)
                    .map_err(|e| format!("{e:?}"))?;
                self.atom(atom)?
            }
        };
        self.literals.insert(id, lit);
        Ok(lit)
    }

    fn equality(&mut self, left: Term, right: Term) -> Result<(AtomId, Lit), String> {
        let term = self
            .context
            .equal(left, right)
            .map_err(|e| format!("{e:?}"))?;
        let id = self.capture(term)?;
        let a = self.by_term[&left];
        let b = self.by_term[&right];
        let atom = self
            .arena
            .intern_equality_atom(a, b)
            .map_err(|e| format!("{e:?}"))?;
        let lit = self.atom(atom)?;
        self.literals.insert(id, lit);
        Ok((atom, lit))
    }

    fn gate(&mut self, operation: BooleanOperation, output: Lit, arguments: Vec<Lit>) {
        let clauses = gate_clauses(operation, output, &arguments);
        self.clauses.extend(clauses.iter().cloned());
        self.gates.push(Gate {
            operation,
            output,
            arguments,
            clauses,
        });
    }

    fn boolean_definitions(&mut self) -> Result<(), String> {
        self.observed = self
            .terms
            .iter()
            .flat_map(|term| term.arguments.iter().copied())
            .collect();
        let mut index = 0;
        while index < self.terms.len() {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            let data = &self.terms[index];
            let id = data.id;
            let term = data.term;
            let operator = data.operator;
            let arguments = data.arguments.clone();
            let sort = data.sort;
            index += 1;
            if sort != self.context.bool_sort() && operator != Operator::Ite {
                continue;
            }
            let output = if sort == self.context.bool_sort() {
                Some(self.literal(id)?)
            } else {
                None
            };
            match operator {
                Operator::BitVector(_) => return Err("unsupported bit-vector operation".into()),
                Operator::BoolConst(true) => self.clauses.push(vec![output.expect("true literal")]),
                Operator::BoolConst(false) | Operator::Apply(_) | Operator::Equal => {}
                Operator::Not
                | Operator::And
                | Operator::Or
                | Operator::Xor
                | Operator::Implies => {
                    let args = arguments
                        .iter()
                        .map(|&id| self.literal(id))
                        .collect::<Result<Vec<_>, _>>()?;
                    let operation = match operator {
                        Operator::Not => BooleanOperation::Not,
                        Operator::And => BooleanOperation::And,
                        Operator::Or => BooleanOperation::Or,
                        Operator::Xor => BooleanOperation::Xor,
                        Operator::Implies => BooleanOperation::Implies,
                        _ => unreachable!(),
                    };
                    self.gate(operation, output.expect("Boolean output"), args);
                }
                Operator::Distinct
                    if arguments.len() == 2
                        && !self.observed.contains(&id)
                        && arguments
                            .iter()
                            .all(|id| self.terms[self.by_id[id]].arguments.is_empty()) => {}
                Operator::Distinct => {
                    let original = self
                        .context
                        .term(term)
                        .map_err(|e| format!("{e:?}"))?
                        .arguments()
                        .collect::<Vec<_>>();
                    let mut pairs = Vec::new();
                    for (at, &left) in original.iter().enumerate() {
                        for &right in &original[at + 1..] {
                            pairs.push(!self.equality(left, right)?.1);
                        }
                    }
                    self.gate(
                        BooleanOperation::And,
                        output.expect("distinct output"),
                        pairs,
                    );
                }
                Operator::Ite => {
                    let condition = self.literal(arguments[0])?;
                    if let Some(output) = output {
                        let then = self.literal(arguments[1])?;
                        let otherwise = self.literal(arguments[2])?;
                        self.gate(
                            BooleanOperation::Ite,
                            output,
                            vec![condition, then, otherwise],
                        );
                    } else {
                        let original = self
                            .context
                            .term(term)
                            .map_err(|e| format!("{e:?}"))?
                            .arguments()
                            .collect::<Vec<_>>();
                        let then = self.equality(term, original[1])?.1;
                        let otherwise = self.equality(term, original[2])?.1;
                        self.clauses.push(vec![!condition, then]);
                        self.clauses.push(vec![condition, otherwise]);
                    }
                }
            }
        }
        self.verify_gate_sources()?;
        for gate in &self.gates {
            verify_gate(gate)?;
        }
        Ok(())
    }

    fn verify_gate_sources(&self) -> Result<(), String> {
        if self.by_term.len() != self.terms.len() || self.by_id.len() != self.terms.len() {
            return Err("datatype capture identity count differs".into());
        }
        for (index, term) in self.terms.iter().enumerate() {
            let view = self.context.term(term.term).map_err(|e| format!("{e:?}"))?;
            let children: Vec<_> = view.arguments().map(|t| self.by_term[&t]).collect();
            if self.by_term.get(&term.term) != Some(&term.id)
                || self.by_id.get(&term.id) != Some(&index)
                || term.operator != view.operator
                || term.sort != view.sort
                || term.arguments != children
            {
                return Err("datatype capture differs from its source term".into());
            }
        }
        let mut atoms = FxHashMap::default();
        if self.variables as usize != self.atoms.len() || self.atoms_by_id.len() != self.atoms.len()
        {
            return Err("datatype atom variable count differs".into());
        }
        for (index, atom) in self.atoms.iter().enumerate() {
            if atom.lit != Var(index as u32).pos()
                || atoms.insert(atom.lit, atom.kind).is_some()
                || self.atoms_by_id.get(&atom.id) != Some(&index)
            {
                return Err("datatype atom identity differs".into());
            }
        }
        let observed: FxHashSet<_> = self
            .terms
            .iter()
            .flat_map(|term| term.arguments.iter().copied())
            .collect();
        for (&id, &literal) in &self.literals {
            let term = &self.terms[self.by_id[&id]];
            if term.operator == Operator::Distinct
                && term.arguments.len() == 2
                && !observed.contains(&id)
                && term
                    .arguments
                    .iter()
                    .all(|id| self.terms[self.by_id[id]].arguments.is_empty())
            {
                let matches = match atoms.get(&!literal) {
                    Some(AtomKind::Equality(left, right)) => {
                        term.arguments.as_slice() == [*left, *right]
                            || term.arguments.as_slice() == [*right, *left]
                    }
                    _ => false,
                };
                if !matches {
                    return Err("datatype distinct alias differs from its source term".into());
                }
                continue;
            }
            if term.operator == Operator::BoolConst(false) {
                if literal != !self.literals[&self.by_term[&self.true_term]] {
                    return Err("datatype false literal differs".into());
                }
                continue;
            }
            let matches = match atoms.get(&literal) {
                Some(AtomKind::Equality(left, right)) if term.operator == Operator::Equal => {
                    term.arguments.as_slice() == [*left, *right]
                        || term.arguments.as_slice() == [*right, *left]
                }
                Some(AtomKind::Boolean(source)) if term.operator != Operator::Equal => {
                    *source == id
                }
                _ => false,
            };
            if !matches {
                return Err("datatype literal differs from its source term".into());
            }
        }
        let mut gates = FxHashMap::default();
        for gate in &self.gates {
            if gates.insert(gate.output, gate).is_some() {
                return Err("duplicate datatype Boolean gate".into());
            }
        }
        let mut equalities = FxHashMap::default();
        for atom in &self.atoms {
            if let AtomKind::Equality(a, b) = atom.kind {
                equalities.insert((a, b), atom.lit);
                equalities.insert((b, a), atom.lit);
            }
        }
        for term in &self.terms {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            let view = self.context.term(term.term).map_err(|e| format!("{e:?}"))?;
            let operation = match view.operator {
                Operator::Not => BooleanOperation::Not,
                Operator::Distinct
                    if view.arguments().len() == 2
                        && !observed.contains(&term.id)
                        && term
                            .arguments
                            .iter()
                            .all(|id| self.terms[self.by_id[id]].arguments.is_empty()) =>
                {
                    continue
                }
                Operator::And | Operator::Distinct => BooleanOperation::And,
                Operator::Or => BooleanOperation::Or,
                Operator::Xor => BooleanOperation::Xor,
                Operator::Implies => BooleanOperation::Implies,
                Operator::Ite if view.sort == self.context.bool_sort() => BooleanOperation::Ite,
                _ => continue,
            };
            let children: Vec<_> = view.arguments().map(|t| self.by_term[&t]).collect();
            let arguments = if view.operator == Operator::Distinct {
                let mut pairs = Vec::new();
                for (index, &left) in children.iter().enumerate() {
                    for &right in &children[index + 1..] {
                        pairs.push(
                            !*equalities
                                .get(&(left, right))
                                .ok_or("unbound distinct pair")?,
                        );
                    }
                }
                pairs
            } else {
                children.iter().map(|id| self.literals[id]).collect()
            };
            let output = self.literals[&term.id];
            let gate = gates
                .remove(&output)
                .ok_or("missing datatype Boolean gate")?;
            if gate.operation != operation || gate.arguments != arguments {
                return Err("datatype Boolean gate differs from its source term".into());
            }
        }
        if !gates.is_empty() {
            return Err("datatype Boolean gate without a source term".into());
        }
        Ok(())
    }

    fn verify_seeds(
        &self,
        assertions: &[Term],
        projections: &[super::prepare::Projection],
    ) -> Result<(), String> {
        let literal = |term: Term| self.literals[&self.by_term[&term]];
        let mut expected: Vec<Vec<Lit>> = self
            .gates
            .iter()
            .flat_map(|gate| gate.clauses.clone())
            .collect();
        expected.push(vec![literal(self.true_term)]);
        expected.extend(assertions.iter().map(|&t| vec![literal(t)]));
        expected.extend(projections.iter().map(|p| vec![literal(p.equality)]));
        let mut equalities = FxHashMap::default();
        for atom in &self.atoms {
            if let AtomKind::Equality(a, b) = atom.kind {
                equalities.insert((a, b), atom.lit);
                equalities.insert((b, a), atom.lit);
            }
        }
        for term in &self.terms {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            let view = self.context.term(term.term).map_err(|e| format!("{e:?}"))?;
            if view.operator != Operator::Ite || view.sort == self.context.bool_sort() {
                continue;
            }
            let children: Vec<_> = view.arguments().collect();
            let then = *equalities
                .get(&(term.id, self.by_term[&children[1]]))
                .ok_or("unbound conditional then equality")?;
            let otherwise = *equalities
                .get(&(term.id, self.by_term[&children[2]]))
                .ok_or("unbound conditional else equality")?;
            expected.push(vec![!literal(children[0]), then]);
            expected.push(vec![literal(children[0]), otherwise]);
        }
        let mut actual = self.clauses.clone();
        expected.sort_unstable();
        actual.sort_unstable();
        if actual != expected {
            return Err("datatype seed clauses differ from their source".into());
        }
        Ok(())
    }

    fn equality_atom(&self, term: Term) -> Result<AtomId, String> {
        let id = self.by_term[&term];
        let node = &self.terms[self.by_id[&id]];
        if node.operator != Operator::Equal || node.arguments.len() != 2 {
            return Err("prepared equality must remain a binary equality".into());
        }
        let lit = self.literals[&id];
        self.atoms
            .get(lit.var().index())
            .filter(|atom| atom.lit == lit && matches!(atom.kind, AtomKind::Equality(_, _)))
            .map(|atom| atom.id)
            .ok_or("prepared equality atom absent".into())
    }
}

fn gate_clauses(operation: BooleanOperation, output: Lit, args: &[Lit]) -> Vec<Vec<Lit>> {
    match operation {
        BooleanOperation::Not => vec![vec![!output, !args[0]], vec![output, args[0]]],
        BooleanOperation::And => {
            let mut clauses: Vec<_> = args.iter().map(|&arg| vec![!output, arg]).collect();
            let mut last = vec![output];
            last.extend(args.iter().map(|&arg| !arg));
            clauses.push(last);
            clauses
        }
        BooleanOperation::Or => {
            let mut clauses: Vec<_> = args.iter().map(|&arg| vec![output, !arg]).collect();
            let mut last = vec![!output];
            last.extend_from_slice(args);
            clauses.push(last);
            clauses
        }
        BooleanOperation::Xor => vec![
            vec![!output, args[0], args[1]],
            vec![!output, !args[0], !args[1]],
            vec![output, !args[0], args[1]],
            vec![output, args[0], !args[1]],
        ],
        BooleanOperation::Implies => {
            gate_clauses(BooleanOperation::Or, output, &[!args[0], args[1]])
        }
        BooleanOperation::Ite => vec![
            vec![!args[0], !output, args[1]],
            vec![args[0], !output, args[2]],
            vec![!args[0], output, !args[1]],
            vec![args[0], output, !args[2]],
        ],
    }
}

fn verify_gate(gate: &Gate) -> Result<(), String> {
    if matches!(gate.operation, BooleanOperation::And | BooleanOperation::Or) {
        let (wanted, final_polarity) = match gate.operation {
            BooleanOperation::And => (false, true),
            _ => (true, false),
        };
        if gate.clauses.len() != gate.arguments.len() + 1 {
            return Err("gate clause count".into());
        }
        for (clause, &arg) in gate.clauses.iter().zip(&gate.arguments) {
            let expected = if wanted {
                vec![gate.output, !arg]
            } else {
                vec![!gate.output, arg]
            };
            if clause != &expected {
                return Err("gate implication shape".into());
            }
        }
        let expected: Vec<_> = std::iter::once(if final_polarity {
            gate.output
        } else {
            !gate.output
        })
        .chain(
            gate.arguments
                .iter()
                .map(|&arg| if final_polarity { !arg } else { arg }),
        )
        .collect();
        if gate.clauses.last() != Some(&expected) {
            return Err("gate reverse implication".into());
        }
        return Ok(());
    }
    if gate.arguments.len() > 3 {
        return Err("finite gate arity".into());
    }
    let mut variables = vec![gate.output.var()];
    for argument in &gate.arguments {
        if !variables.contains(&argument.var()) {
            variables.push(argument.var());
        }
    }
    for bits in 0usize..(1usize << variables.len()) {
        let value = |literal: Lit| {
            let position = variables
                .iter()
                .position(|&variable| variable == literal.var())
                .expect("gate variable");
            (bits & (1usize << position) != 0) != literal.is_negated()
        };
        let values: Vec<_> = gate
            .arguments
            .iter()
            .map(|&literal| value(literal))
            .collect();
        let result = match gate.operation {
            BooleanOperation::Not => !values[0],
            BooleanOperation::Xor => values[0] ^ values[1],
            BooleanOperation::Implies => !values[0] || values[1],
            BooleanOperation::Ite => {
                if values[0] {
                    values[1]
                } else {
                    values[2]
                }
            }
            _ => unreachable!(),
        };
        let admitted = gate
            .clauses
            .iter()
            .all(|clause| clause.iter().any(|&literal| value(literal)));
        if admitted != (value(gate.output) == result) {
            return Err("Boolean gate fails equivalence truth table".into());
        }
    }
    Ok(())
}

struct Encoding {
    input: Input,
    clauses: Vec<Vec<Lit>>,
    variables: u32,
    literals: FxHashMap<IrId, Lit>,
}

fn encode_input(source: &str, control: &CheckControl, budget: usize) -> Result<Encoding, String> {
    encode_script(
        super::bridge::source_controlled(source, control, budget)?,
        control,
        budget,
    )
}

fn encode_script(
    mut source: super::bridge::Input,
    control: &CheckControl,
    budget: usize,
) -> Result<Encoding, String> {
    let parsed = source.source.clone();
    let declared = std::mem::take(&mut source.declared);
    let prepared = super::prepare::prepare(
        &mut source.context,
        &source.signature,
        &source.assertions,
        control,
        budget,
    )?;
    let mut plan = Plan::new(&mut source.context, control, budget)?;
    plan.capture(plan.true_term)?;
    plan.capture(plan.false_term)?;
    let mut roots = prepared.original_assertions.clone();
    roots.extend(
        prepared
            .projections
            .iter()
            .map(|projection| projection.equality),
    );
    for base in &prepared.bases {
        for choice in &base.choices {
            roots.push(choice.tester);
            roots.push(choice.equality);
        }
    }
    for &root in &roots {
        plan.capture(root)?;
    }
    plan.boolean_definitions()?;
    for &root in &prepared.original_assertions {
        plan.clauses.push(vec![plan.literals[&plan.by_term[&root]]]);
    }
    for projection in &prepared.projections {
        plan.clauses
            .push(vec![plan.literals[&plan.by_term[&projection.equality]]]);
    }
    plan.verify_seeds(&prepared.original_assertions, &prepared.projections)?;
    let mut encoding = finish_plan(plan, prepared, declared)?;
    parsed.check(
        &encoding.input.context,
        &encoding.input.signature,
        &encoding.input.original_assertions,
        control,
        budget,
    )?;
    encoding.input.source = Some(parsed);
    Ok(encoding)
}

pub(crate) fn input_for_test(source: &str) -> Result<(Rc<Input>, Vec<Vec<Lit>>), String> {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let Encoding { input, clauses, .. } = encode_input(source, &control, usize::MAX)?;
    Ok((Rc::new(input), clauses))
}

pub(super) struct PreparedSolver {
    pub(super) solver: Solver<TheoryHub<Combined>, super::check::CheckedSink>,
    pub(super) input: Rc<Input>,
    pub(super) receipt: Rc<std::cell::RefCell<super::check::Receipt>>,
    pub(super) records: Rc<std::cell::RefCell<Vec<crate::engine::theory::TheoryWitnessRecord>>>,
}

pub(super) fn prepare_solver(
    source: &str,
    control: Rc<CheckControl>,
    budget: usize,
) -> Result<PreparedSolver, String> {
    let encoding = encode_input(source, &control, budget)?;
    prepare_encoded(encoding, control)
}

fn prepare_encoded(
    encoding: Encoding,
    control: Rc<CheckControl>,
) -> Result<PreparedSolver, String> {
    let Encoding {
        input,
        clauses,
        variables,
        literals,
    } = encoding;
    let units: FxHashSet<_> = clauses
        .iter()
        .filter(|clause| clause.len() == 1)
        .map(|clause| clause[0])
        .collect();
    for &assertion in &input.original_assertions {
        let id = input
            .by_term
            .get(&assertion)
            .ok_or("Uncaptured original assertion")?;
        if input
            .context
            .term(assertion)
            .map_err(|e| format!("{e:?}"))?
            .sort
            != input.context.bool_sort()
            || !units.contains(literals.get(id).ok_or("Unbound original assertion")?)
        {
            return Err("Original assertion missing its Boolean seed".into());
        }
    }
    let input = Rc::new(input);
    let hub = TheoryHub::<Combined>::new_datatype(input.clone(), control.clone())
        .map_err(|e| format!("{e:?}"))?;
    let records = hub.theory_witness_records();
    let sink = super::check::CheckedSink::new(input.clone(), clauses.clone(), records.clone())?;
    let receipt = sink.receipt();
    let mut solver = Solver::new_with_certificate(hub, sink);
    for index in 0..variables {
        assert_eq!(solver.new_var(), Var(index));
    }
    bind_terms(&mut solver, &input, &literals)?;
    for atom in &input.atoms {
        solver.set_theory_var(atom.lit.var());
    }
    // Deciding a base's tester or reconstruction true chooses its constructor in one decision;
    // deciding them false excludes one constructor per decision.
    for base in &input.bases {
        for choice in &base.choices {
            for id in [choice.tester, choice.equality] {
                let lit = input.atom(id).lit;
                solver.force_phase(lit.var(), !lit.is_negated());
            }
        }
    }
    for clause in &clauses {
        solver.add_clause(clause);
    }
    Ok(PreparedSolver {
        solver,
        input,
        receipt,
        records,
    })
}

pub(crate) fn solve(source: &str, control: Rc<CheckControl>, budget: usize) -> Result<Run, String> {
    let encoding = encode_input(source, &control, budget)?;
    let stop = control.clone();
    solve_encoded(
        encoding,
        control,
        budget,
        &mut || stop.poll().is_err(),
        false,
    )
    .map(|run| run.run)
}

/// The input of a script read command by command, on which the independent evaluator checks a
/// model found by another route.
pub(crate) fn evaluation_input(
    source: super::bridge::Input,
    control: &CheckControl,
    budget: usize,
) -> Result<Rc<Input>, String> {
    encode_script(source, control, budget).map(|encoding| Rc::new(encoding.input))
}

/// A SAT check's model and the input the independent evaluator found it true on.
pub(crate) struct Accepted {
    pub(crate) input: Rc<Input>,
    pub(crate) model: super::model::FlatModel,
}

/// Decides a script read command by command; a SAT also returns its evaluated model.
pub(crate) fn solve_script(
    source: super::bridge::Input,
    control: Rc<CheckControl>,
    budget: usize,
) -> Result<(Run, Option<Accepted>), String> {
    let encoding = encode_script(source, &control, budget)?;
    let stop = control.clone();
    solve_encoded(
        encoding,
        control,
        budget,
        &mut || stop.poll().is_err(),
        false,
    )
    .map(|run| (run.run, run.accepted))
}

/// A run with, after a checked UNSAT, the original assertions its refutation rests on, and after
/// a SAT, its evaluated model.
pub(crate) struct CoreRun {
    pub(crate) run: Run,
    /// Indices into the script's assertions, ascending; `None` unless the run is UNSAT and its
    /// archived refutation was followed back to the seeds.
    pub(crate) core: Option<Vec<usize>>,
    /// The model the independent evaluator found every original assertion true on; `None`
    /// unless the run is SAT.
    pub(crate) accepted: Option<Accepted>,
}

/// Decides a script read command by command, stopping at the first poll for which `stop` is
/// true, and reports the assertions an UNSAT's refutation rests on.
pub(crate) fn solve_script_core(
    source: super::bridge::Input,
    control: Rc<CheckControl>,
    budget: usize,
    stop: &mut dyn FnMut() -> bool,
) -> Result<CoreRun, String> {
    let encoding = encode_script(source, &control, budget)?;
    solve_encoded(encoding, control, budget, stop, true)
}

fn solve_encoded(
    mut encoding: Encoding,
    control: Rc<CheckControl>,
    budget: usize,
    stop: &mut dyn FnMut() -> bool,
    with_core: bool,
) -> Result<CoreRun, String> {
    encoding.input.cardinality = !with_core;
    // Each original assertion's seed is the unit clause of its literal.
    let units: Vec<Lit> = if with_core {
        encoding
            .input
            .original_assertions
            .iter()
            .map(|assertion| {
                encoding
                    .input
                    .by_term
                    .get(assertion)
                    .and_then(|id| encoding.literals.get(id))
                    .copied()
                    .ok_or_else(|| String::from("Unbound original assertion"))
            })
            .collect::<Result<_, _>>()?
    } else {
        Vec::new()
    };
    let PreparedSolver {
        mut solver,
        input,
        receipt,
        records,
    } = prepare_encoded(encoding, control.clone())?;
    let result = solver.solve(&[], stop);
    if receipt.borrow().records_consumed != records.borrow().len() {
        return Err("Unconsumed theory witness record".into());
    }
    let proof = receipt.borrow().clone();
    let checked_steps = proof.checked;
    let conflicts = solver.stats().conflicts;
    let (run, accepted) = match result {
        SolveResult::Unsat => {
            if !receipt.borrow().terminal {
                return Err("UNSAT without checked terminal contradiction".into());
            }
            let core = with_core
                .then(|| solver.with_artifacts_and_certificate(|_, sink| sink.refutation_seeds()))
                .flatten()
                .map(|seeds| {
                    (0..units.len())
                        .filter(|&index| seeds.contains(&vec![units[index]]))
                        .collect()
                });
            return Ok(CoreRun {
                run: Run {
                    status: "unsat",
                    model_evaluated: false,
                    checked_steps,
                    proof,
                    conflicts,
                    reason: None,
                },
                core,
                accepted: None,
            });
        }
        SolveResult::Unknown => (
            Run {
                status: "unknown",
                model_evaluated: false,
                checked_steps,
                proof,
                conflicts,
                reason: Some(format!("{:?}", solver.unknown_reason())),
            },
            None,
        ),
        SolveResult::Sat => {
            let snapshot = solver
                .theory()
                .datatype()
                .model_snapshot()
                .ok_or("accepted model snapshot missing")?;
            let model = super::model::build_with_control(&input, snapshot, &control, budget)?;
            #[cfg(feature = "test-panic-injection")]
            let model = if crate::panic_injection::datatype_model_fault() {
                super::model::corrupted(model, &input)
            } else {
                model
            };
            // SAT stands only when the independent evaluator finds every original assertion true
            // on the model; an invalid model is an internal error and the caller rebuilds.
            match super::evaluate::finalize(&input, model, &[], &control, budget)? {
                super::evaluate::Decision::Sat(model) => (
                    Run {
                        status: "sat",
                        model_evaluated: true,
                        checked_steps,
                        proof,
                        conflicts,
                        reason: None,
                    },
                    Some(Accepted {
                        input: input.clone(),
                        model,
                    }),
                ),
                super::evaluate::Decision::Unknown(reason) => (
                    Run {
                        status: "unknown",
                        model_evaluated: false,
                        checked_steps,
                        proof,
                        conflicts,
                        reason: Some(reason),
                    },
                    None,
                ),
            }
        }
    };
    Ok(CoreRun {
        run,
        core: None,
        accepted,
    })
}

fn finish_plan(
    plan: Plan<'_>,
    prepared: Prepared,
    declared: Vec<DeclaredSort>,
) -> Result<Encoding, String> {
    let constructors = prepared
        .constructors
        .iter()
        .map(|item| InputConstructor {
            id: plan.by_term[&item.term],
            sort_index: item.sort_index,
            constructor_index: item.constructor_index,
            arguments: item
                .arguments
                .iter()
                .map(|term| plan.by_term[term])
                .collect(),
        })
        .collect::<Vec<_>>();
    let constructor_indices: FxHashMap<_, _> = prepared
        .constructors
        .iter()
        .enumerate()
        .map(|(i, item)| (item.term, i))
        .collect();
    let testers = prepared
        .testers
        .iter()
        .map(|item| {
            let id = plan.by_term[&item.term];
            let lit = plan.literals[&id];
            let atom = plan
                .atoms
                .get(lit.var().index())
                .filter(|atom| atom.lit == lit)
                .ok_or("tester atom")?;
            Ok(InputTester {
                id: atom.id,
                argument: plan.by_term[&item.argument],
                sort_index: item.sort_index,
                constructor_index: item.constructor_index,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let bases = prepared
        .bases
        .iter()
        .map(|base| {
            let choices = base
                .choices
                .iter()
                .map(|choice| {
                    let id = plan.by_term[&choice.tester];
                    let lit = plan.literals[&id];
                    let tester = plan
                        .atoms
                        .get(lit.var().index())
                        .filter(|atom| atom.lit == lit)
                        .ok_or("choice tester")?
                        .id;
                    Ok(InputChoice {
                        constructor_index: choice.constructor_index,
                        tester,
                        equality: plan.equality_atom(choice.equality)?,
                        reconstruction: plan.by_term[&choice.reconstruction],
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(InputBase {
                id: plan.by_term[&base.term],
                sort_index: base.sort_index,
                choices,
                original_demand: base.original_demand,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let projections = prepared
        .projections
        .iter()
        .map(|item| {
            Ok(InputProjection {
                constructor: constructor_indices[&item.constructor],
                field_index: item.field_index,
                selector: plan.by_term[&item.selector],
                argument: plan.by_term[&item.argument],
                equality: plan.equality_atom(item.equality)?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let true_id = plan.by_term[&plan.true_term];
    let false_id = plan.by_term[&plan.false_term];
    let context = std::mem::replace(
        plan.context,
        Context::try_new().map_err(|e| format!("{e:?}"))?,
    );
    Ok(Encoding {
        input: Input {
            source: None,
            context: Rc::new(context),
            signature: Rc::new(prepared.signature),
            declared: Rc::new(declared),
            terms: plan.terms,
            by_id: plan.by_id,
            by_term: plan.by_term,
            constructors,
            testers,
            bases,
            projections,
            atoms: plan.atoms,
            atoms_by_id: plan.atoms_by_id,
            original_assertions: prepared.original_assertions,
            true_id,
            false_id,
            cardinality: true,
        },
        clauses: plan.clauses,
        variables: plan.variables,
        literals: plan.literals,
    })
}

fn bind_terms(
    solver: &mut Solver<TheoryHub<Combined>, super::check::CheckedSink>,
    input: &Input,
    literals: &FxHashMap<IrId, Lit>,
) -> Result<(), String> {
    let mut nodes = FxHashMap::<IrId, NodeId>::default();
    let mut funcs = FxHashMap::<Declaration, FuncId>::default();
    for index in 0..input.context.storage_stats().live_declarations {
        let raw = u32::try_from(index).map_err(|e| format!("{e:?}"))?;
        funcs.insert(input.context.declaration_at(raw), FuncId(raw));
    }
    let mut next = u32::try_from(funcs.len()).map_err(|e| format!("{e:?}"))?;
    let mut registered = FxHashSet::default();
    for term in &input.terms {
        let hub = solver.theory_mut();
        let node = match term.operator {
            Operator::BoolConst(value) => {
                let node = if value {
                    hub.datatype_true()
                } else {
                    hub.datatype_false()
                };
                hub.datatype_bind(term.id, term.sort, node)
                    .map_err(|e| format!("{e:?}"))?
            }
            Operator::Distinct if literals[&term.id].is_negated() => hub
                .datatype_bind(term.id, term.sort, hub.datatype_true())
                .map_err(|e| format!("{e:?}"))?,
            Operator::Equal if term.arguments.len() == 2 => {
                let lit = literals[&term.id];
                let atom = input
                    .atoms
                    .get(lit.var().index())
                    .filter(|atom| atom.lit == lit)
                    .ok_or("equality binding")?;
                if registered.insert(atom.id) {
                    hub.datatype_equal(
                        atom.id,
                        atom.kind,
                        lit,
                        nodes[&term.arguments[0]],
                        nodes[&term.arguments[1]],
                    )
                    .map_err(|e| format!("{e:?}"))?;
                }
                let node = hub.datatype_atom_node(lit.var());
                hub.datatype_bind(term.id, term.sort, node)
                    .map_err(|e| format!("{e:?}"))?
            }
            Operator::Apply(declaration) => {
                let args = term
                    .arguments
                    .iter()
                    .map(|id| nodes[id])
                    .collect::<Vec<_>>();
                hub.datatype_intern(term.id, term.sort, funcs[&declaration], &args)
                    .map_err(|e| format!("{e:?}"))?
            }
            _ => {
                let func = FuncId(next);
                next = next.checked_add(1).ok_or("function capacity")?;
                hub.datatype_intern(term.id, term.sort, func, &[])
                    .map_err(|e| format!("{e:?}"))?
            }
        };
        nodes.insert(term.id, node);
        hub.datatype_observe_term(term.id)
            .map_err(|e| format!("{e:?}"))?;
        hub.datatype_certificate_node(
            node,
            match term.operator {
                Operator::BoolConst(value) => crate::certify::QfUfNode::Bool(value),
                Operator::Distinct if literals[&term.id].is_negated() => {
                    crate::certify::QfUfNode::Bool(true)
                }
                _ => crate::certify::QfUfNode::Term(crate::certify::TermRef::Original(term.term)),
            },
        );
        if let Some(&lit) = literals.get(&term.id) {
            if !matches!(term.operator, Operator::Equal | Operator::BoolConst(false))
                && !(term.operator == Operator::Distinct && lit.is_negated())
            {
                let atom = input
                    .atoms
                    .get(lit.var().index())
                    .filter(|atom| atom.lit == lit)
                    .ok_or("Boolean binding")?;
                if registered.insert(atom.id) {
                    hub.datatype_boolean(atom.id, atom.kind, lit, node)
                        .map_err(|e| format!("{e:?}"))?;
                }
            }
        }
    }
    for atom in &input.atoms {
        if registered.insert(atom.id) {
            let hub = solver.theory_mut();
            match atom.kind {
                AtomKind::Boolean(id) => {
                    hub.datatype_boolean(atom.id, atom.kind, atom.lit, nodes[&id])
                        .map_err(|e| format!("{e:?}"))?;
                }
                AtomKind::Equality(left, right) => {
                    hub.datatype_equal(atom.id, atom.kind, atom.lit, nodes[&left], nodes[&right])
                        .map_err(|e| format!("{e:?}"))?;
                }
            }
        }
        solver
            .theory_mut()
            .datatype_observe_atom(atom.id)
            .map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

#[cfg(test)]
mod binding_tests {
    use super::*;

    #[test]
    fn native_atom_binding_rejects_opposite_polarity_aliases() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut source = super::super::bridge::source(
            "(declare-const p Bool) (declare-const q Bool) (assert p) (assert q)",
        )
        .unwrap();
        let roots = source.assertions;
        let mut plan = Plan::new(&mut source.context, &control, usize::MAX).unwrap();
        plan.capture(plan.true_term).unwrap();
        plan.capture(plan.false_term).unwrap();
        for &root in &roots {
            plan.capture(root).unwrap();
        }
        plan.boolean_definitions().unwrap();
        let p = plan.literals[&plan.by_term[&roots[0]]];
        let q = plan.literals[&plan.by_term[&roots[1]]];
        plan.atoms
            .iter_mut()
            .find(|atom| atom.lit == q)
            .unwrap()
            .lit = !p;
        plan.literals.insert(plan.by_term[&roots[1]], !p);
        assert!(plan.verify_gate_sources().is_err());
    }

    #[test]
    fn native_seed_binding_rejects_aliases_and_added_clauses() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        for assertion in ["(or p q)", "(= p q)"] {
            let mut source = super::super::bridge::source(&format!(
                "(declare-const p Bool) (declare-const q Bool) (assert {assertion})"
            ))
            .unwrap();
            let roots = source.assertions;
            let mut plan = Plan::new(&mut source.context, &control, usize::MAX).unwrap();
            plan.capture(plan.true_term).unwrap();
            plan.capture(plan.false_term).unwrap();
            for &root in &roots {
                plan.capture(root).unwrap();
            }
            plan.boolean_definitions().unwrap();
            for &root in &roots {
                plan.clauses.push(vec![plan.literals[&plan.by_term[&root]]]);
            }
            plan.verify_seeds(&roots, &[]).unwrap();
            plan.clauses
                .push(vec![!plan.literals[&plan.by_term[&plan.true_term]]]);
            assert!(plan.verify_seeds(&roots, &[]).is_err());
            plan.clauses.pop();
            let first = plan.terms[0].term;
            let old = plan.by_term.insert(first, plan.terms[1].id).unwrap();
            assert!(plan.verify_gate_sources().is_err());
            plan.by_term.insert(first, old);
            let operator = plan.terms[0].operator;
            plan.terms[0].operator = Operator::BoolConst(false);
            assert!(plan.verify_gate_sources().is_err());
            plan.terms[0].operator = operator;
            if let Some(atom) = plan
                .atoms
                .iter_mut()
                .find(|a| matches!(a.kind, AtomKind::Equality(_, _)))
            {
                let AtomKind::Equality(a, _) = atom.kind else {
                    unreachable!()
                };
                atom.kind = AtomKind::Equality(a, a);
                assert!(plan.verify_gate_sources().is_err());
            }
        }
    }

    #[test]
    fn native_gate_binding_rejects_operation_and_operand_changes() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        for assertion in [
            "(not p)",
            "(and p q)",
            "(or p q)",
            "(xor p q)",
            "(=> p q)",
            "(ite p q p)",
            "(distinct p q r)",
            "(distinct (f p) (f q))",
        ] {
            let mut source = super::super::bridge::source(&format!(
                "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool) (declare-fun f (Bool) Bool) (assert {assertion})"
            ))
            .unwrap();
            let mut plan = Plan::new(&mut source.context, &control, usize::MAX).unwrap();
            plan.capture(plan.true_term).unwrap();
            plan.capture(plan.false_term).unwrap();
            for root in source.assertions {
                plan.capture(root).unwrap();
            }
            plan.boolean_definitions().unwrap();
            let operation = plan.gates[0].operation;
            plan.gates[0].operation = if operation == BooleanOperation::And {
                BooleanOperation::Or
            } else {
                BooleanOperation::And
            };
            assert!(plan.verify_gate_sources().is_err(), "{assertion}");
            plan.gates[0].operation = operation;
            plan.gates[0].arguments[0] = !plan.gates[0].arguments[0];
            assert!(plan.verify_gate_sources().is_err(), "{assertion}");
            plan.gates.clear();
            assert!(plan.verify_gate_sources().is_err(), "{assertion}");
        }
    }

    #[test]
    fn native_distinct_aliases_reject_changed_polarity_and_operands() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut source = super::super::bridge::source(
            "(declare-const p Bool) (declare-const q Bool) (assert (distinct p q))",
        )
        .unwrap();
        let assertion = source.assertions[0];
        let mut plan = Plan::new(&mut source.context, &control, usize::MAX).unwrap();
        plan.capture(plan.true_term).unwrap();
        plan.capture(plan.false_term).unwrap();
        let id = plan.capture(assertion).unwrap();
        plan.boolean_definitions().unwrap();
        let literal = plan.literals[&id];
        assert!(literal.is_negated());
        assert!(plan.gates.is_empty());
        plan.literals.insert(id, !literal);
        assert!(plan.verify_gate_sources().is_err());
        plan.literals.insert(id, literal);
        let atom = &mut plan.atoms[literal.var().index()];
        let AtomKind::Equality(left, _) = atom.kind else {
            panic!("equality alias")
        };
        atom.kind = AtomKind::Equality(left, left);
        assert!(plan.verify_gate_sources().is_err());
    }

    #[test]
    fn native_binary_distinct_preserves_assertions_and_observed_boolean_values() {
        let header = "(declare-datatype E ((a) (b))) (declare-const x E) (declare-const y E)";
        for (assertions, status) in [
            ("(assert (distinct x y))", "sat"),
            ("(assert (distinct x y)) (assert (= x y))", "unsat"),
            ("(assert (distinct x x))", "unsat"),
            (
                "(declare-fun f (E) E) (assert (distinct (f a) (f b)))",
                "sat",
            ),
            (
                "(declare-fun f (E) E) (assert (distinct (f a) (f b))) (assert (= (f a) (f b)))",
                "unsat",
            ),
            (
                "(assert (distinct x y)) (assert (not (distinct y x)))",
                "unsat",
            ),
            (
                "(declare-fun f (Bool) E) (assert (= (f (distinct x y)) a)) \
              (assert (= (f true) b)) (assert (distinct x y))",
                "unsat",
            ),
        ] {
            let run = super::super::solve_str(&format!("{header} {assertions}")).unwrap();
            assert_eq!(run.status, status, "{assertions}");
            if status == "sat" {
                assert!(run.model_evaluated);
            } else {
                assert!(run.proof.terminal);
            }
        }
    }
}
