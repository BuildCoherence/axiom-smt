use crate::engine::lra::atoms::{AtomTable, Literal, Relation};
use crate::exact::ExactRational;

#[derive(Debug)]
struct Undo {
    variable: usize,
    upper: bool,
    previous: Option<ExactRational>,
}

/// The direct bounds equal the fold over `assertion_order`; strictness is deliberately
/// ignored, matching the scan used for integer branch selection.
#[derive(Debug)]
pub(in crate::engine::theory) struct DirectBounds {
    lower: Vec<Option<ExactRational>>,
    upper: Vec<Option<ExactRational>>,
    trail: Vec<Undo>,
    marks: Vec<usize>,
}

impl DirectBounds {
    pub(in crate::engine::theory) fn new(variables: usize) -> Self {
        Self {
            lower: vec![None; variables],
            upper: vec![None; variables],
            trail: Vec::new(),
            marks: Vec::new(),
        }
    }

    pub(in crate::engine::theory) fn assert(&mut self, table: &AtomTable, literal: Literal) {
        let (terms, relation, value) = table
            .normalized_parts(literal)
            .expect("an asserted literal");
        if terms.len() != 1 {
            return;
        }
        let variable = usize::try_from(terms[0].0).unwrap();
        match relation {
            Relation::LessEqual | Relation::Less => self.tighten(variable, true, value),
            Relation::GreaterEqual | Relation::Greater => self.tighten(variable, false, value),
            Relation::Equal => {
                self.tighten(variable, true, value);
                self.tighten(variable, false, value);
            }
            Relation::Distinct => {}
        }
    }

    fn tighten(&mut self, variable: usize, upper: bool, value: &ExactRational) {
        let slot = if upper {
            &mut self.upper[variable]
        } else {
            &mut self.lower[variable]
        };
        let better = slot.as_ref().is_none_or(|current| {
            if upper {
                value < current
            } else {
                value > current
            }
        });
        if better {
            let previous = slot.replace(value.clone());
            if !self.marks.is_empty() {
                self.trail.push(Undo {
                    variable,
                    upper,
                    previous,
                });
            }
        }
    }

    pub(in crate::engine::theory) fn lower(&self) -> &[Option<ExactRational>] {
        &self.lower
    }

    pub(in crate::engine::theory) fn upper(&self) -> &[Option<ExactRational>] {
        &self.upper
    }

    pub(in crate::engine::theory) fn push(&mut self) {
        self.marks.push(self.trail.len());
    }

    pub(in crate::engine::theory) fn pop(&mut self, levels: u32) {
        let count = usize::try_from(levels).unwrap();
        if count == 0 {
            return;
        }
        let retained = self.marks.len() - count;
        let target = self.marks[retained];
        while self.trail.len() > target {
            let undo = self.trail.pop().unwrap();
            let slot = if undo.upper {
                &mut self.upper[undo.variable]
            } else {
                &mut self.lower[undo.variable]
            };
            *slot = undo.previous;
        }
        self.marks.truncate(retained);
    }
}
