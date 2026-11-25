use std::io::Read;
use std::rc::Rc;

use super::pipe::{self, Outcome, Prepared};
use super::{append_roots, original::Originals, Failure, Lowered, Meter};
use crate::certify::real_eval::RealNode;
use crate::elaboration::real_syntax::RealSyntaxLogic;
use crate::engine::theory::lra::integer_join::IntegerPreparation;
use crate::reader::SExpr;

#[derive(Default)]
struct Checkpoint {
    integers: u32,
    booleans: u32,
    atoms: usize,
    nodes: usize,
    assertions: usize,
    chains: usize,
}

impl Checkpoint {
    fn capture(lowered: &Lowered) -> Self {
        Self {
            integers: lowered.input.integer_variables,
            booleans: lowered.input.boolean_variables,
            atoms: lowered.input.atoms.len(),
            nodes: lowered.input.nodes.len(),
            assertions: lowered.input.assertions.len(),
            chains: lowered.chains.len(),
        }
    }

    fn restore(&self, lowered: &mut Lowered, values: usize) {
        lowered.input.integer_variables = self.integers;
        lowered.input.boolean_variables = self.booleans;
        lowered.input.atoms.truncate(self.atoms);
        lowered.input.nodes.truncate(self.nodes);
        lowered.input.assertions.truncate(self.assertions);
        lowered.sources.truncate(self.assertions);
        lowered.claims.truncate(self.integers as usize);
        lowered.chains.truncate(self.chains);
        lowered.values.truncate(values);
        lowered.original_roots.clear();
        lowered
            .integer_symbols
            .retain(|_, value| *value < self.integers);
        lowered
            .boolean_symbols
            .retain(|_, value| *value < self.booleans);
    }
}

fn same_node(left: &RealNode, right: &RealNode) -> bool {
    left.kind == right.kind
        && left.sort == right.sort
        && left.args == right.args
        && left.constant == right.constant
}

pub(crate) struct IncrementalPreparation {
    previous: Option<Rc<Prepared>>,
    checkpoints: Vec<Checkpoint>,
    bits: usize,
    scope: Vec<Rc<()>>,
    parent_assertions: usize,
    reader_prefix: Option<super::refinement::ReadPrefix>,
    pub(super) backend: IntegerPreparation,
}

impl IncrementalPreparation {
    pub(crate) fn new() -> Self {
        Self {
            previous: None,
            checkpoints: Vec::new(),
            bits: 0,
            scope: Vec::new(),
            parent_assertions: 0,
            reader_prefix: None,
            backend: IntegerPreparation::new(),
        }
    }

    pub(crate) fn retain_scope(&mut self, generations: &[Rc<()>], parent_assertions: usize) {
        let unchanged = self.parent_assertions == parent_assertions
            && self.scope.len() == generations.len()
            && self
                .scope
                .iter()
                .zip(generations)
                .all(|(previous, current)| Rc::ptr_eq(previous, current));
        if !unchanged || parent_assertions == 0 {
            self.reader_prefix = None;
        }
        if !unchanged {
            self.scope = generations.to_vec();
            self.parent_assertions = parent_assertions;
        }
    }

    pub(super) fn prepare(
        &mut self,
        input: &mut impl Read,
        source: &str,
        logic: RealSyntaxLogic,
        meter: &mut Meter<'_>,
    ) -> Result<Rc<Prepared>, (Outcome, Option<String>, usize)> {
        let (originals, status, prepared_nodes) =
            pipe::read_originals(input, source, logic, meter)?;
        self.lower(originals, status, prepared_nodes, &[], meter)
    }

    pub(super) fn prepare_refinement(
        &mut self,
        bytes: &[u8],
        logic: RealSyntaxLogic,
        lemmas: &[Vec<SExpr>],
        meter: &mut Meter<'_>,
    ) -> Result<Rc<Prepared>, (Outcome, Option<String>, usize)> {
        let bundle = super::refinement::read_bundle_reusing(
            bytes,
            logic,
            lemmas,
            meter,
            self.parent_assertions,
            &mut self.reader_prefix,
        )
        .map_err(|failure| {
            let failure = meter.control.poll().err().map_or(failure, Failure::Stopped);
            (failure.into(), None, 0)
        })?;
        self.lower(
            bundle.originals,
            None,
            bundle.prepared_nodes,
            &bundle.lemmas,
            meter,
        )
    }

    fn lower(
        &mut self,
        originals: Originals,
        status: Option<String>,
        prepared_nodes: usize,
        lemmas: &[Vec<u32>],
        meter: &mut Meter<'_>,
    ) -> Result<Rc<Prepared>, (Outcome, Option<String>, usize)> {
        let previous = self
            .previous
            .take()
            .and_then(|value| Rc::try_unwrap(value).ok())
            .filter(|previous| {
                previous.originals.nodes.len() <= originals.nodes.len().saturating_mul(2)
            });
        let mut prefix = 0;
        let mut lowered = if let Some(previous) = previous {
            if self.bits == meter.bits {
                for (old, new) in previous.originals.nodes.iter().zip(&originals.nodes) {
                    meter
                        .take(1)
                        .map_err(|error| (error.into(), status.clone(), prepared_nodes))?;
                    if !same_node(old, new) {
                        break;
                    }
                    prefix += 1;
                }
            }
            previous.lowered
        } else {
            self.checkpoints = Vec::new();
            Lowered::new()
        };
        self.checkpoints.truncate(prefix);
        self.checkpoints
            .last()
            .unwrap_or(&Checkpoint::default())
            .restore(&mut lowered, prefix);
        let result = (|| {
            for node in originals.nodes.iter().skip(prefix) {
                lowered.append_operation(node, meter)?;
                self.checkpoints.push(Checkpoint::capture(&lowered));
            }
            append_roots(&mut lowered, &originals, lemmas, meter)?;
            Ok::<(), Failure>(())
        })();
        result.map_err(|error| (error.into(), status.clone(), prepared_nodes))?;
        let prepared = Rc::new(Prepared {
            originals,
            lowered,
            status,
            prepared_nodes,
        });
        self.bits = meter.bits;
        self.previous = Some(prepared.clone());
        Ok(prepared)
    }
}

#[cfg(test)]
#[path = "reuse_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "reuse_prefix_tests.rs"]
mod prefix_tests;
