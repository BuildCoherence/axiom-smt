//! Probe bounds for many-sorted model search. A private ground problem
//! restricts only observed applications, with one named range per result
//! sort. Its conflicts suggest where to grow. Neither answer supplies
//! evidence for the original query.

use super::*;
use crate::engine::unsat_core;

// Growing an unquantified sort can enlarge tables, but never multiplies
// binder tuples. The cell limit still applies to all completed tables.
const MAX_UNQUANTIFIED: usize = 16;

#[derive(Default)]
pub(super) struct Range {
    pub(super) quantified: bool,
    terms: Vec<Term>,
    anchors: Vec<Term>,
}

impl<'a> Problem<'a> {
    pub(super) fn range(&mut self, sort: Sort) -> Result<(&mut Range, &mut Poller<'a>), Failure> {
        let ranges = self.ranges.as_mut().ok_or(Failure::Incomplete)?;
        self.storage.reserve_map(ranges, 1)?;
        Ok((ranges.entry(sort).or_default(), &mut self.storage))
    }

    pub(super) fn record_range(
        &mut self,
        sort: Sort,
        term: Term,
        constant: bool,
    ) -> Result<(), Failure> {
        if sort == self.source.bool_sort() {
            return Ok(());
        }
        let limit = self.universes[&sort].len();
        let (range, storage) = self.range(sort)?;
        // With k representatives, keep up to k distinct source constants
        // in range even if a probe relaxes the other applications. Otherwise
        // a constant can escape all universal instances of its sort and
        // repeatedly suggest growing that sort instead of its consumers.
        if constant && range.anchors.len() < limit && !range.anchors.contains(&term) {
            storage.reserve(&mut range.anchors, 1)?;
            range.anchors.push(term);
        }
        let terms = &mut range.terms;
        storage.reserve(terms, 1)?;
        terms.push(term);
        Ok(())
    }

    fn grow(mut self, sizes: &mut [usize]) -> Result<bool, Failure> {
        self.instantiate()?;
        let mut ranges = self.ranges.take().ok_or(Failure::Incomplete)?;
        let mut named = Vec::new();
        let mut positions = HashMap::new();
        self.storage.reserve(&mut named, ranges.len())?;
        self.storage.reserve_map(&mut positions, ranges.len())?;
        let mut choices = Vec::new();
        self.storage.reserve(&mut choices, MAX_UNQUANTIFIED)?;
        let sorts = self
            .source
            .live_sorts()
            .filter(|(sort, _)| *sort != self.source.bool_sort());
        for (i, (sort, _)) in sorts.enumerate() {
            self.control.poll()?;
            let Some(Range {
                mut terms,
                anchors,
                quantified,
            }) = ranges.remove(&sort)
            else {
                continue;
            };
            if terms.is_empty() {
                continue;
            }
            for term in &mut terms {
                let fixed = anchors.contains(term);
                self.control.poll()?;
                choices.clear();
                for &value in &self.universes[&sort] {
                    choices.push(self.session.construct(Operator::Equal, &[*term, value])?);
                }
                *term = self.apply(Operator::Or, &choices)?;
                if fixed {
                    self.session.assert(*term, None)?;
                }
            }
            let bound = self.apply(Operator::And, &terms)?;
            let limit = if quantified {
                MAX_CARDINALITY
            } else {
                MAX_UNQUANTIFIED
            };
            if sizes[i] >= limit {
                self.session.assert(bound, None)?;
                continue;
            }
            let id = self.session.assert(bound, Some(format!("range{i}")))?;
            named.push(id);
            positions.insert(id, i);
        }
        let (limits, capture) = self.control.capture_control();
        let prepared =
            self.session
                .prepare_controlled_query_inputs_with_control(&[], limits, capture)?;
        if let Some(reason) = prepared.stop_reason() {
            return Err(reason.into());
        }
        let snapshot = prepared.snapshot().ok_or(Failure::Incomplete)?;
        let relaxed =
            unsat_core::relax_ranges(snapshot, &named, self.control)?.ok_or(Failure::Incomplete)?;
        if relaxed.is_empty() {
            return Ok(false);
        }
        for id in relaxed {
            self.control.poll()?;
            let size = &mut sizes[*positions.get(&id).ok_or(Failure::Incomplete)?];
            *size += 1;
        }
        Ok(true)
    }
}

pub(super) fn propose(
    source: &QuerySnapshot,
    sizes: &mut [usize],
    control: &CheckControl,
) -> Result<Option<CandidateEnvelope>, Failure> {
    for _ in 0..16 {
        if !Problem::build(source, sizes, control, true)?.grow(sizes)? {
            let mut model = Problem::new(source, sizes, control)?;
            model.allow_smaller_domains()?;
            return model.solve();
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::quantified_eval::finite::{
        evaluate_finite, EvaluationBudget, EvaluationOutcome,
    };

    #[test]
    fn unquantified_results_can_outgrow_the_binder_limit() {
        let mut text = String::from("(declare-sort R 0)");
        for i in 0..15 {
            text.push_str(&format!(
                "(declare-sort S{i} 0)(declare-fun a{i} () S{i})
                 (assert (forall ((x S{i})) (= x a{i})))"
            ));
        }
        for i in 0..5 {
            text.push_str(&format!("(declare-fun f{i} (Bool) R)"));
        }
        text.push_str("(assert (distinct (f0 false) (f1 false) (f2 false) (f3 false) (f4 false)))");
        let source = crate::query::quantified::smtlib_reader::read(&text, false).unwrap();
        let control =
            CheckControl::new(&crate::query::CheckLimits::default()).within_work(WORK_LIMIT);
        let found = find_model(&source.snapshot, &control, |candidate| {
            assert!(matches!(
                evaluate_finite(
                    &source.snapshot,
                    &candidate,
                    &control,
                    EvaluationBudget::default()
                ),
                Ok(EvaluationOutcome::Satisfied(_))
            ));
            Ok(Some(()))
        })
        .unwrap();
        assert_eq!(found, Some(()));
    }

    #[test]
    fn dependent_function_results_grow_without_forcing_unrelated_sorts() {
        let mut text = String::from(
            "(declare-sort X 0)(declare-sort Y 0)
            (declare-fun next (X) Y)(declare-fun test (Y Bool) Bool)",
        );
        for (i, value) in ["true", "false", "v"].iter().enumerate() {
            text.push_str(&format!(
                "(declare-const a{i} X)
                (assert (forall ((v Bool)) (= (test (next a{i}) v) {value})))"
            ));
        }
        for i in 0..16 {
            text.push_str(&format!(
                "(declare-sort S{i} 0)(declare-const k{i} S{i})
                (assert (forall ((x S{i})) (= x k{i})))"
            ));
        }
        let source = crate::query::quantified::smtlib_reader::read(&text, false).unwrap();
        let control =
            CheckControl::new(&crate::query::CheckLimits::default()).within_work(PHASE_WORK_LIMIT);
        let mut sizes = vec![1; 18];
        let candidate = propose(&source.snapshot, &mut sizes, &control)
            .ok()
            .flatten()
            .unwrap();
        assert!(matches!(
            evaluate_finite(
                &source.snapshot,
                &candidate,
                &control,
                EvaluationBudget::default()
            ),
            Ok(EvaluationOutcome::Satisfied(_))
        ));
        assert!(sizes[2..].iter().all(|&size| size == 1));
    }
}
