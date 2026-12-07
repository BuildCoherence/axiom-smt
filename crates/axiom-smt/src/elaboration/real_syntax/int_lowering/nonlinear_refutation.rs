use super::*;
use crate::certify::real_relaxation::{refinement, RealGraph};
use crate::elaboration::real_syntax::lowering::NonlinearSource;
use crate::engine::theory::lra::integer_join::{self, JoinAnswer, JoinRun};

pub(super) struct Request<'a> {
    source: &'a mut NonlinearSource,
    original: &'a Originals,
    claims: &'a [refinement::Claim],
}

struct Owner {
    prepared: Rc<Prepared>,
    problem: Problem,
    binding: Rc<()>,
}

struct IntegerAcceptance {
    prepared: Rc<Prepared>,
    receipt: IntegerReceipt,
}

struct Accepted {
    owner: Owner,
    integer: IntegerAcceptance,
    support: Vec<usize>,
    original_roots: usize,
}

fn graph(original: &Originals) -> RealGraph<'_> {
    RealGraph {
        nodes: &original.nodes,
        roots: &original.roots,
        symbols: &original.symbols,
    }
}

impl Owner {
    fn new(prepared: Rc<Prepared>, problem: Problem) -> Self {
        Self {
            prepared,
            problem,
            binding: Rc::new(()),
        }
    }

    fn search(
        &self,
        control: Rc<CheckControl>,
        limits: Limits,
    ) -> Result<IntegerAcceptance, JoinRun> {
        let run = integer_join::check_integer_full_with_branching(
            &self.problem,
            control,
            limits.branches,
            limits.pivots,
            self.binding.clone(),
            integer_join::Branching::Variables,
        );
        #[cfg(test)]
        let run = faults::answer(run);
        match run.answer {
            JoinAnswer::FullUnsat { receipt } => Ok(IntegerAcceptance {
                prepared: Rc::clone(&self.prepared),
                receipt,
            }),
            _ => Err(run),
        }
    }

    fn accept(
        self,
        integer: IntegerAcceptance,
        request: Request<'_>,
        control: &CheckControl,
        limits: Limits,
    ) -> Result<Accepted, Outcome> {
        control.poll().map_err(Outcome::Stopped)?;
        if !Rc::ptr_eq(&self.prepared, &integer.prepared)
            || !integer.receipt.verifies(&self.binding, control)
        {
            return Err(Outcome::Defect("integer preparation identity".into()));
        }
        #[cfg(test)]
        faults::between_receipts(control);
        control.poll().map_err(Outcome::Stopped)?;
        request
            .source
            .matches(request.original, control)
            .map_err(|reason| {
                Outcome::Refused(Refusal::RelaxationBinding {
                    reason: format!("nonlinear source: {reason:?}"),
                })
            })?;
        let original = graph(request.original);
        let relaxed = graph(&self.prepared.originals);
        let schema = refinement::check(
            &original,
            &relaxed,
            request.claims,
            limits.work,
            limits.bits,
            control,
        )
        .map_err(|reason| {
            Outcome::Refused(Refusal::RelaxationBinding {
                reason: format!("nonlinear schema: {reason:?}"),
            })
        })?;
        if !schema.matches(&original, &relaxed, request.claims) {
            return Err(Outcome::Defect("nonlinear preparation identity".into()));
        }
        let mut support = full_support(
            integer.receipt.support(),
            &super::super::backend::sources(&self.prepared.lowered),
            self.prepared.originals.roots.len(),
            control,
        )?;
        support.retain(|&position| position < request.original.roots.len());
        control.poll().map_err(Outcome::Stopped)?;
        Ok(Accepted {
            owner: self,
            integer,
            support,
            original_roots: request.original.roots.len(),
        })
    }
}

impl Accepted {
    fn publish(self, control: &CheckControl) -> Outcome {
        if let Err(reason) = control.poll() {
            return Outcome::Stopped(reason);
        }
        if !Rc::ptr_eq(&self.owner.prepared, &self.integer.prepared)
            || !self.integer.receipt.verifies(&self.owner.binding, control)
            || self
                .support
                .iter()
                .any(|&position| position >= self.original_roots)
        {
            return Outcome::Defect("nonlinear refutation authority".into());
        }
        Outcome::Unsat
    }
}

impl Request<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn run(
        self,
        mut row: ResultRow,
        prepared: Rc<Prepared>,
        problem: Problem,
        parsed: Parsed,
        read_binding: Bound,
        control: Rc<CheckControl>,
        limits: Limits,
    ) -> ResultRow {
        let owner = Owner::new(prepared, problem);
        match owner.search(control.clone(), limits) {
            Ok(integer) => {
                row.raw_answer = "unsat";
                row.outcome = match owner.accept(integer, self, &control, limits) {
                    Ok(accepted) => accepted.publish(&control),
                    Err(outcome) => outcome,
                };
            }
            Err(run) => {
                row.raw_answer = match run.raw {
                    crate::engine::sat::SolveResult::Sat => "sat",
                    crate::engine::sat::SolveResult::Unsat => "unsat",
                    crate::engine::sat::SolveResult::Unknown => "unknown",
                };
                row.outcome = match run.answer {
                    JoinAnswer::CheckedSat { values } | JoinAnswer::DefaultSat { values } => {
                        let mut meter = Meter {
                            control: &control,
                            used: 0,
                            bound: limits.work,
                            bits: limits.bits,
                        };
                        let original = &owner.prepared.originals;
                        let lowered = &owner.prepared.lowered;
                        let candidate = boolean_values(
                            lowered.input.integer_variables,
                            owner.problem.variables,
                            &values,
                            &mut meter,
                        )
                        .and_then(|booleans| {
                            candidate(original, lowered, &values, &booleans, &mut meter)
                        });
                        match candidate {
                            Err(failure) => failure.into(),
                            Ok(model) => {
                                match validate_candidate(original, &model, limits, &control) {
                                    Err(outcome) => outcome,
                                    Ok(verdict) => match judged(&read_binding, &parsed, model) {
                                        Err(outcome) => outcome,
                                        Ok(model) => {
                                            row.model = Some(model);
                                            row.model_verdict = verdict;
                                            Outcome::CheckedSat
                                        }
                                    },
                                }
                            }
                        }
                    }
                    JoinAnswer::Stopped(reason) => Outcome::Stopped(reason),
                    JoinAnswer::Incomplete { detail } => {
                        row.model_verdict = detail;
                        Outcome::Incomplete {
                            stage: "integer-refinement",
                            bound: limits.branches,
                        }
                    }
                    JoinAnswer::Defect(reason) => Outcome::Defect(reason),
                    JoinAnswer::CheckedUnsat
                    | JoinAnswer::DefaultUnsat
                    | JoinAnswer::FullUnsat { .. } => {
                        Outcome::Defect("nonlinear refutation lacks bound Full evidence".into())
                    }
                };
            }
        }
        row
    }
}

pub(in crate::elaboration::real_syntax) fn run_nonlinear_refinement(
    input: &mut impl Read,
    source: &mut NonlinearSource,
    original: &Originals,
    claims: &[refinement::Claim],
    control: Rc<CheckControl>,
    limits: Limits,
) -> ResultRow {
    let mut full = FullObservation {
        binding: Rc::new(()),
        receipt: None,
        support: None,
        nonlinear: Some(Request {
            source,
            original,
            claims,
        }),
    };
    run_mode_with_full(
        input,
        "nonlinear refinement",
        RealSyntaxLogic::QfLia,
        control,
        limits,
        false,
        None,
        None,
        Some(&[]),
        Some(&mut full),
        None,
        None,
        IntegerSearch::Ordinary,
    )
}

#[cfg(test)]
#[path = "nonlinear_refutation_tests.rs"]
mod tests;

#[cfg(test)]
mod faults {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        pub(super) static NATIVE_ONLY: Cell<bool> = const { Cell::new(false) };
        pub(super) static STOP_AFTER_INTEGER: Cell<bool> = const { Cell::new(false) };
    }

    pub(super) fn answer(mut run: JoinRun) -> JoinRun {
        if NATIVE_ONLY.with(Cell::get) {
            run.raw = crate::engine::sat::SolveResult::Unsat;
            run.answer = JoinAnswer::DefaultUnsat;
        }
        run
    }

    pub(super) fn between_receipts(control: &CheckControl) {
        if STOP_AFTER_INTEGER.with(Cell::get) {
            control
                .cancellation()
                .expect("test cancellation token")
                .cancel();
        }
    }
}
