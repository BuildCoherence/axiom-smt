//! Named unsat cores: shrunk, then re-solved in an isolated session before release.

use super::*;
use crate::command::{parse_named_core_command, NamedCoreCommand};
use crate::engine::bv_compose::HintLimits;
use crate::engine::unsat_core::selfcheck::{
    replay_form, resolve_subset, self_check, IsolatedAnswer, SelfCheckOutcome, SelfCheckReason,
};
use crate::engine::unsat_core::shrink::{
    shrink_guarded, shrink_until_deadline, PassLimits, ShrinkAnswer, ShrinkStatus,
};
use crate::reader::{Node, NodeKind, ReadOutcome, SExprReader, Syntax};

/// The shrink pass's work as a multiple of the first core's conflicts: under a deadline, each
/// solve's cap, with probing until the deadline (more names removed under the track's time
/// accounting than a total budget of 8, 16 or 32 times); without one, the whole pass's budget.
const SHRINK_WORK_MULTIPLE: u64 = 8;

/// Under a deadline, one bit-vector probe may spend this fraction of the walk's half of the budget,
/// so a probe that cannot be decided leaves time for the probes after it.
const BIT_VECTOR_PROBE_SHARE: u32 = 4;

// Function hints reuse the checked problem; reserve a quarter for independently replaying a
// reduction, with the original checked full list available if replay cannot finish.
const FUNCTION_HINT_REPLAY_SHARE: u32 = 4;

/// The least time a bit-vector probe gets under a deadline, so a short budget still probes.
#[allow(clippy::disallowed_methods, reason = "L B407")]
const BIT_VECTOR_PROBE_FLOOR: Duration = Duration::from_secs(1);

/// Bytes the shrink pass's selector solver may hold when its clause store next grows. The track
/// gives the whole run 30 GB; the check that answered unsat keeps its own solver alive meanwhile.
const SHRINK_MEMORY_BYTES: usize = 8 << 30;

/// A named-core command that the CLI serves itself, before ordinary command execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoreCommand {
    SetProduceUnsatCores(bool),
    GetProduceUnsatCores,
    GetUnsatCore,
}

/// Classifies `root` as a named-core command; other forms go to ordinary execution.
pub fn core_command(root: Node<'_>) -> Option<CoreCommand> {
    match parse_named_core_command(root) {
        Ok(NamedCoreCommand::SetProduceUnsatCores(enabled)) => {
            Some(CoreCommand::SetProduceUnsatCores(enabled))
        }
        Ok(NamedCoreCommand::GetProduceUnsatCores) => Some(CoreCommand::GetProduceUnsatCores),
        Ok(NamedCoreCommand::GetUnsatCore) => Some(CoreCommand::GetUnsatCore),
        Err(_) => None,
    }
}

/// Why no core names are released for the current check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NamedCoreRefusal {
    Access(NamedCoreAccessError),
    /// The captured query is not the query of the current result.
    QueryMismatch,
    /// The source is malformed or differs from the captured input.
    SourceMismatch,
    /// Neither the core nor the full name list re-solved unsat in an isolated session.
    Unverified,
}

impl From<NamedCoreAccessError> for NamedCoreRefusal {
    fn from(error: NamedCoreAccessError) -> Self {
        Self::Access(error)
    }
}

fn same_form(left: Node<'_>, right: Node<'_>) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        match (left.kind(), right.kind()) {
            (NodeKind::Atom(left), NodeKind::Atom(right))
                if left.kind() == right.kind() && left.text() == right.text() => {}
            (NodeKind::List(left), NodeKind::List(right)) if left.len() == right.len() => {
                pending.extend(left.iter().zip(right.iter()));
            }
            _ => return false,
        }
    }
    true
}

fn same_signature(left: &QuerySnapshot, right: &QuerySnapshot) -> bool {
    left.live_sorts().len() == right.live_sorts().len()
        && left
            .live_sorts()
            .zip(right.live_sorts())
            .all(|((a, _), (b, _))| left.sort_descriptor(a) == right.sort_descriptor(b))
        && left.live_declarations().len() == right.live_declarations().len()
        && left
            .live_declarations()
            .zip(right.live_declarations())
            .all(|((_, a), (_, b))| {
                a.name == b.name
                    && a.arguments.len() == b.arguments.len()
                    && a.arguments
                        .iter()
                        .zip(&b.arguments)
                        .all(|(&a, &b)| left.sort_descriptor(a) == right.sort_descriptor(b))
                    && left.sort_descriptor(a.result) == right.sort_descriptor(b.result)
            })
        && left.live_definitions().len() == right.live_definitions().len()
        && left
            .live_definitions()
            .zip(right.live_definitions())
            .all(|(a, b)| {
                a.parameters.len() == b.parameters.len()
                    && a.parameters
                        .iter()
                        .zip(&b.parameters)
                        .all(|(a, b)| left.sort_descriptor(a.sort) == right.sort_descriptor(b.sort))
                    && left.sort_descriptor(a.result) == right.sort_descriptor(b.result)
                    && same_form(
                        Syntax::from_tree(&a.original).root(),
                        Syntax::from_tree(&b.original).root(),
                    )
            })
}

fn validate_source(source: &str, query: &QuerySnapshot) -> Option<()> {
    let mut reader = SExprReader::new("named-core.smt2");
    reader.feed(source.as_bytes()).ok()?;
    reader.finish();
    let mut replay = Session::new();
    let mut assertions = query.assertions().iter();
    while let ReadOutcome::Item(form) = reader.next_form().ok()? {
        let syntax = Syntax::from_tree(&form);
        let NodeKind::List(items) = syntax.root().kind() else {
            return None;
        };
        let NodeKind::Atom(head) = items.first()?.kind() else {
            return None;
        };
        match head.text() {
            "assert" => {
                let assertion = assertions.next()?;
                let original = query.assertion_source(assertion.id)?;
                if items.len() != 2
                    || crate::elaboration::assertion_name(items.get(1)).ok()?
                        != assertion.original_name
                    || !same_form(items.get(1), Syntax::from_tree(&original.original).root())
                {
                    return None;
                }
            }
            "set-logic" | "set-option" | "set-info" | "declare-sort" | "define-sort"
            | "declare-const" | "declare-fun" | "define-fun" => {}
            _ => return None,
        }
        if parse_named_core_command(syntax.root()).is_ok() {
            continue;
        }
        replay_form(&mut replay, form)?;
    }
    if assertions.next().is_some() {
        return None;
    }
    let replayed = replay.prepare_query(&[], CheckLimits::default()).ok()?;
    same_signature(query, &replayed).then_some(())
}

/// The shrink pass gets half of the budget, so the self-check keeps at least the other half.
fn shrink_limits(limits: &CheckLimits) -> CheckLimits {
    CheckLimits {
        timeout: limits.timeout.map(|budget| budget / 2),
        ..limits.clone()
    }
}

/// The instant the shrink pass's half of the budget ends, if the budget has one.
fn pass_deadline(started: Instant, limits: &CheckLimits) -> Option<Instant> {
    shrink_limits(limits)
        .timeout
        .map(|timeout| started + timeout)
}

/// The self-check gets whatever the shrink pass left of the budget.
fn self_check_limits(limits: CheckLimits, spent: Duration) -> CheckLimits {
    CheckLimits {
        timeout: limits.timeout.map(|budget| budget.saturating_sub(spent)),
        ..limits
    }
}

/// The best core the pass refuted on its selector base, or the full name list, which the check
/// itself refuted, when the pass found no first core.
fn candidate(answer: ShrinkAnswer, named: &[AssertionId]) -> Vec<AssertionId> {
    match answer.status {
        ShrinkStatus::Unsat => answer.core,
        ShrinkStatus::Stopped(_) if !answer.first.is_empty() => answer.core,
        ShrinkStatus::Stopped(_) | ShrinkStatus::Sat | ShrinkStatus::Unknown => named.to_vec(),
    }
}

/// The names a self-check outcome clears: only a name list the isolated re-solve refuted.
fn released(
    outcome: SelfCheckOutcome,
    candidate: Vec<AssertionId>,
    named: Vec<AssertionId>,
) -> Result<Vec<AssertionId>, NamedCoreRefusal> {
    match outcome {
        SelfCheckOutcome::Verified => Ok(candidate),
        SelfCheckOutcome::FullListVerified => Ok(named),
        SelfCheckOutcome::Unavailable(_) => Err(NamedCoreRefusal::Unverified),
    }
}

/// Drops runs of names from `named` while the rest still re-solves unsat, in source order: a run
/// doubles after an unsat probe and halves after any other answer, a single name whose probe is
/// sat or undecided is kept, and a stopped probe ends the walk with the names kept so far.
fn deletion_walk(
    named: &[AssertionId],
    mut probe: impl FnMut(&[AssertionId]) -> IsolatedAnswer,
) -> Vec<AssertionId> {
    let mut kept = named.to_vec();
    let mut at = 0;
    let mut run = (kept.len() / 2).max(1);
    while at < kept.len() {
        let end = at.saturating_add(run).min(kept.len());
        let trial: Vec<_> = kept[..at].iter().chain(&kept[end..]).copied().collect();
        match probe(&trial) {
            IsolatedAnswer::Unsat => {
                kept = trial;
                run = run.saturating_mul(2);
            }
            IsolatedAnswer::Stopped => break,
            IsolatedAnswer::Sat | IsolatedAnswer::Unknown if end - at > 1 => run = (end - at) / 2,
            IsolatedAnswer::Sat | IsolatedAnswer::Unknown => at = end,
        }
    }
    kept
}

/// A probe stopped while the walk still has time ran out of its own share: it is undecided, and the
/// walk goes on.
fn within_walk(answer: IsolatedAnswer, walk_left: bool) -> IsolatedAnswer {
    match answer {
        IsolatedAnswer::Stopped if walk_left => IsolatedAnswer::Unknown,
        answer => answer,
    }
}

/// The deletion and plain bit-vector hint deadline, bounded by core size and leaving checked replay time.
fn bit_vector_deadline(started: Instant, limits: &CheckLimits, names: usize) -> Option<Instant> {
    shrink_limits(limits)
        .timeout
        .map(|timeout| started + timeout.min(core_size_budget(names)))
}

fn function_hint_deadline(started: Instant, limits: &CheckLimits, names: usize) -> Option<Instant> {
    limits.timeout.map(|timeout| {
        let hint = timeout.saturating_sub(timeout / FUNCTION_HINT_REPLAY_SHARE);
        started + hint.min(core_size_budget(names))
    })
}

/// The longest one bit-vector walk probe may run under `limits`: a share of the shrink half,
/// with a floor.
fn bit_vector_probe_cap(limits: &CheckLimits) -> Option<Duration> {
    shrink_limits(limits)
        .timeout
        .map(|walk| (walk / BIT_VECTOR_PROBE_SHARE).max(BIT_VECTOR_PROBE_FLOOR))
}

fn core_size_budget(names: usize) -> Duration {
    BIT_VECTOR_PROBE_FLOOR.saturating_mul(u32::try_from(names.max(1)).unwrap_or(u32::MAX))
}

fn quantified_shrink_budget(limits: &CheckLimits, names: usize) -> Duration {
    shrink_limits(limits)
        .timeout
        .unwrap_or_else(|| core_size_budget(names))
}

/// The names a bit-vector self-check outcome clears. A core the isolated re-solve could not
/// decide falls back to the full name list, which the check itself refuted through the same
/// checked route; only a full list that re-solved sat releases nothing.
fn released_bit_vector(
    outcome: SelfCheckOutcome,
    candidate: Vec<AssertionId>,
    named: Vec<AssertionId>,
) -> Result<Vec<AssertionId>, NamedCoreRefusal> {
    match outcome {
        SelfCheckOutcome::Verified => Ok(candidate),
        SelfCheckOutcome::FullListVerified
        | SelfCheckOutcome::Unavailable(SelfCheckReason::Unknown | SelfCheckReason::Stopped) => {
            Ok(named)
        }
        SelfCheckOutcome::Unavailable(SelfCheckReason::Sat) => Err(NamedCoreRefusal::Unverified),
    }
}

impl Session {
    /// Returns checked core names of the current assumption-free unsat check in source order.
    #[doc(hidden)]
    pub fn checked_named_core(
        &self,
        query: &QuerySnapshot,
        source: &str,
        limits: CheckLimits,
    ) -> Result<Vec<String>, NamedCoreRefusal> {
        let released: FxHashSet<_> = self
            .checked_unsat_core(query, source, limits)?
            .into_iter()
            .collect();
        Ok(query
            .assertions()
            .iter()
            .filter(|assertion| released.contains(&assertion.id))
            .filter_map(|assertion| assertion.original_name.clone())
            .collect())
    }

    /// Returns checked core ids for `query` and its live `source`, within `limits`, in source order.
    pub fn checked_unsat_core(
        &self,
        query: &QuerySnapshot,
        source: &str,
        limits: CheckLimits,
    ) -> Result<Vec<AssertionId>, NamedCoreRefusal> {
        let NamedCoreCheck(tag) = self.named_core_check()?;
        if query.owner() != tag.owner
            || query.generation() != tag.generation
            || query.mutation_epoch() != tag.mutation_epoch
        {
            return Err(NamedCoreRefusal::QueryMismatch);
        }
        let captured = query.assertions();
        validate_source(source, query).ok_or(NamedCoreRefusal::SourceMismatch)?;
        let named: Vec<_> = captured
            .iter()
            .filter(|assertion| assertion.original_name.is_some())
            .map(|assertion| assertion.id)
            .collect();
        if query.is_quantified() {
            if query.config().logic.is_bit_vector() {
                let control = CheckControl::with_runtime(&limits, self.runtime.clone());
                if !matches!(
                    resolve_subset(source, query, &named, &control, &mut EngineStats::default()),
                    IsolatedAnswer::Unsat
                ) {
                    return Err(NamedCoreRefusal::Unverified);
                }
                return Ok(named);
            }
            return Ok(self.quantified_core(query, source, named, limits));
        }
        // The bit-vector route lowers outside the IR the shrink pass's selector encoder reads.
        if query.config().logic.is_bit_vector() {
            return self.bit_vector_core(query, source, named, limits);
        }
        #[allow(clippy::disallowed_methods, reason = "R B417")]
        let started = Instant::now();
        let deadline = pass_deadline(started, &limits);
        #[allow(clippy::disallowed_methods, reason = "R B418")]
        let past_deadline = || deadline.is_some_and(|deadline| Instant::now() >= deadline);
        let control = CheckControl::with_runtime(&shrink_limits(&limits), self.runtime.clone());
        let mut stats = EngineStats::default();
        let pass_limits = PassLimits {
            past_deadline: &past_deadline,
            memory_bytes: SHRINK_MEMORY_BYTES,
        };
        let shrink = if deadline.is_some() {
            shrink_until_deadline
        } else {
            shrink_guarded
        };
        // An array check shrinks on the query its route refuted: its own names, then lemmas.
        let base = if query.config().logic == Logic::QfAx {
            self.array_core_base(query)
                .ok_or(NamedCoreRefusal::QueryMismatch)?
        } else {
            query
        };
        let answer = shrink(
            base,
            &named,
            &control,
            SHRINK_WORK_MULTIPLE,
            &pass_limits,
            &mut stats,
        );
        let candidate = candidate(answer, &named);
        #[allow(clippy::disallowed_methods, reason = "R B419")]
        let control = CheckControl::with_runtime(
            &self_check_limits(limits, started.elapsed()),
            self.runtime.clone(),
        );
        let outcome = self_check(source, query, &candidate, &control, &mut stats);
        let released: FxHashSet<_> = released(outcome, candidate, named)?.into_iter().collect();
        Ok(captured
            .iter()
            .map(|assertion| assertion.id)
            .filter(|id| released.contains(id))
            .collect())
    }

    pub(crate) fn isolated_quantified_answer(
        &self,
        query: &QuerySnapshot,
        control: &CheckControl,
    ) -> IsolatedAnswer {
        match self.propose_quantified_decision(query, control) {
            Ok(FinalDecision::Proposed(ProposedResult {
                #[cfg(any(test, feature = "certify"))]
                    kind: ResultKind::QuantifiedUnsat(_),
                ..
            })) => {
                #[cfg(any(test, feature = "certify"))]
                {
                    IsolatedAnswer::Unsat
                }
                #[cfg(not(any(test, feature = "certify")))]
                {
                    IsolatedAnswer::Unknown
                }
            }
            Err(ProducerFailure::Stopped(_)) => IsolatedAnswer::Stopped,
            _ => IsolatedAnswer::Unknown,
        }
    }

    fn quantified_core(
        &self,
        query: &QuerySnapshot,
        source: &str,
        named: Vec<AssertionId>,
        limits: CheckLimits,
    ) -> Vec<AssertionId> {
        let hint = {
            #[cfg(any(test, feature = "certify"))]
            {
                self.current_result().and_then(|result| match &result.kind {
                    ResultKind::QuantifiedUnsat(result) => result.1.as_deref(),
                    _ => None,
                })
            }
            #[cfg(not(any(test, feature = "certify")))]
            {
                None::<&[AssertionId]>
            }
        };
        self.quantified_core_from(query, source, named, limits, hint)
    }

    fn quantified_core_from(
        &self,
        query: &QuerySnapshot,
        source: &str,
        named: Vec<AssertionId>,
        limits: CheckLimits,
        hint: Option<&[AssertionId]>,
    ) -> Vec<AssertionId> {
        #[allow(clippy::disallowed_methods, reason = "R B421")]
        let started = Instant::now();
        let budget = quantified_shrink_budget(&limits, named.len());
        let mut stats = EngineStats::default();
        #[allow(clippy::disallowed_methods, reason = "R B424")]
        let mut probe = |keep: &[AssertionId]| {
            #[allow(clippy::disallowed_methods, reason = "R B422")]
            let left = budget.saturating_sub(started.elapsed());
            if left.is_zero() {
                return IsolatedAnswer::Stopped;
            }
            let control = CheckControl::with_runtime(
                &CheckLimits {
                    timeout: Some(left / BIT_VECTOR_PROBE_SHARE),
                    ..limits.clone()
                },
                self.runtime.clone(),
            );
            within_walk(
                resolve_subset(source, query, keep, &control, &mut stats),
                started.elapsed() < budget,
            )
        };
        let mut kept = named;
        if let Some(hint) = hint {
            let hint: FxHashSet<_> = hint.iter().copied().collect();
            let trial: Vec<_> = kept
                .iter()
                .copied()
                .filter(|id| hint.contains(id))
                .collect();
            if trial.len() < kept.len() && probe(&trial) == IsolatedAnswer::Unsat {
                kept = trial;
            }
        }
        deletion_walk(&kept, probe)
    }

    /// The core of a bit-vector check: an unchecked first core from the hint solver within the
    /// hint share of `limits`, then [`Self::bit_vector_core_from`].
    fn bit_vector_core(
        &self,
        query: &QuerySnapshot,
        source: &str,
        named: Vec<AssertionId>,
        limits: CheckLimits,
    ) -> Result<Vec<AssertionId>, NamedCoreRefusal> {
        #[allow(clippy::disallowed_methods, reason = "R B425")]
        let started = Instant::now();
        let functions = super::uf_bit_vector::has_functions(query);
        let deadline = if functions {
            function_hint_deadline(started, &limits, named.len())
        } else {
            bit_vector_deadline(started, &limits, named.len())
        };
        let control = CheckControl::with_runtime(&limits, self.runtime.clone());
        let hint_limits = HintLimits {
            first: deadline,
            trim: deadline,
            probe: bit_vector_probe_cap(&limits).unwrap_or(Duration::MAX),
        };
        let hint = if functions {
            #[allow(clippy::disallowed_methods, reason = "R B427")]
            let hint_control = CheckControl::with_runtime(
                &CheckLimits {
                    timeout: deadline.map(|end| end.saturating_duration_since(Instant::now())),
                    ..limits.clone()
                },
                self.runtime.clone(),
            );
            self.current_function_bit_vector_root_hint(query, &named, &hint_control, hint_limits)
        } else {
            Session::bit_vector_root_hint(query, &named, &control, hint_limits)
        };
        self.bit_vector_core_from(query, source, named, limits, started, hint)
            .0
    }

    /// The core of a bit-vector check from `hint` (names, all necessary), requested at `started`:
    /// a minimal hint or a reduced function hint is the candidate; otherwise the deletion walk
    /// re-solves reduced sources through the public bit-vector route, from the hint's names, or
    /// from the full list when there is no hint, until [`bit_vector_deadline`]. Then
    /// [`Self::bit_vector_release`] checks the candidate with the rest of `limits`. Also returns
    /// the number of walk probes.
    fn bit_vector_core_from(
        &self,
        query: &QuerySnapshot,
        source: &str,
        named: Vec<AssertionId>,
        limits: CheckLimits,
        started: Instant,
        hint: Option<(Vec<AssertionId>, bool)>,
    ) -> (Result<Vec<AssertionId>, NamedCoreRefusal>, u32) {
        let deadline = bit_vector_deadline(started, &limits, named.len());
        let probe_cap = bit_vector_probe_cap(&limits);
        let mut probes = 0;
        #[allow(clippy::disallowed_methods, reason = "R B430")]
        let candidate = match hint {
            Some((core, true)) => core,
            Some((core, false))
                if super::uf_bit_vector::has_functions(query) && core.len() < named.len() =>
            {
                core
            }
            hint => {
                let start = hint.map_or_else(|| named.clone(), |(core, _)| core);
                let mut stats = EngineStats::default();
                deletion_walk(&start, |keep| {
                    probes += 1;
                    #[allow(clippy::disallowed_methods, reason = "R B428")]
                    let left =
                        deadline.map(|deadline| deadline.saturating_duration_since(Instant::now()));
                    if left == Some(Duration::ZERO) {
                        return IsolatedAnswer::Stopped;
                    }
                    let probe = CheckLimits {
                        timeout: left.zip(probe_cap).map(|(left, cap)| left.min(cap)),
                        ..limits.clone()
                    };
                    let control = CheckControl::with_runtime(&probe, self.runtime.clone());
                    within_walk(
                        resolve_subset(source, query, keep, &control, &mut stats),
                        deadline.is_some_and(|deadline| Instant::now() < deadline),
                    )
                })
            }
        };
        if candidate.len() == named.len() {
            return (Ok(named), probes);
        }
        #[allow(clippy::disallowed_methods, reason = "R B431")]
        let release = self.bit_vector_release(
            query,
            source,
            candidate,
            named,
            self_check_limits(limits, started.elapsed()),
        );
        (release, probes)
    }

    /// Releases `candidate` when its reduced source re-solves unsat through the checked route
    /// under `limits`, and otherwise the full name list (see [`released_bit_vector`]).
    fn bit_vector_release(
        &self,
        query: &QuerySnapshot,
        source: &str,
        candidate: Vec<AssertionId>,
        named: Vec<AssertionId>,
        limits: CheckLimits,
    ) -> Result<Vec<AssertionId>, NamedCoreRefusal> {
        let control = CheckControl::with_runtime(&limits, self.runtime.clone());
        let outcome = self_check(
            source,
            query,
            &candidate,
            &control,
            &mut EngineStats::default(),
        );
        released_bit_vector(outcome, candidate, named)
    }
}

#[cfg(test)]
#[path = "tests/named_core_tests.rs"]
mod tests;
