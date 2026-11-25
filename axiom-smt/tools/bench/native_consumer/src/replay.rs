use std::collections::HashMap;
use std::time::{Duration, Instant};

use axiom_smt::query::{CheckLimits, ProofMode, QuerySnapshot, SessionConfig};
use axiom_smt::session::{AssertionId, CheckError, CheckStatus, PreparedCheck, Session};
use axiom_smt::term::{Declaration, Operator, Sort, Term};

use crate::trace::{OpRow, Trace};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Prepare,
    Solve,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ReplayOptions {
    pub continue_after_error: bool,
    pub competition_checks: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedCheck {
    pub ordinal: usize,
    pub generation: u64,
    pub mutation_epoch: Option<u64>,
    pub stop_reason: Option<String>,
    pub live_sorts: Vec<usize>,
    pub live_declarations: Vec<usize>,
    pub assertions: Vec<(usize, usize, Option<String>)>,
    pub assumptions: Vec<(usize, usize, bool)>,
    pub timeout_ms: Option<u128>,
    pub proof_mode: ProofMode,
    pub status: Option<CheckStatus>,
    pub error: Option<CheckError>,
    pub values: Vec<(usize, String)>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PhaseCosts {
    pub setup_ns: u128,
    pub construction_ns: u128,
    pub check_artifacts_ns: u128,
}

#[derive(Default)]
struct Scope {
    sorts: Vec<usize>,
    declarations: Vec<usize>,
    assertions: Vec<usize>,
}

struct Replay<'a> {
    trace: &'a Trace,
    session: Session,
    config: SessionConfig,
    sorts: Vec<Option<Sort>>,
    declarations: Vec<Option<Declaration>>,
    terms: Vec<Option<Term>>,
    assertions: HashMap<usize, (AssertionId, Term, Option<String>)>,
    scopes: Vec<Scope>,
    live_sorts: Vec<usize>,
    live_declarations: Vec<usize>,
    live_assertions: Vec<usize>,
    costs: PhaseCosts,
    options: ReplayOptions,
}

fn index(value: &str) -> Result<usize, String> {
    value.parse().map_err(|_| format!("invalid index: {value}"))
}

fn check_fields(data: &str) -> Result<(usize, u64, Option<Duration>, &str), String> {
    let (head, assumptions) = data.split_once(':').ok_or("check data missing")?;
    let parts = head.split(',').collect::<Vec<_>>();
    if parts.len() != 4 {
        return Err("check data fields missing".into());
    }
    let ordinal = index(parts[0])?;
    let epoch = parts[2].parse().map_err(|_| "invalid check epoch")?;
    let timeout = if parts[3] == "-" {
        None
    } else {
        Some(Duration::from_millis(
            parts[3].parse().map_err(|_| "invalid timeout")?,
        ))
    };
    Ok((ordinal, epoch, timeout, assumptions))
}

impl<'a> Replay<'a> {
    fn charge_check(&mut self, started: Instant, construction_before: u128) {
        let typed_ns = self.costs.construction_ns - construction_before;
        self.costs.check_artifacts_ns += started.elapsed().as_nanos().saturating_sub(typed_ns);
    }

    fn new(trace: &'a Trace, config: SessionConfig) -> Result<Self, String> {
        let session =
            Session::try_with_config(config).map_err(|error| format!("session: {error:?}"))?;
        let mut sorts = vec![None; trace.sorts.len() + 1];
        sorts[0] = Some(session.bool_sort());
        Ok(Self {
            trace,
            session,
            config,
            sorts,
            declarations: vec![None; trace.declarations.len() + 1],
            terms: vec![None; trace.terms.len()],
            assertions: HashMap::new(),
            scopes: vec![Scope::default()],
            live_sorts: Vec::new(),
            live_declarations: Vec::new(),
            live_assertions: Vec::new(),
            costs: PhaseCosts::default(),
            options: ReplayOptions::default(),
        })
    }

    fn check(
        &mut self,
        prepared: PreparedCheck,
    ) -> Result<Result<CheckStatus, CheckError>, String> {
        let result = if self.options.competition_checks {
            let (result, rebuild) = self.session.check_prepared_competition(prepared);
            if rebuild {
                self.session
                    .rebuild_after_check_panic()
                    .map_err(|error| format!("check recovery: {error:?}"))?;
            }
            result
        } else {
            self.session.check_prepared(prepared)
        };
        Ok(result)
    }

    fn solve_record(
        &mut self,
        prepared: PreparedCheck,
        record: &mut ObservedCheck,
    ) -> Result<(), String> {
        match self.check(prepared)? {
            Ok(status) => record.status = Some(status),
            Err(error) if self.options.continue_after_error => record.error = Some(error),
            Err(error) => return Err(format!("check and required artifacts: {error:?}")),
        }
        Ok(())
    }

    fn sort(&self, id: usize) -> Result<Sort, String> {
        self.sorts
            .get(id)
            .copied()
            .flatten()
            .ok_or_else(|| format!("sort {id} is not live"))
    }

    fn declaration(&self, id: usize) -> Result<Declaration, String> {
        self.declarations
            .get(id)
            .copied()
            .flatten()
            .ok_or_else(|| format!("declaration {id} is not live"))
    }

    fn operator(&self, text: &str) -> Result<Operator, String> {
        Ok(match text {
            "bool:0" => Operator::BoolConst(false),
            "bool:1" => Operator::BoolConst(true),
            "equal" => Operator::Equal,
            "distinct" => Operator::Distinct,
            "not" => Operator::Not,
            "and" => Operator::And,
            "or" => Operator::Or,
            "implies" => Operator::Implies,
            "xor" => Operator::Xor,
            "ite" => Operator::Ite,
            _ => Operator::Apply(
                self.declaration(index(
                    text.strip_prefix("apply:")
                        .ok_or("unknown typed operator")?,
                )?)?,
            ),
        })
    }

    fn term(&mut self, id: usize) -> Result<Term, String> {
        if let Some(term) = self.terms.get(id).copied().flatten() {
            return Ok(term);
        }
        let mut seen = vec![false; self.trace.terms.len()];
        let mut pending = vec![id];
        let mut needed = Vec::new();
        while let Some(current) = pending.pop() {
            let row = self.trace.terms.get(current).ok_or("unknown term")?;
            if self.terms[current].is_some() || seen[current] {
                continue;
            }
            seen[current] = true;
            needed.push(current);
            pending.extend(row.arguments.iter().copied());
        }
        // Trace validation requires every child ID to precede its parent ID.
        needed.sort_unstable();
        for current in needed {
            let row = &self.trace.terms[current];
            let children = row
                .arguments
                .iter()
                .map(|&child| {
                    self.terms
                        .get(child)
                        .copied()
                        .flatten()
                        .ok_or("unconstructed child".into())
                })
                .collect::<Result<Vec<_>, String>>()?;
            let op = self.operator(&row.operator)?;
            let term = self
                .session
                .construct(op, &children)
                .map_err(|error| format!("construct term {current}: {error:?}"))?;
            if self
                .session
                .term_sort(term)
                .map_err(|error| format!("term sort: {error:?}"))?
                != self.sort(row.sort)?
            {
                return Err(format!("constructed term {current} has wrong sort"));
            }
            self.terms[current] = Some(term);
        }
        self.terms[id].ok_or("term root unconstructed".into())
    }

    fn retire_scope(&mut self, scope: Scope) {
        for id in scope.sorts {
            self.live_sorts.retain(|live| *live != id);
        }
        for id in scope.declarations {
            self.live_declarations.retain(|live| *live != id);
        }
        for id in scope.assertions {
            self.live_assertions.retain(|live| *live != id);
            self.assertions.remove(&id);
        }
    }

    fn reset_tracking(&mut self, full: bool) {
        self.sorts.fill(None);
        self.sorts[0] = Some(self.session.bool_sort());
        self.declarations.fill(None);
        self.scopes = vec![Scope::default()];
        self.live_sorts.clear();
        self.live_declarations.clear();
        self.live_assertions.clear();
        self.assertions.clear();
        if full {
            self.terms.fill(None);
        }
    }

    fn source_term(&self, handle: Term) -> Result<usize, String> {
        self.terms
            .iter()
            .position(|candidate| *candidate == Some(handle))
            .ok_or("snapshot contains unmapped term".into())
    }

    fn source_sort(&self, handle: Sort) -> Result<usize, String> {
        self.sorts
            .iter()
            .position(|candidate| *candidate == Some(handle))
            .ok_or("snapshot contains unmapped sort".into())
    }

    fn source_declaration(&self, handle: Declaration) -> Result<usize, String> {
        self.declarations
            .iter()
            .position(|candidate| *candidate == Some(handle))
            .ok_or("snapshot contains unmapped declaration".into())
    }

    fn verify_term(&self, snapshot: &QuerySnapshot, id: usize) -> Result<(), String> {
        let mut seen = vec![false; self.trace.terms.len()];
        let mut pending = vec![id];
        while let Some(current) = pending.pop() {
            let row = self.trace.terms.get(current).ok_or("unknown term")?;
            if seen[current] {
                continue;
            }
            seen[current] = true;
            let handle = self.terms[current].ok_or("unconstructed term")?;
            let actual = snapshot
                .term(handle)
                .ok_or("snapshot omits reachable term")?;
            if actual.sort != self.sort(row.sort)? || actual.arguments.len() != row.arguments.len()
            {
                return Err("snapshot term sort or arity differs".into());
            }
            let operator = self.operator(&row.operator)?;
            if actual.operator != operator {
                return Err("snapshot term operator differs".into());
            }
            for (&actual_child, &source_child) in actual.arguments.iter().zip(&row.arguments) {
                if self.terms.get(source_child).copied().flatten() != Some(actual_child) {
                    return Err("snapshot term child differs".into());
                }
                pending.push(source_child);
            }
        }
        Ok(())
    }

    fn observe(
        &self,
        snapshot: &QuerySnapshot,
        ordinal: usize,
        epoch: u64,
        timeout: Option<Duration>,
        assumption_ids: &[usize],
    ) -> Result<ObservedCheck, String> {
        if snapshot.generation() != self.session.query_generation()
            || snapshot.mutation_epoch() != epoch
            || snapshot.config() != self.config
            || snapshot.limits().timeout != timeout
            || snapshot.limits().cancellation.is_some()
        {
            return Err("observed snapshot generation, epoch, config, or limits differ".into());
        }
        let live_sorts = snapshot
            .live_sorts()
            .map(|(handle, view)| {
                let id = self.source_sort(handle)?;
                if view.name.as_deref() != Some(self.trace.sorts[id - 1].1.as_str()) {
                    return Err("snapshot sort name differs".into());
                }
                Ok(id)
            })
            .collect::<Result<Vec<_>, String>>()?;
        let live_declarations = snapshot
            .live_declarations()
            .map(|(handle, view)| {
                let id = self.source_declaration(handle)?;
                let expected = &self.trace.declarations[id - 1];
                if view.name != expected.1
                    || view
                        .arguments
                        .iter()
                        .map(|&sort| self.source_sort(sort))
                        .collect::<Result<Vec<_>, _>>()?
                        != expected.2
                    || self.source_sort(view.result)? != expected.3
                {
                    return Err("snapshot declaration signature differs".into());
                }
                Ok(id)
            })
            .collect::<Result<Vec<_>, String>>()?;
        if live_sorts != self.live_sorts
            || live_declarations != self.live_declarations
            || snapshot.live_definitions().next().is_some()
        {
            return Err("observed live signature differs".into());
        }
        let assertions = snapshot
            .assertions()
            .iter()
            .map(|assertion| {
                let id = self
                    .live_assertions
                    .iter()
                    .copied()
                    .find(|id| {
                        self.assertions
                            .get(id)
                            .is_some_and(|row| row.0 == assertion.id)
                    })
                    .ok_or("snapshot assertion identity unknown")?;
                let expected = self.assertions.get(&id).ok_or("assertion missing")?;
                if assertion.term != expected.1
                    || assertion.original_name != expected.2
                    || assertion.source().is_some()
                {
                    return Err("observed assertion differs".into());
                }
                let root = self.source_term(assertion.term)?;
                self.verify_term(snapshot, root)?;
                Ok((id, root, assertion.original_name.clone()))
            })
            .collect::<Result<Vec<_>, String>>()?;
        if assertions.iter().map(|row| row.0).collect::<Vec<_>>() != self.live_assertions {
            return Err("observed assertion order differs".into());
        }
        let assumptions = snapshot
            .assumptions()
            .iter()
            .enumerate()
            .map(|(i, assumption)| {
                let root = self.source_term(assumption.term)?;
                let atom = self.source_term(assumption.atom)?;
                if root != assumption_ids[i] || snapshot.assumption_source(i).is_some() {
                    return Err("observed assumption differs".into());
                }
                self.verify_term(snapshot, root)?;
                Ok((root, atom, assumption.negated))
            })
            .collect::<Result<Vec<_>, String>>()?;
        if assumptions.len() != assumption_ids.len() {
            return Err("observed assumption count differs".into());
        }
        Ok(ObservedCheck {
            ordinal,
            generation: snapshot.generation(),
            mutation_epoch: Some(snapshot.mutation_epoch()),
            stop_reason: None,
            live_sorts,
            live_declarations,
            assertions,
            assumptions,
            timeout_ms: timeout.map(|value| value.as_millis()),
            proof_mode: snapshot.config().proof_mode,
            status: None,
            error: None,
            values: Vec::new(),
        })
    }

    fn apply(
        &mut self,
        op: &OpRow,
        mode: Mode,
        requested: &[usize],
        observed: &mut Vec<ObservedCheck>,
    ) -> Result<(), String> {
        let started = Instant::now();
        let construction_before = self.costs.construction_ns;
        if self.session.query_generation() != op.native_before {
            return Err(format!(
                "native generation before operation {} differs",
                op.ordinal
            ));
        }
        match op.kind.as_str() {
            "declare-sort" => {
                let id = op.source_id.ok_or("sort ID missing")?;
                let sort = self
                    .session
                    .declare_sort(self.trace.sorts[id - 1].1.clone())
                    .map_err(|error| format!("declare sort: {error:?}"))?;
                self.sorts[id] = Some(sort);
                self.live_sorts.push(id);
                self.scopes.last_mut().unwrap().sorts.push(id);
            }
            "declare-const" | "declare-fun" => {
                let id = op.source_id.ok_or("declaration ID missing")?;
                let (_, name, args, result) = &self.trace.declarations[id - 1];
                let args = args
                    .iter()
                    .map(|&id| self.sort(id))
                    .collect::<Result<Vec<_>, _>>()?;
                let declaration = self
                    .session
                    .declare(name.clone(), &args, self.sort(*result)?)
                    .map_err(|error| format!("declare: {error:?}"))?;
                self.declarations[id] = Some(declaration);
                self.live_declarations.push(id);
                self.scopes.last_mut().unwrap().declarations.push(id);
            }
            "assert" => {
                let id = op.source_id.ok_or("assertion ID missing")?;
                let fields = op.data.split(',').collect::<Vec<_>>();
                let root = index(fields[0])?;
                let term = self.term(root)?;
                let name = if fields[1] == "-" {
                    None
                } else {
                    Some(
                        String::from_utf8(crate::trace::unhex(fields[1])?)
                            .map_err(|_| "name UTF-8")?,
                    )
                };
                let handle = self
                    .session
                    .assert(term, name.clone())
                    .map_err(|error| format!("assert: {error:?}"))?;
                self.assertions.insert(id, (handle, term, name));
                self.live_assertions.push(id);
                self.scopes.last_mut().unwrap().assertions.push(id);
            }
            "push" => {
                let count = index(&op.data)?;
                self.session
                    .push(count)
                    .map_err(|error| format!("push: {error:?}"))?;
                self.scopes.extend((0..count).map(|_| Scope::default()));
            }
            "pop" => {
                let count = index(&op.data)?;
                self.session
                    .pop(count)
                    .map_err(|error| format!("pop: {error:?}"))?;
                for _ in 0..count {
                    let scope = self.scopes.pop().ok_or("scope underflow")?;
                    self.retire_scope(scope);
                }
            }
            "reset-assertions" => {
                self.session
                    .reset_assertions()
                    .map_err(|error| format!("reset assertions: {error:?}"))?;
                self.reset_tracking(false);
            }
            "reset" => {
                self.session
                    .reset_with_config(self.config)
                    .map_err(|error| format!("reset: {error:?}"))?;
                self.reset_tracking(true);
            }
            "check-sat" | "check-sat-assuming" => {
                let (ordinal, epoch, timeout, data) = check_fields(&op.data)?;
                let mut roots = Vec::new();
                let mut negations = Vec::new();
                if !data.is_empty() {
                    for item in data.split(',') {
                        let parts = item.split(':').collect::<Vec<_>>();
                        if parts.len() != 3 {
                            return Err("assumption fields invalid".into());
                        }
                        roots.push(index(parts[0])?);
                        negations.push(parts[1] == "1");
                    }
                }
                let needs_construction = roots
                    .iter()
                    .any(|&id| self.terms.get(id).copied().flatten().is_none());
                let terms = if needs_construction {
                    let constructing = Instant::now();
                    let terms = roots
                        .iter()
                        .map(|&id| self.term(id))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.costs.construction_ns += constructing.elapsed().as_nanos();
                    terms
                } else {
                    roots
                        .iter()
                        .map(|&id| self.term(id))
                        .collect::<Result<Vec<_>, _>>()?
                };
                let prepared = self
                    .session
                    .prepare_controlled_query(
                        &terms,
                        CheckLimits {
                            timeout,
                            cancellation: None,
                        },
                    )
                    .map_err(|error| format!("prepare: {error:?}"))?;
                let Some(snapshot) = prepared.snapshot() else {
                    let reason = prepared
                        .stop_reason()
                        .ok_or("missing preparation stop reason")?;
                    if mode == Mode::Prepare {
                        return Err(format!("preparation stopped: {reason:?}"));
                    }
                    let mut record = ObservedCheck {
                        ordinal,
                        generation: self.session.query_generation(),
                        mutation_epoch: None,
                        stop_reason: Some(format!("{reason:?}")),
                        live_sorts: Vec::new(),
                        live_declarations: Vec::new(),
                        assertions: Vec::new(),
                        assumptions: Vec::new(),
                        timeout_ms: timeout.map(|value| value.as_millis()),
                        proof_mode: self.config.proof_mode,
                        status: None,
                        error: None,
                        values: Vec::new(),
                    };
                    // The default stop error retains the original replay diagnostic.
                    if self.options == ReplayOptions::default() {
                        record.status = Some(
                            self.session
                                .check_prepared(prepared)
                                .map_err(|error| format!("stopped check: {error:?}"))?,
                        );
                    } else {
                        self.solve_record(prepared, &mut record)?;
                    }
                    if record.status.is_some()
                        && !matches!(record.status, Some(CheckStatus::Unknown(_)))
                    {
                        return Err("pre-capture stop produced definitive status".into());
                    }
                    observed.push(record);
                    if self.session.query_generation() != op.native_after {
                        return Err("stopped check generation differs".into());
                    }
                    self.charge_check(started, construction_before);
                    return Ok(());
                };
                if snapshot.generation() != op.native_after {
                    return Err("prepared generation differs".into());
                }
                let mut record = self.observe(snapshot, ordinal, epoch, timeout, &roots)?;
                if record
                    .assumptions
                    .iter()
                    .map(|row| row.2)
                    .collect::<Vec<_>>()
                    != negations
                {
                    return Err("observed assumption polarity differs".into());
                }
                for (root, atom, negated) in &record.assumptions {
                    let expected_atom = if *negated {
                        *self.trace.terms[*root]
                            .arguments
                            .first()
                            .ok_or("negated assumption lacks atom")?
                    } else {
                        *root
                    };
                    if *atom != expected_atom {
                        return Err("observed assumption atom differs".into());
                    }
                }
                if mode == Mode::Solve {
                    self.solve_record(prepared, &mut record)?;
                    if record.status == Some(CheckStatus::Sat) {
                        let handle = self
                            .session
                            .current_model_handle()
                            .ok_or("SAT model absent")?;
                        for (_, term, _) in self.assertions.values() {
                            if self
                                .session
                                .get_value(handle, *term)
                                .map_err(|error| format!("original assertion value: {error:?}"))?
                                .as_bool()
                                != Some(true)
                            {
                                return Err("original assertion evaluates false".into());
                            }
                        }
                        for &term in &terms {
                            if self
                                .session
                                .get_value(handle, term)
                                .map_err(|error| format!("assumption value: {error:?}"))?
                                .as_bool()
                                != Some(true)
                            {
                                return Err("original assumption evaluates false".into());
                            }
                        }
                        for &id in requested {
                            let term = if self.terms.get(id).copied().flatten().is_none() {
                                let constructing = Instant::now();
                                let term = self.term(id)?;
                                self.costs.construction_ns += constructing.elapsed().as_nanos();
                                term
                            } else {
                                self.term(id)?
                            };
                            let value = self
                                .session
                                .get_value(handle, term)
                                .map_err(|error| format!("requested value: {error:?}"))?;
                            let text = self
                                .session
                                .serialize_value(handle, value)
                                .map_err(|error| format!("serialize value: {error:?}"))?;
                            record.values.push((id, text));
                        }
                    }
                }
                observed.push(record);
            }
            "define-fun" | "set-logic" | "set-option" | "get-option" | "set-info" | "get-info"
            | "exit" => {}
            _ => return Err(format!("unsupported operation: {}", op.kind)),
        }
        if self.session.query_generation() != op.native_after {
            return Err(format!(
                "native generation after operation {} differs",
                op.ordinal
            ));
        }
        match op.kind.as_str() {
            "check-sat" | "check-sat-assuming" => self.charge_check(started, construction_before),
            "define-fun" | "set-logic" | "set-option" | "get-option" | "set-info" | "get-info"
            | "exit" => self.costs.setup_ns += started.elapsed().as_nanos(),
            _ => self.costs.construction_ns += started.elapsed().as_nanos(),
        }
        Ok(())
    }
}

pub fn run(
    trace: &Trace,
    source_len: usize,
    config: SessionConfig,
    mode: Mode,
    requested: &[usize],
) -> Result<(Vec<ObservedCheck>, PhaseCosts), String> {
    run_with_options(
        trace,
        source_len,
        config,
        mode,
        requested,
        ReplayOptions::default(),
    )
}

pub fn run_with_options(
    trace: &Trace,
    source_len: usize,
    config: SessionConfig,
    mode: Mode,
    requested: &[usize],
    options: ReplayOptions,
) -> Result<(Vec<ObservedCheck>, PhaseCosts), String> {
    let setup_started = Instant::now();
    trace.validate(source_len)?;
    if mode == Mode::Prepare && !requested.is_empty() {
        return Err("preparation cannot evaluate values".into());
    }
    if mode == Mode::Prepare && options != ReplayOptions::default() {
        return Err("check recovery options require solve mode".into());
    }
    let mut replay = Replay::new(trace, config)?;
    replay.options = options;
    replay.costs.setup_ns = setup_started.elapsed().as_nanos();
    let mut observed = Vec::new();
    for op in &trace.operations {
        replay.apply(op, mode, requested, &mut observed)?;
    }
    if observed.len() != trace.checks {
        return Err("observed check count differs".into());
    }
    Ok((observed, replay.costs))
}

#[cfg(test)]
mod deep_tests {
    use super::*;
    use crate::trace::TermRow;

    fn assert_recovery_handles(options: ReplayOptions, expected: Option<CheckStatus>) {
        let source = include_bytes!("../tests/fixtures/recovery.smt2");
        let capture = include_str!("../tests/fixtures/recovery.capture.tsv");
        let trace = crate::compiler::compile(source.to_vec(), capture).unwrap();
        let mut replay = Replay::new(&trace, SessionConfig::default()).unwrap();
        replay.options = options;
        let original_sort = replay.session.bool_sort();
        let mut original_term = None;
        let mut observed = Vec::new();
        for op in &trace.operations {
            replay.apply(op, Mode::Solve, &[0], &mut observed).unwrap();
            assert_eq!(replay.session.bool_sort(), original_sort);
            if op.kind == "assert" {
                original_term = Some(replay.terms[0].unwrap());
            }
        }
        assert_eq!(observed[0].status, expected);
        assert_eq!(observed[1].status, Some(CheckStatus::Sat));
        assert_eq!(replay.terms[0], original_term);
        let handle = replay.session.current_model_handle().unwrap();
        assert_eq!(
            replay
                .session
                .get_value(handle, original_term.unwrap())
                .unwrap()
                .as_bool(),
            Some(true)
        );
    }

    #[test]
    #[ignore = "requires certify,axiom-smt/test-panic-injection and sat-model environment"]
    fn internal_recovery_keeps_original_context_handles() {
        assert_recovery_handles(
            ReplayOptions {
                continue_after_error: true,
                competition_checks: false,
            },
            None,
        );
    }

    #[test]
    #[ignore = "requires axiom-smt/test-panic-injection and check panic environment"]
    fn incomplete_recovery_keeps_original_context_handles() {
        assert_recovery_handles(
            ReplayOptions {
                continue_after_error: false,
                competition_checks: true,
            },
            Some(CheckStatus::Unknown(
                axiom_smt::session::UnknownReason::IncompleteReasoning,
            )),
        );
    }

    #[test]
    fn deep_shared_trace_constructs_and_verifies_on_small_stack() {
        let depth = 1_500;
        let mut trace = Trace::default();
        trace.terms.push(TermRow {
            id: 0,
            operator: "bool:1".into(),
            sort: 0,
            arguments: Vec::new(),
        });
        for id in 1..=depth {
            trace.terms.push(TermRow {
                id,
                operator: "not".into(),
                sort: 0,
                arguments: vec![id - 1],
            });
        }
        let root = depth + 1;
        trace.terms.push(TermRow {
            id: root,
            operator: "and".into(),
            sort: 0,
            arguments: vec![depth, depth],
        });
        trace.validate(0).unwrap();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let mut replay = Replay::new(&trace, SessionConfig::default()).unwrap();
                let term = replay.term(root).unwrap();
                assert_eq!(replay.term(root).unwrap(), term);
                assert_eq!(
                    replay.terms.iter().filter(|term| term.is_some()).count(),
                    root + 1
                );
                replay.session.assert(term, None).unwrap();
                let snapshot = replay
                    .session
                    .prepare_query(&[], CheckLimits::default())
                    .unwrap();
                replay.verify_term(&snapshot, root).unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
