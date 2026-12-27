use std::collections::HashMap;

use crate::certify::candidate::{
    CandidateEnvelope, CompletedCandidate, ControlledCandidateBuilder, ExactValue, ValueRef,
};
use crate::certify::qf_uf::{CertifierFailure, Poller};
use crate::certify::quantified_eval::finite::FINITE_MEMORY_BYTES;
use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::engine::encode::EngineStats;
use crate::engine::encode::{self, EngineAnswer};
use crate::query::{QuerySnapshot, SessionConfig};
use crate::session::{Session, SessionError};
use crate::term::quantified::{OriginalFormulaRef, OriginalKind};
use crate::term::{Declaration, Operator, Sort, SortDescriptor, Term};

pub(crate) const WORK_LIMIT: usize = 1 << 22;
const PHASE_WORK_LIMIT: usize = WORK_LIMIT / 2;
const MAX_CARDINALITY: usize = 4;
const MAX_CELLS: usize = 1 << 16;

mod growth;

enum Failure {
    Incomplete,
    Stopped(StopReason),
}
impl From<StopReason> for Failure {
    fn from(reason: StopReason) -> Self {
        Self::Stopped(reason)
    }
}
impl From<SessionError> for Failure {
    fn from(_: SessionError) -> Self {
        Self::Incomplete
    }
}
impl From<CertifierFailure> for Failure {
    fn from(error: CertifierFailure) -> Self {
        match error {
            CertifierFailure::Stopped(reason) => Self::Stopped(reason),
            CertifierFailure::Rejected(_) => Self::Incomplete,
        }
    }
}

struct Cell {
    declaration: Declaration,
    arguments: Vec<usize>,
    term: Term,
}

#[derive(Default)]
struct BinaryTables {
    rows: HashMap<Declaration, std::ops::Range<usize>>,
    choices: Vec<Term>,
}

struct Problem<'a> {
    source: &'a QuerySnapshot,
    control: &'a CheckControl,
    storage: Poller<'a>,
    session: Session,
    sorts: HashMap<Sort, Sort>,
    universes: HashMap<Sort, Vec<Term>>,
    active: HashMap<Sort, Vec<Term>>,
    declarations: HashMap<Declaration, Declaration>,
    cells: Vec<Cell>,
    binary: Option<BinaryTables>,
    ranges: Option<HashMap<Sort, growth::Range>>,
    ground: Vec<Option<Term>>,
    remaining_instances: usize,
}

impl<'a> Problem<'a> {
    fn new(
        source: &'a QuerySnapshot,
        sizes: &[usize],
        control: &'a CheckControl,
    ) -> Result<Self, Failure> {
        Self::build(source, sizes, control, false)
    }

    fn build(
        source: &'a QuerySnapshot,
        sizes: &[usize],
        control: &'a CheckControl,
        probe: bool,
    ) -> Result<Self, Failure> {
        control.poll()?;
        let session = if let Some(runtime) = control.runtime() {
            Session::try_with_runtime(SessionConfig::default(), runtime)?
        } else {
            Session::try_with_config(SessionConfig::default())?
        };
        let mut result = Self {
            source,
            control,
            storage: Poller::bounded(control, FINITE_MEMORY_BYTES),
            session,
            sorts: HashMap::new(),
            universes: HashMap::new(),
            active: HashMap::new(),
            declarations: HashMap::new(),
            cells: Vec::new(),
            binary: (!probe && sizes.iter().all(|&size| size <= 2)).then(BinaryTables::default),
            ranges: probe.then(HashMap::new),
            ground: Vec::new(),
            remaining_instances: MAX_CELLS,
        };
        result
            .storage
            .reserve_map(&mut result.sorts, source.live_sorts().count() + 1)?;
        result
            .storage
            .reserve_map(&mut result.universes, source.live_sorts().count() + 1)?;
        let mut booleans = Vec::new();
        result.storage.reserve(&mut booleans, 2)?;
        booleans.push(result.session.bool_const(false)?);
        booleans.push(result.session.bool_const(true)?);
        result
            .sorts
            .insert(source.bool_sort(), result.session.bool_sort());
        result.universes.insert(source.bool_sort(), booleans);
        let mut ordinal = 0;
        for (sort, _) in source.live_sorts() {
            control.poll()?;
            let mut elements = Vec::new();
            let private = match source.sort_descriptor(sort) {
                Some(SortDescriptor::Boolean) => {
                    result.storage.reserve(&mut elements, 2)?;
                    elements.push(result.session.bool_const(false)?);
                    elements.push(result.session.bool_const(true)?);
                    result.session.bool_sort()
                }
                Some(SortDescriptor::Uninterpreted(_)) => {
                    let size = *sizes.get(ordinal).ok_or(Failure::Incomplete)?;
                    if size == 0 {
                        return Err(Failure::Incomplete);
                    }
                    if result.binary.is_some() {
                        result.storage.reserve(&mut elements, size)?;
                        elements.extend_from_slice(&result.universes[&source.bool_sort()][..size]);
                        result.universes.insert(sort, elements);
                        result.sorts.insert(sort, result.session.bool_sort());
                        ordinal += 1;
                        continue;
                    }
                    let private = result.session.declare_sort(format!("s{ordinal}"))?;
                    result.storage.reserve(&mut elements, size)?;
                    for i in 0..size {
                        control.poll()?;
                        let d = result
                            .session
                            .declare(format!("d{ordinal}_{i}"), &[], private)?;
                        elements.push(result.session.apply(d, &[])?);
                    }
                    // A probe tests an upper bound. Representatives may
                    // coincide until we construct the complete tables.
                    if size > 1 && !probe {
                        let distinct = result.session.construct(Operator::Distinct, &elements)?;
                        result.session.assert(distinct, None)?;
                    }
                    ordinal += 1;
                    private
                }
                _ => return Err(Failure::Incomplete),
            };
            result.sorts.insert(sort, private);
            result.universes.insert(sort, elements);
        }
        result
            .storage
            .reserve_map(&mut result.declarations, source.live_declarations().count())?;
        for (i, (declaration, signature)) in source.live_declarations().enumerate() {
            control.poll()?;
            if result.binary.is_some() {
                continue;
            }
            let mut arguments = Vec::new();
            result
                .storage
                .reserve(&mut arguments, signature.arguments.len())?;
            for sort in &signature.arguments {
                arguments.push(*result.sorts.get(sort).ok_or(Failure::Incomplete)?);
            }
            let output = *result
                .sorts
                .get(&signature.result)
                .ok_or(Failure::Incomplete)?;
            let private = result
                .session
                .declare(format!("f{i}"), &arguments, output)?;
            result.declarations.insert(declaration, private);
        }
        if source.term_table().query_len() > MAX_CELLS {
            return Err(Failure::Incomplete);
        }
        result
            .storage
            .reserve(&mut result.ground, source.term_table().query_len())?;
        result.ground.resize(source.term_table().query_len(), None);
        Ok(result)
    }

    fn allow_smaller_domains(&mut self) -> Result<(), Failure> {
        let source = self.source;
        self.storage
            .reserve_map(&mut self.active, self.universes.len())?;
        for (index, (sort, _)) in source.live_sorts().enumerate() {
            self.control.poll()?;
            if sort == source.bool_sort() {
                continue;
            }
            let mut flags = Vec::new();
            self.storage
                .reserve(&mut flags, self.universes[&sort].len())?;
            flags.push(self.session.bool_const(true)?);
            for ordinal in 1..self.universes[&sort].len() {
                self.control.poll()?;
                let declaration = self.session.declare(
                    format!("p{index}_{ordinal}"),
                    &[],
                    self.session.bool_sort(),
                )?;
                let flag = self.session.apply(declaration, &[])?;
                let prefix = self
                    .session
                    .construct(Operator::Implies, &[flag, flags[ordinal - 1]])?;
                self.session.assert(prefix, None)?;
                flags.push(flag);
            }
            self.active.insert(sort, flags);
        }
        Ok(())
    }

    fn guard(&mut self, sorts: &[Sort], positions: &[usize]) -> Result<Term, Failure> {
        let mut flags = Vec::new();
        self.storage.reserve(&mut flags, sorts.len())?;
        for (&sort, &position) in sorts.iter().zip(positions) {
            self.control.poll()?;
            if let Some(active) = self.active.get(&sort) {
                flags.push(*active.get(position).ok_or(Failure::Incomplete)?);
            }
        }
        self.apply(Operator::And, &flags)
    }

    fn tables(&mut self) -> Result<(), Failure> {
        let source = self.source;
        for (declaration, signature) in source.live_declarations() {
            self.control.poll()?;
            let mut lengths = Vec::new();
            self.storage
                .reserve(&mut lengths, signature.arguments.len())?;
            let mut count = 1usize;
            for sort in &signature.arguments {
                let length = self.universes.get(sort).ok_or(Failure::Incomplete)?.len();
                count = count.checked_mul(length).ok_or(Failure::Incomplete)?;
                lengths.push(length);
            }
            if count > MAX_CELLS.saturating_sub(self.cells.len()) {
                return Err(Failure::Incomplete);
            }
            if let Some(binary) = &mut self.binary {
                self.storage.reserve_map(&mut binary.rows, 1)?;
                binary
                    .rows
                    .insert(declaration, self.cells.len()..self.cells.len() + count);
            }
            let mut positions = Vec::new();
            self.storage.reserve(&mut positions, lengths.len())?;
            positions.resize(lengths.len(), 0);
            for _ in 0..count {
                self.control.poll()?;
                let output_sort = self.sorts[&signature.result];
                let term = if self.binary.is_some() && self.universes[&signature.result].len() == 1
                {
                    self.session.bool_const(false)?
                } else {
                    let cell =
                        self.session
                            .declare(format!("c{}", self.cells.len()), &[], output_sort)?;
                    self.session.apply(cell, &[])?
                };
                if self.binary.is_none() {
                    let mut arguments = Vec::new();
                    self.storage.reserve(&mut arguments, lengths.len())?;
                    for (i, sort) in signature.arguments.iter().enumerate() {
                        arguments.push(self.universes[sort][positions[i]]);
                    }
                    let application = self
                        .session
                        .apply(self.declarations[&declaration], &arguments)?;
                    let equality = self
                        .session
                        .construct(Operator::Equal, &[term, application])?;
                    self.session.assert(equality, None)?;
                }
                if signature.result != source.bool_sort()
                    && (self.binary.is_none() || !self.active.is_empty())
                {
                    let mut alternatives = Vec::new();
                    let universe = self
                        .universes
                        .get(&signature.result)
                        .ok_or(Failure::Incomplete)?;
                    self.storage.reserve(&mut alternatives, universe.len())?;
                    for (ordinal, &value) in universe.iter().enumerate() {
                        self.control.poll()?;
                        let mut equality =
                            self.session.construct(Operator::Equal, &[term, value])?;
                        if let Some(active) = self.active.get(&signature.result) {
                            equality = self
                                .session
                                .construct(Operator::And, &[active[ordinal], equality])?;
                        }
                        alternatives.push(equality);
                    }
                    let mut coverage = self.apply(Operator::Or, &alternatives)?;
                    if !self.active.is_empty() {
                        let guard = self.guard(&signature.arguments, &positions)?;
                        coverage = self
                            .session
                            .construct(Operator::Implies, &[guard, coverage])?;
                    }
                    self.session.assert(coverage, None)?;
                }
                let mut saved = Vec::new();
                self.storage.reserve(&mut saved, positions.len())?;
                saved.extend_from_slice(&positions);
                self.storage.reserve(&mut self.cells, 1)?;
                self.cells.push(Cell {
                    declaration,
                    arguments: saved,
                    term,
                });
                advance(&mut positions, &lengths);
            }
        }
        Ok(())
    }

    fn ground(&mut self, id: usize, depth: usize) -> Result<Term, Failure> {
        self.control.poll()?;
        if depth > super::MAX_DEPTH {
            return Err(Failure::Incomplete);
        }
        if let Some(value) = self.ground.get(id).copied().flatten() {
            return Ok(value);
        }
        let source = self.source;
        let node = source.term_table().node(id as u32);
        let mut arguments = Vec::new();
        self.storage
            .reserve(&mut arguments, source.term_table().args(id as u32).len())?;
        for &child in source.term_table().args(id as u32) {
            arguments.push(self.ground(child as usize, depth + 1)?);
        }
        let term = self.apply(node.operator, &arguments)?;
        self.ground[id] = Some(term);
        Ok(term)
    }

    fn apply(&mut self, operator: Operator, arguments: &[Term]) -> Result<Term, Failure> {
        if matches!(operator, Operator::And | Operator::Or) {
            match arguments {
                [] => return Ok(self.session.bool_const(operator == Operator::And)?),
                [term] => return Ok(*term),
                _ => {}
            }
        }
        let operator = match operator {
            Operator::Apply(d) if self.binary.is_some() => return self.select_row(d, arguments),
            Operator::Apply(d) if self.ranges.is_some() => {
                let private = *self.declarations.get(&d).ok_or(Failure::Incomplete)?;
                let term = self.session.apply(private, arguments)?;
                let sort = self
                    .source
                    .declaration(d)
                    .ok_or(Failure::Incomplete)?
                    .result;
                self.record_range(sort, term, arguments.is_empty())?;
                return Ok(term);
            }
            Operator::Apply(d) => {
                Operator::Apply(*self.declarations.get(&d).ok_or(Failure::Incomplete)?)
            }
            Operator::BitVector(_) => return Err(Failure::Incomplete),
            other => other,
        };
        Ok(self.session.construct(operator, arguments)?)
    }

    fn select_row(&mut self, d: Declaration, arguments: &[Term]) -> Result<Term, Failure> {
        let binary = self.binary.as_mut().ok_or(Failure::Incomplete)?;
        let signature = self.source.declaration(d).ok_or(Failure::Incomplete)?;
        let range = binary.rows.get(&d).ok_or(Failure::Incomplete)?.clone();
        let rows = self.cells.get(range).ok_or(Failure::Incomplete)?;
        let choices = &mut binary.choices;
        choices.clear();
        self.storage.reserve(choices, rows.len())?;
        for cell in rows {
            self.control.poll()?;
            choices.push(cell.term);
        }
        // advance varies the last argument fastest. Each binary coordinate
        // selects one row from every adjacent pair in the remaining product.
        for (sort, &argument) in signature.arguments.iter().zip(arguments).rev() {
            self.control.poll()?;
            if self.universes[sort].len() == 1 {
                continue;
            }
            for i in 0..choices.len() / 2 {
                self.control.poll()?;
                let low = choices[2 * i];
                let high = choices[2 * i + 1];
                choices[i] = if argument == self.universes[sort][0] || low == high {
                    low
                } else if argument == self.universes[sort][1] {
                    high
                } else {
                    self.session
                        .construct(Operator::Ite, &[argument, high, low])?
                };
            }
            choices.truncate(choices.len() / 2);
        }
        choices.first().copied().ok_or(Failure::Incomplete)
    }

    fn node(
        &mut self,
        root: OriginalFormulaRef,
        environment: &mut Vec<Term>,
        depth: usize,
    ) -> Result<Term, Failure> {
        self.control.poll()?;
        if depth > super::MAX_DEPTH {
            return Err(Failure::Incomplete);
        }
        let source = self.source;
        let OriginalFormulaRef::Syntax(id) = root else {
            let OriginalFormulaRef::Ground(term) = root else {
                unreachable!()
            };
            let id = source.term_table().find(term).ok_or(Failure::Incomplete)?;
            return self.ground(id as usize, depth);
        };
        let originals = source.original_view().map_err(|_| Failure::Incomplete)?;
        let node = originals.node(id).map_err(|_| Failure::Incomplete)?;
        match node.kind {
            OriginalKind::Bound(index) => {
                let at = environment
                    .len()
                    .checked_sub(index as usize + 1)
                    .ok_or(Failure::Incomplete)?;
                environment.get(at).copied().ok_or(Failure::Incomplete)
            }
            OriginalKind::Ground(operator) => {
                let mut arguments = Vec::new();
                self.storage.reserve(&mut arguments, node.arguments.len())?;
                for &child in node.arguments {
                    arguments.push(self.node(
                        OriginalFormulaRef::Syntax(child),
                        environment,
                        depth + 1,
                    )?);
                }
                self.apply(operator, &arguments)
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                if node.binders.is_empty() || node.arguments.len() != 1 {
                    return Err(Failure::Incomplete);
                }
                let mut lengths = Vec::new();
                self.storage.reserve(&mut lengths, node.binders.len())?;
                let mut count = 1usize;
                for sort in node.binders {
                    if self.ranges.is_some() && *sort != source.bool_sort() {
                        let (range, _) = self.range(*sort)?;
                        range.quantified = true;
                    }
                    let length = self.universes.get(sort).ok_or(Failure::Incomplete)?.len();
                    count = count.checked_mul(length).ok_or(Failure::Incomplete)?;
                    lengths.push(length);
                }
                self.remaining_instances = self
                    .remaining_instances
                    .checked_sub(count)
                    .ok_or(Failure::Incomplete)?;
                let mut positions = Vec::new();
                self.storage.reserve(&mut positions, lengths.len())?;
                positions.resize(lengths.len(), 0);
                let mut instances = Vec::new();
                self.storage.reserve(&mut instances, count)?;
                let start = environment.len();
                self.storage.reserve(environment, node.binders.len())?;
                for _ in 0..count {
                    self.control.poll()?;
                    for (i, sort) in node.binders.iter().enumerate() {
                        environment.push(self.universes[sort][positions[i]]);
                    }
                    let term = self.node(
                        OriginalFormulaRef::Syntax(node.arguments[0]),
                        environment,
                        depth + 1,
                    );
                    environment.truncate(start);
                    let mut term = term?;
                    if !self.active.is_empty() {
                        let guard = self.guard(node.binders, &positions)?;
                        term = self.apply(
                            if node.kind == OriginalKind::Forall {
                                Operator::Implies
                            } else {
                                Operator::And
                            },
                            &[guard, term],
                        )?;
                    }
                    instances.push(term);
                    advance(&mut positions, &lengths);
                }
                self.apply(
                    if node.kind == OriginalKind::Forall {
                        Operator::And
                    } else {
                        Operator::Or
                    },
                    &instances,
                )
            }
        }
    }

    fn instantiate(&mut self) -> Result<(), Failure> {
        let source = self.source;
        let originals = source.original_view().map_err(|_| Failure::Incomplete)?;
        let mut environment = Vec::new();
        for assertion in originals.assertions() {
            let term = self.node(assertion.root, &mut environment, 0)?;
            self.session.assert(term, None)?;
        }
        for assumption in originals.assumptions() {
            let term = self.node(assumption.root, &mut environment, 0)?;
            self.session.assert(term, None)?;
        }
        Ok(())
    }

    fn solve(mut self) -> Result<Option<CandidateEnvelope>, Failure> {
        self.tables()?;
        self.instantiate()?;
        let source = self.source;
        let (limits, capture) = self.control.capture_control();
        let prepared =
            self.session
                .prepare_controlled_query_inputs_with_control(&[], limits, capture)?;
        if let Some(reason) = prepared.stop_reason() {
            return Err(reason.into());
        }
        let Some(snapshot) = prepared.snapshot() else {
            return Ok(None);
        };
        let mut answer = encode::solve_for_quantified_ground(
            snapshot,
            self.control,
            &mut EngineStats::default(),
        );
        let EngineAnswer::Sat(candidate) = &mut answer else {
            return Ok(None);
        };
        let export = candidate.ground_export.take().ok_or(Failure::Incomplete)?;
        candidate
            .reconstruct(snapshot)
            .map_err(|_| Failure::Incomplete)?;
        self.control.poll()?;
        let [export] = *export;
        let raw = candidate.values_for_conflict();
        let class = |term: Term| -> Option<u32> {
            let id = snapshot.term_table().find(term)?;
            if export.undefined.binary_search(&id).is_ok() {
                return None;
            }
            export.roots.get(*raw.get(id as usize)? as usize).copied()
        };
        let boolean = |term: Term| -> bool {
            snapshot
                .term_table()
                .find(term)
                .and_then(|id| raw.get(id as usize))
                .is_some_and(|&value| value != 0)
        };
        let mut builder =
            ControlledCandidateBuilder::new(source, self.control, FINITE_MEMORY_BYTES)?;
        let bool_values = [
            builder.value(ExactValue::Bool(false))?,
            builder.value(ExactValue::Bool(true))?,
        ];
        let mut universes = HashMap::new();
        self.storage
            .reserve_map(&mut universes, self.universes.len())?;
        let mut bools = Vec::new();
        self.storage.reserve(&mut bools, 2)?;
        bools.extend_from_slice(&bool_values);
        universes.insert(source.bool_sort(), bools);
        let mut classes = HashMap::new();
        self.storage
            .reserve_map(&mut classes, self.universes.len())?;
        for (sort, _) in source.live_sorts() {
            self.control.poll()?;
            if sort == source.bool_sort() {
                continue;
            }
            let private = &self.universes[&sort];
            let mut members = Vec::new();
            let mut ids = Vec::new();
            self.storage.reserve(&mut members, private.len())?;
            self.storage.reserve(&mut ids, private.len())?;
            let mut absent = false;
            for (ordinal, &term) in private.iter().enumerate() {
                self.control.poll()?;
                if ordinal > 0
                    && self
                        .active
                        .get(&sort)
                        .is_some_and(|flags| !boolean(flags[ordinal]))
                {
                    absent = true;
                    continue;
                }
                if absent {
                    return Err(Failure::Incomplete);
                }
                members.push(builder.value(ExactValue::Uninterpreted {
                    sort,
                    ordinal: ordinal as u32,
                })?);
                ids.push(class(term));
            }
            builder.domain(sort, &members)?;
            universes.insert(sort, members);
            classes.insert(sort, ids);
        }
        for (declaration, signature) in source.live_declarations() {
            let mut rows = Vec::new();
            for cell in self
                .cells
                .iter()
                .filter(|cell| cell.declaration == declaration)
            {
                self.control.poll()?;
                if cell
                    .arguments
                    .iter()
                    .enumerate()
                    .any(|(i, &ordinal)| ordinal >= universes[&signature.arguments[i]].len())
                {
                    continue;
                }
                let mut arguments = Vec::new();
                self.storage.reserve(&mut arguments, cell.arguments.len())?;
                for (i, &ordinal) in cell.arguments.iter().enumerate() {
                    arguments.push(universes[&signature.arguments[i]][ordinal]);
                }
                let result = if signature.result == source.bool_sort() {
                    bool_values[usize::from(boolean(cell.term))]
                } else {
                    let domain = &universes[&signature.result];
                    let ordinal = if domain.len() == 1 {
                        0
                    } else if self.binary.is_some() {
                        usize::from(boolean(cell.term))
                    } else {
                        let value = class(cell.term).ok_or(Failure::Incomplete)?;
                        classes[&signature.result]
                            .iter()
                            .position(|&known| known == Some(value))
                            .ok_or(Failure::Incomplete)?
                    };
                    domain[ordinal]
                };
                builder.row(&mut rows, &arguments, result)?;
            }
            let default = universes[&signature.result][0];
            builder.interpretation(declaration, default, rows)?;
        }
        let mut candidate = builder.finish();
        reconstruct(
            source,
            &mut candidate,
            bool_values,
            self.control,
            &mut self.storage,
        )?;
        Ok(Some(CandidateEnvelope::finite(candidate)))
    }
}

fn advance(positions: &mut [usize], lengths: &[usize]) -> bool {
    for (position, &length) in positions.iter_mut().zip(lengths).rev() {
        *position += 1;
        if *position < length {
            return true;
        }
        *position = 0;
    }
    false
}

fn reconstruct(
    source: &QuerySnapshot,
    candidate: &mut CompletedCandidate,
    booleans: [ValueRef; 2],
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<(), Failure> {
    let mut computed = Vec::new();
    let mut terms = Vec::new();
    storage.reserve(&mut computed, source.term_table().query_len())?;
    storage.reserve(&mut terms, source.term_table().query_len())?;
    let mut arguments = Vec::new();
    for id in 0..source.term_table().query_len() as u32 {
        control.poll()?;
        arguments.clear();
        storage.reserve(&mut arguments, source.term_table().args(id).len())?;
        for &child in source.term_table().args(id) {
            arguments.push(*computed.get(child as usize).ok_or(Failure::Incomplete)?);
        }
        let truth = |i: usize| -> Result<bool, Failure> {
            let value = *arguments.get(i).ok_or(Failure::Incomplete)?;
            if value == booleans[0] {
                Ok(false)
            } else if value == booleans[1] {
                Ok(true)
            } else {
                Err(Failure::Incomplete)
            }
        };
        let argument = |i: usize| arguments.get(i).copied().ok_or(Failure::Incomplete);
        let value = match source.term_table().node(id).operator {
            Operator::BoolConst(value) => booleans[usize::from(value)],
            Operator::Apply(declaration) => {
                let table = candidate
                    .interpretations()
                    .iter()
                    .find(|table| table.declaration == declaration)
                    .ok_or(Failure::Incomplete)?;
                table
                    .rows
                    .iter()
                    .find(|row| row.arguments.as_ref() == arguments.as_slice())
                    .map(|row| row.result)
                    .or(table.default)
                    .ok_or(Failure::Incomplete)?
            }
            Operator::Equal => booleans[usize::from(argument(0)? == argument(1)?)],
            Operator::Distinct => {
                let mut different = true;
                for (i, value) in arguments.iter().enumerate() {
                    control.poll()?;
                    different &= !arguments[..i].contains(value);
                }
                booleans[usize::from(different)]
            }
            Operator::Not => booleans[usize::from(!truth(0)?)],
            Operator::And | Operator::Or => {
                let conjunction = source.term_table().node(id).operator == Operator::And;
                let mut value = conjunction;
                for i in 0..arguments.len() {
                    control.poll()?;
                    if conjunction {
                        value &= truth(i)?;
                    } else {
                        value |= truth(i)?;
                    }
                }
                booleans[usize::from(value)]
            }
            Operator::Implies => booleans[usize::from(!truth(0)? || truth(1)?)],
            Operator::Xor => booleans[usize::from(truth(0)? ^ truth(1)?)],
            Operator::Ite => argument(if truth(0)? { 1 } else { 2 })?,
            Operator::BitVector(_) => return Err(Failure::Incomplete),
        };
        computed.push(value);
        terms.push((id, value));
    }
    candidate.set_reconstructed_terms(terms);
    Ok(())
}

fn seed_parts(
    source: &QuerySnapshot,
    root: OriginalFormulaRef,
    arguments: &mut Vec<OriginalFormulaRef>,
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<(Option<Operator>, Sort), Failure> {
    control.poll()?;
    arguments.clear();
    match root {
        OriginalFormulaRef::Ground(term) => {
            let table = source.term_table();
            let id = table.find(term).ok_or(Failure::Incomplete)?;
            let node = table.node(id);
            storage.reserve(arguments, table.args(id).len())?;
            for &child in table.args(id) {
                control.poll()?;
                arguments.push(OriginalFormulaRef::Ground(table.node(child).term));
            }
            Ok((Some(node.operator), node.sort))
        }
        OriginalFormulaRef::Syntax(id) => {
            let originals = source.original_view().map_err(|_| Failure::Incomplete)?;
            let node = originals.node(id).map_err(|_| Failure::Incomplete)?;
            let OriginalKind::Ground(operator) = node.kind else {
                return Ok((None, node.sort));
            };
            storage.reserve(arguments, node.arguments.len())?;
            for &child in node.arguments {
                control.poll()?;
                arguments.push(OriginalFormulaRef::Syntax(child));
            }
            Ok((Some(operator), node.sort))
        }
    }
}

fn sort_indices(
    source: &QuerySnapshot,
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<HashMap<Sort, usize>, Failure> {
    let mut indices = HashMap::new();
    for (sort, _) in source.live_sorts() {
        control.poll()?;
        if sort == source.bool_sort() {
            continue;
        }
        if !matches!(
            source.sort_descriptor(sort),
            Some(SortDescriptor::Uninterpreted(_))
        ) {
            return Err(Failure::Incomplete);
        }
        storage.reserve_map(&mut indices, 1)?;
        indices.insert(sort, indices.len());
    }
    Ok(indices)
}

fn cardinality_seed(
    source: &QuerySnapshot,
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<Option<Vec<usize>>, Failure> {
    seed_sizes(source, control, storage, false)
}

fn seed_sizes(
    source: &QuerySnapshot,
    control: &CheckControl,
    storage: &mut Poller<'_>,
    include_operands: bool,
) -> Result<Option<Vec<usize>>, Failure> {
    let indices = sort_indices(source, control, storage)?;
    let mut sizes = Vec::new();
    storage.reserve(&mut sizes, indices.len())?;
    sizes.resize(indices.len(), 1);
    let originals = source.original_view().map_err(|_| Failure::Incomplete)?;
    let mut pending = Vec::new();
    for root in originals
        .assertions()
        .map(|assertion| assertion.root)
        .chain(originals.assumptions().map(|assumption| assumption.root))
    {
        storage.reserve(&mut pending, 1)?;
        pending.push(root);
    }
    let mut seen = HashMap::new();
    let mut arguments = Vec::new();
    let mut operands = Vec::new();
    while let Some(root) = pending.pop() {
        control.poll()?;
        if seen.contains_key(&root) {
            continue;
        }
        storage.reserve_map(&mut seen, 1)?;
        seen.insert(root, ());
        let (operator, _) = seed_parts(source, root, &mut arguments, control, storage)?;
        let bound = match operator {
            Some(Operator::And) => {
                storage.reserve(&mut pending, arguments.len())?;
                pending.extend(arguments.iter().rev().copied());
                continue;
            }
            Some(Operator::Distinct) if arguments.len() >= 2 => arguments.len(),
            Some(Operator::Not) if arguments.len() == 1 => {
                let child = arguments[0];
                let (operator, _) = seed_parts(source, child, &mut arguments, control, storage)?;
                if operator != Some(Operator::Equal) || arguments.len() != 2 {
                    continue;
                }
                2
            }
            _ => continue,
        };
        if include_operands {
            storage.reserve(&mut operands, arguments.len())?;
            operands.extend_from_slice(&arguments);
        }
        let first = arguments[0];
        let (_, sort) = seed_parts(source, first, &mut arguments, control, storage)?;
        if let Some(&index) = indices.get(&sort) {
            sizes[index] = sizes[index].max(bound);
        }
    }
    // Intermediates feeding a disequality may themselves need more than
    // one value. This is a search hint only for the coupled trial.
    seen.clear();
    while let Some(term) = operands.pop() {
        control.poll()?;
        if seen.contains_key(&term) {
            continue;
        }
        storage.reserve_map(&mut seen, 1)?;
        seen.insert(term, ());
        let (_, sort) = seed_parts(source, term, &mut arguments, control, storage)?;
        if let Some(&i) = indices.get(&sort) {
            sizes[i] = sizes[i].max(2);
        }
        storage.reserve(&mut operands, arguments.len())?;
        operands.extend_from_slice(&arguments);
    }
    Ok(
        (sizes.iter().any(|&size| size > 1) && sizes.iter().all(|&size| size <= MAX_CARDINALITY))
            .then_some(sizes),
    )
}

fn observed_seed(
    source: &QuerySnapshot,
    minimum: &[usize],
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<Option<Vec<usize>>, Failure> {
    let indices = sort_indices(source, control, storage)?;
    let mut counts = Vec::new();
    let mut compounds = Vec::new();
    let mut sizes = Vec::new();
    storage.reserve(&mut counts, indices.len())?;
    storage.reserve(&mut compounds, indices.len())?;
    storage.reserve(&mut sizes, minimum.len())?;
    counts.resize(indices.len(), 0usize);
    compounds.resize(indices.len(), false);
    sizes.extend_from_slice(minimum);
    let table = source.term_table();
    for id in 0..table.query_len() as u32 {
        control.poll()?;
        let node = table.node(id);
        if !matches!(node.operator, Operator::Apply(_)) {
            continue;
        }
        if let Some(&index) = indices.get(&node.sort) {
            counts[index] = counts[index].saturating_add(1).min(MAX_CARDINALITY);
            compounds[index] |= !table.args(id).is_empty();
        }
    }
    for ((size, count), compound) in sizes.iter_mut().zip(counts).zip(compounds) {
        if *size == 1 && compound {
            *size = (*size).max(count);
        }
    }
    Ok((sizes != minimum).then_some(sizes))
}

pub(crate) fn find_model<T>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    mut certify: impl FnMut(CandidateEnvelope) -> Result<Option<T>, StopReason>,
) -> Result<Option<T>, StopReason> {
    control.poll()?;
    let fixed = control.within_work(PHASE_WORK_LIMIT);
    if let Some(receipt) =
        phase_result(fixed_model(snapshot, &fixed, &mut certify), &fixed, control)?
    {
        return Ok(Some(receipt));
    }
    let coupled = control.within_work(PHASE_WORK_LIMIT);
    phase_result(
        coupled_models(snapshot, &coupled, &mut certify),
        &coupled,
        control,
    )
}

fn phase_result<T>(
    result: Result<Option<T>, StopReason>,
    phase: &CheckControl,
    control: &CheckControl,
) -> Result<Option<T>, StopReason> {
    match result {
        Err(StopReason::ResourceExhausted(ResourceKind::Steps)) if phase.work_exhausted() => {
            control.propagate_stop(phase)?;
            control.poll()?;
            Ok(None)
        }
        result => result,
    }
}

// An application F x D -> D can distinguish several operations even
// on a two-element D. Try a mixed box before growing unrelated sorts.
// These sizes guide search only. Failure establishes no bound on a source model.
fn operation_sizes(
    source: &QuerySnapshot,
    sizes: &mut [usize],
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<bool, Failure> {
    let indices = sort_indices(source, control, storage)?;
    let mut producers = Vec::new();
    storage.reserve(&mut producers, sizes.len())?;
    producers.resize(sizes.len(), 0usize);
    sizes.fill(0);
    for (_, signature) in source.live_declarations() {
        control.poll()?;
        if let Some(&i) = indices.get(&signature.result) {
            if signature.arguments.is_empty() {
                sizes[i] = (sizes[i] + 1).min(MAX_CARDINALITY);
            } else {
                producers[i] = (producers[i] + 1).min(MAX_CARDINALITY);
            }
        }
    }
    let mut eligible = false;
    for (_, signature) in source.live_declarations() {
        control.poll()?;
        let [op, argument] = signature.arguments.as_slice() else {
            continue;
        };
        if *argument != signature.result || op == argument {
            continue;
        }
        let Some(&i) = indices.get(op) else { continue };
        sizes[i] = sizes[i].max(producers[i]).max(2);
        if let Some(&j) = indices.get(argument) {
            sizes[j] = sizes[j].max(2);
            eligible |= sizes[j] > 2;
        }
        eligible |= sizes[i] > 2;
    }
    if !eligible {
        return Ok(false);
    }
    for size in sizes.iter_mut() {
        *size = (*size).max(1);
    }
    if let Some(seed) = seed_sizes(source, control, storage, true)? {
        for (size, bound) in sizes.iter_mut().zip(seed) {
            *size = (*size).max(bound);
        }
    }
    // Estimate the cost of relations over same-sort pairs. Only insert
    // a mixed trial if it is sparser than the uniform binary box.
    Ok(sizes.iter().map(|n| n * n).sum::<usize>() < 4 * sizes.len())
}

fn coupled_models<T>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    certify: &mut impl FnMut(CandidateEnvelope) -> Result<Option<T>, StopReason>,
) -> Result<Option<T>, StopReason> {
    let count = snapshot
        .live_sorts()
        .filter(|(sort, _)| *sort != snapshot.bool_sort())
        .count();
    if count == 0 || count > MAX_CELLS {
        return Ok(None);
    }
    let mut storage = Poller::bounded(control, FINITE_MEMORY_BYTES);
    let mut sizes = Vec::new();
    storage
        .reserve(&mut sizes, count)
        .map_err(|error| match error {
            CertifierFailure::Stopped(reason) => reason,
            _ => unreachable!(),
        })?;
    sizes.resize(count, 1);
    enum Trial {
        Uniform(usize),
        Operations,
        Images,
    }
    let bounds = [Trial::Uniform(2), Trial::Operations, Trial::Images]
        .into_iter()
        .chain((3..=MAX_CARDINALITY).map(Trial::Uniform));
    for trial in bounds {
        control.poll()?;
        let mut attempt = || {
            match trial {
                Trial::Uniform(maximum) => sizes.fill(maximum),
                Trial::Operations => {
                    if !operation_sizes(snapshot, &mut sizes, control, &mut storage)? {
                        return Ok(None);
                    }
                }
                Trial::Images => {
                    if count < 3 || !image_sizes(snapshot, &mut sizes, control, &mut storage)? {
                        return Ok(None);
                    }
                    return Problem::new(snapshot, &sizes, control)?.solve();
                }
            }
            let mut problem = Problem::new(snapshot, &sizes, control)?;
            problem.allow_smaller_domains()?;
            problem.solve()
        };
        match attempt() {
            Ok(Some(candidate)) => {
                if let Some(receipt) = certify(candidate)? {
                    return Ok(Some(receipt));
                }
            }
            Ok(None) | Err(Failure::Incomplete) => {}
            Err(Failure::Stopped(reason)) => return Err(reason),
        }
    }
    Ok(None)
}

// A function may need to distinguish several named inputs even if most
// other sorts are binary. Raise just one input and its direct image
// above two. Skip ambiguous cases: growing several unrelated pairs
// can exhaust the budget for the following flexible-domain search.
fn image_sizes(
    source: &QuerySnapshot,
    sizes: &mut [usize],
    control: &CheckControl,
    storage: &mut Poller<'_>,
) -> Result<bool, Failure> {
    let indices = sort_indices(source, control, storage)?;
    let mut constants = Vec::new();
    storage.reserve(&mut constants, sizes.len())?;
    constants.resize(sizes.len(), 0usize);
    for (_, signature) in source.live_declarations() {
        control.poll()?;
        if signature.arguments.is_empty() {
            if let Some(&i) = indices.get(&signature.result) {
                constants[i] += 1;
            }
        }
    }
    if !constants.iter().any(|&n| n >= 3) {
        return Ok(false);
    }
    sizes.fill(2);
    for (_, signature) in source.live_declarations() {
        control.poll()?;
        let Some(&output) = indices.get(&signature.result) else {
            continue;
        };
        if !(1..=2).contains(&signature.arguments.len()) {
            continue;
        }
        for arg in &signature.arguments {
            if let Some(&input) = indices.get(arg) {
                if constants[input] >= 3 && input != output {
                    sizes[input] = 3;
                    sizes[output] = 3;
                }
            }
        }
    }
    Ok(sizes.iter().filter(|&&size| size == 3).count() == 2)
}

fn fixed_model<T>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    mut certify: impl FnMut(CandidateEnvelope) -> Result<Option<T>, StopReason>,
) -> Result<Option<T>, StopReason> {
    control.poll()?;
    let count = snapshot
        .live_sorts()
        .filter(|(sort, _)| *sort != snapshot.bool_sort())
        .count();
    if count > MAX_CELLS {
        return Ok(None);
    }
    let mut storage = Poller::bounded(control, FINITE_MEMORY_BYTES);
    let mut sizes = Vec::new();
    storage
        .reserve(&mut sizes, count)
        .map_err(|error| match error {
            CertifierFailure::Stopped(reason) => reason,
            _ => unreachable!(),
        })?;
    sizes.resize(count, 1);
    let attempt = |sizes: &[usize]| -> Result<Option<CandidateEnvelope>, Failure> {
        Problem::new(snapshot, sizes, control)?.solve()
    };
    let seed = match cardinality_seed(snapshot, control, &mut storage) {
        Ok(seed) => seed,
        Err(Failure::Incomplete) => None,
        Err(Failure::Stopped(reason)) => return Err(reason),
    };
    if let Some(seed) = &seed {
        match attempt(seed) {
            Ok(Some(candidate)) => {
                if let Some(receipt) = certify(candidate)? {
                    return Ok(Some(receipt));
                }
            }
            Ok(None) | Err(Failure::Incomplete) => {}
            Err(Failure::Stopped(reason)) => return Err(reason),
        }
    }
    let mut observed: Option<Vec<usize>> = None;
    for maximum in 1..=MAX_CARDINALITY {
        sizes.fill(maximum);
        if seed.as_deref() != Some(sizes.as_slice())
            && observed.as_deref() != Some(sizes.as_slice())
        {
            control.poll()?;
            match attempt(&sizes) {
                Ok(Some(candidate)) => {
                    if let Some(receipt) = certify(candidate)? {
                        return Ok(Some(receipt));
                    }
                }
                Ok(None) => {}
                Err(Failure::Stopped(reason)) => return Err(reason),
                Err(Failure::Incomplete) => return Ok(None),
            }
        }
        if maximum == 1 && count > 0 {
            observed = match observed_seed(
                snapshot,
                seed.as_deref().unwrap_or(&sizes),
                control,
                &mut storage,
            ) {
                Ok(observed) => observed,
                Err(Failure::Incomplete) => None,
                Err(Failure::Stopped(reason)) => return Err(reason),
            };
            if let Some(observed) = &observed {
                match attempt(observed) {
                    Ok(Some(candidate)) => {
                        if let Some(receipt) = certify(candidate)? {
                            return Ok(Some(receipt));
                        }
                    }
                    Ok(None) | Err(Failure::Incomplete) => {}
                    Err(Failure::Stopped(reason)) => return Err(reason),
                }
            }
        }
        // Even binary sizes give 65,536 combinations at sixteen sorts.
        // Use the fixed phase here so the coupled table search retains
        // its separate budget even if the range probes exhaust theirs.
        if maximum == 1 && count >= 16 {
            if let Some(seed) = &seed {
                sizes.copy_from_slice(seed);
            }
            match growth::propose(snapshot, &mut sizes, control) {
                Ok(Some(candidate)) => {
                    if let Some(receipt) = certify(candidate)? {
                        return Ok(Some(receipt));
                    }
                }
                Ok(None) | Err(Failure::Incomplete) => {}
                Err(Failure::Stopped(reason)) => return Err(reason),
            }
        }
        if count == 0 {
            break;
        }
        sizes.fill(1);
        while advance_cardinalities(&mut sizes, maximum) {
            control.poll()?;
            if !sizes.contains(&maximum)
                || sizes.iter().all(|&size| size == maximum)
                || seed.as_deref() == Some(sizes.as_slice())
                || observed.as_deref() == Some(sizes.as_slice())
            {
                continue;
            }
            match attempt(&sizes) {
                Ok(Some(candidate)) => {
                    if let Some(receipt) = certify(candidate)? {
                        return Ok(Some(receipt));
                    }
                }
                Ok(None) => {}
                Err(Failure::Stopped(reason)) => return Err(reason),
                Err(Failure::Incomplete) => return Ok(None),
            }
        }
    }
    Ok(None)
}

fn advance_cardinalities(sizes: &mut [usize], maximum: usize) -> bool {
    for size in sizes.iter_mut().rev() {
        if *size < maximum {
            *size += 1;
            return true;
        }
        *size = 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn captured_phase_work_exhaustion_preserves_later_work_and_global_stops() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let phase = control.within_work(0);
        let (_, captured) = phase.capture_control();
        let reason = captured.poll().unwrap_err();
        assert!(!phase.work_stopped());
        assert_eq!(phase_result::<()>(Err(reason), &phase, &control), Ok(None));
        assert!(control.poll().is_ok());
        for reason in [
            StopReason::Cancelled,
            StopReason::TimedOut,
            StopReason::ResourceExhausted(ResourceKind::Memory),
        ] {
            assert_eq!(
                phase_result::<()>(Err(reason), &phase, &control),
                Err(reason)
            );
        }
        let parent = control.within_work(0);
        let child = parent.within_work(0);
        let stopped = StopReason::ResourceExhausted(ResourceKind::Steps);
        assert_eq!(
            phase_result::<()>(Err(stopped), &child, &parent),
            Err(stopped)
        );
        let fresh = control.within_work(1);
        assert_eq!(
            phase_result::<()>(Err(stopped), &fresh, &control),
            Err(stopped)
        );
    }

    fn coupled_sizes(text: &str, sizes: &[usize]) -> Option<Vec<usize>> {
        use crate::certify::quantified_eval::finite::{
            evaluate_finite, EvaluationBudget, EvaluationOutcome,
        };
        let source = crate::query::quantified::smtlib_reader::read(text, false).unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut problem = Problem::new(&source.snapshot, sizes, &control)
            .ok()
            .unwrap();
        problem.allow_smaller_domains().ok().unwrap();
        let candidate = problem.solve().ok().unwrap()?;
        assert!(matches!(
            evaluate_finite(
                &source.snapshot,
                &candidate,
                &control,
                EvaluationBudget::default()
            ),
            Ok(EvaluationOutcome::Satisfied(_))
        ));
        Some(
            source
                .snapshot
                .live_sorts()
                .filter(|(sort, _)| *sort != source.snapshot.bool_sort())
                .map(|(sort, _)| {
                    candidate
                        .candidate()
                        .domains()
                        .iter()
                        .find(|domain| domain.sort == sort)
                        .unwrap()
                        .members
                        .len()
                })
                .collect(),
        )
    }

    #[test]
    fn named_arguments_and_their_images_can_both_need_three_points() {
        use crate::certify::quantified_eval::finite::{
            evaluate_finite, EvaluationBudget, EvaluationOutcome,
        };
        let mut script = String::from(
            "(declare-sort X 0)(declare-sort Y 0)(declare-sort Z 0)
             (declare-const a X)(declare-const b X)(declare-const c X)
             (declare-fun map (X Z) Y)
             (assert (forall ((z Z)) (distinct (map a z) (map b z) (map c z))))",
        );
        // Extra sorts make enumerating all binary choices too expensive.
        for i in 0..10 {
            script.push_str(&format!(
                "(declare-sort S{i} 0)
                (assert (forall ((x S{i})) (= x x)))"
            ));
        }
        let source = crate::query::quantified::smtlib_reader::read(&script, false).unwrap();
        let control =
            CheckControl::new(&crate::query::CheckLimits::default()).within_work(WORK_LIMIT);
        let found = find_model(&source.snapshot, &control, |model| {
            assert!(matches!(
                evaluate_finite(
                    &source.snapshot,
                    &model,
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
    fn four_operations_on_two_points_leave_unrelated_sorts_small() {
        use crate::certify::quantified_eval::finite::{
            evaluate_finite, EvaluationBudget, EvaluationOutcome,
        };
        let mut text = String::from(
            "(declare-sort F 0)(declare-sort D 0)
            (declare-fun a () D)(declare-fun b () D)
            (declare-fun app (F D) D)
            (assert (distinct a b))
            (assert (forall ((x D)) (or (= x a) (= x b))))",
        );
        for i in 0..12 {
            text.push_str(&format!(
                "(declare-sort B{i} 0)(declare-fun s{i} () B{i})
                (assert (forall ((v B{i})) (= s{i} v)))"
            ));
        }
        for (i, (left, right)) in [("a", "a"), ("a", "b"), ("b", "a"), ("b", "b")]
            .into_iter()
            .enumerate()
        {
            text.push_str(&format!(
                "(declare-fun op{i} (B{i}) F)
                (assert (forall ((v B{i})) (and (= (app (op{i} v) a) {left})
                                                (= (app (op{i} v) b) {right}))))"
            ));
        }
        let check = |text: &str| {
            let source = crate::query::quantified::smtlib_reader::read(text, false).unwrap();
            let control = CheckControl::new(&crate::query::CheckLimits::default());
            find_model(&source.snapshot, &control, |candidate| {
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
            .unwrap()
        };
        assert_eq!(check(&text), Some(()));
        text.push_str(
            "(assert (forall ((f F))
            (or (= f (op0 s0)) (= f (op1 s1)) (= f (op2 s2)))))",
        );
        assert_eq!(check(&text), None);
    }

    #[test]
    fn binary_tables_select_nested_rows_across_singleton_coordinates() {
        let text = "(declare-sort A 0)(declare-sort B 0)
            (declare-fun a () A)(declare-fun b () A)(declare-fun s () B)
            (declare-fun f (A B Bool) A)(declare-fun g (A) Bool)
            (assert (distinct a b))(assert (forall ((y B)) (= y s)))
            (assert (forall ((x A)) (= (g x) (= x b))))
            (assert (forall ((x A) (y B) (p Bool))
              (= (f x y p) (ite p x a))))
            (assert (forall ((x A)) (= (f x s (g x)) x)))";
        assert_eq!(coupled_sizes(text, &[2, 1]), Some(vec![2, 1]));
        assert_eq!(coupled_sizes(text, &[2, 2]), Some(vec![2, 1]));
        let impossible = format!("{text}(assert (= (f b s false) b))");
        assert_eq!(coupled_sizes(&impossible, &[2, 1]), None);
    }

    #[test]
    fn coupled_domains_close_active_function_rows_and_trim_inactive_arguments() {
        assert_eq!(
            coupled_sizes(
                "(declare-sort A 0)(declare-sort B 0)
                 (declare-fun a () A)(declare-fun b () B)
                 (declare-fun c () B)(declare-fun d () B)
                 (declare-fun f (A) B)(declare-fun g (B) A)
                 (assert (forall ((x A)) (= x a)))
                 (assert (distinct b c d))(assert (= (f a) d))
                 (assert (forall ((x B)) (= (g x) a)))",
                &[3, 3],
            ),
            Some(vec![1, 3])
        );
    }

    #[test]
    fn coupled_quantifiers_guard_universal_and_existential_instances_differently() {
        for (formula, size) in [
            ("(forall ((x A)) (= x a))", 1),
            ("(exists ((x A)) (not (= x a)))", 2),
            ("(not (forall ((x A)) (= x a)))", 2),
            ("(not (exists ((x A)) (not (= x a))))", 1),
        ] {
            let text = format!("(declare-sort A 0)(declare-fun a () A)(assert {formula})");
            let sizes = coupled_sizes(&text, &[2]).unwrap();
            assert_eq!(sizes, [size], "{formula}");
        }
    }

    #[test]
    fn coupled_nested_quantifiers_keep_both_boolean_values() {
        assert_eq!(
            coupled_sizes(
                "(declare-sort A 0)(declare-fun a () A)
                 (assert (forall ((p Bool))
                   (exists ((x A)) (= p (= x a)))))",
                &[2],
            ),
            Some(vec![2])
        );
        assert_eq!(
            coupled_sizes(
                "(declare-sort A 0)(declare-sort B 0)(declare-fun a () A)
                 (declare-fun f (A) B)(declare-fun b () B)
                 (assert (forall ((x A)) (exists ((y B))
                   (and (= x a) (not (= y (f x)))))))",
                &[2, 2],
            ),
            Some(vec![1, 2])
        );
    }

    #[test]
    fn coupled_domains_are_nonempty_and_do_not_create_false_existential_witnesses() {
        for formula in [
            "(exists ((x A)) (not (= x x)))",
            "(not (exists ((x A)) (= x x)))",
            "(and (forall ((x A)) (= x a))
              (exists ((x A)) (not (= x a))))",
            "(forall ((p Bool)) p)",
        ] {
            assert_eq!(
                coupled_sizes(
                    &format!("(declare-sort A 0)(declare-fun a () A)(assert {formula})"),
                    &[2],
                ),
                None,
                "{formula}"
            );
        }
    }

    #[test]
    fn coupled_presence_flags_require_a_prefix() {
        let source = crate::query::quantified::smtlib_reader::read(
            "(declare-sort A 0)(assert (forall ((x A)) (= x x)))",
            false,
        )
        .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut problem = Problem::new(&source.snapshot, &[3], &control).ok().unwrap();
        problem.allow_smaller_domains().ok().unwrap();
        let flags = problem.active.values().next().unwrap();
        let last = flags[2];
        let middle = flags[1];
        let absent = problem.session.construct(Operator::Not, &[middle]).unwrap();
        problem.session.assert(last, None).unwrap();
        problem.session.assert(absent, None).unwrap();
        assert!(problem.solve().ok().unwrap().is_none());
    }

    #[test]
    fn coupled_search_rejection_and_boolean_only_inputs_authorize_no_sat() {
        for (text, expected) in [
            ("(declare-sort A 0)(assert (forall ((x A)) (= x x)))", 3),
            ("(assert (forall ((p Bool)) (or p (not p))))", 0),
        ] {
            let source = crate::query::quantified::smtlib_reader::read(text, false).unwrap();
            let control = CheckControl::new(&crate::query::CheckLimits::default());
            let mut calls = 0;
            assert!(coupled_models::<()>(&source.snapshot, &control, &mut |_| {
                calls += 1;
                Ok(None)
            })
            .unwrap()
            .is_none());
            assert_eq!(calls, expected);
        }
    }

    #[test]
    fn coupled_search_preserves_resource_stops_and_table_bounds() {
        let source = crate::query::quantified::smtlib_reader::read(
            "(declare-sort A 0)(assert (forall ((x A)) (= x x)))",
            false,
        )
        .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert!(
            coupled_models::<()>(&source.snapshot, &control.within_work(0), &mut |_| {
                panic!("a stopped search must not propose a model")
            })
            .is_err()
        );
        let mut problem = Problem::new(&source.snapshot, &[2], &control).ok().unwrap();
        problem.storage = Poller::bounded(&control, 0);
        assert!(matches!(
            problem.allow_smaller_domains(),
            Err(Failure::Stopped(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            )))
        ));
        let signature = ["A"; 17].join(" ");
        let large = crate::query::quantified::smtlib_reader::read(
            &format!(
                "(declare-sort A 0)(declare-fun f ({signature}) A)
                 (assert (forall ((x A)) (= x x)))"
            ),
            false,
        )
        .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert!(coupled_models::<()>(&large.snapshot, &control, &mut |_| {
            panic!("oversized tables must not propose a model")
        })
        .unwrap()
        .is_none());
    }

    fn observed_query(two_sorts: bool) -> (Session, QuerySnapshot) {
        let mut source = Session::new();
        let input = source.declare_sort("U").unwrap();
        let output = if two_sorts {
            source.declare_sort("V").unwrap()
        } else {
            input
        };
        let function = source.declare("f", &[input], output).unwrap();
        let mut first = None;
        for i in 0..MAX_CARDINALITY + 2 {
            let constant = source.declare(format!("a{i}"), &[], input).unwrap();
            let argument = source.apply(constant, &[]).unwrap();
            let application = source.apply(function, &[argument]).unwrap();
            if let Some(first) = first {
                let equality = source
                    .construct(Operator::Equal, &[application, first])
                    .unwrap();
                source.assert(equality, None).unwrap();
            } else {
                first = Some(application);
            }
        }
        let snapshot = source
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        (source, snapshot)
    }

    #[test]
    fn observed_seed_bounds_compound_support_and_keeps_explicit_minima() {
        let (_source, snapshot) = observed_query(true);
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut storage = Poller::bounded(&control, FINITE_MEMORY_BYTES);
        assert_eq!(
            observed_seed(&snapshot, &[1, 1], &control, &mut storage)
                .ok()
                .unwrap(),
            Some(vec![1, MAX_CARDINALITY])
        );
        assert_eq!(
            observed_seed(&snapshot, &[2, 3], &control, &mut storage)
                .ok()
                .unwrap(),
            None
        );
        let stopped = control.within_work(0);
        let mut stopped_storage = Poller::bounded(&stopped, FINITE_MEMORY_BYTES);
        assert!(matches!(
            observed_seed(&snapshot, &[1, 1], &stopped, &mut stopped_storage),
            Err(Failure::Stopped(_))
        ));
    }

    #[test]
    fn observed_seed_follows_singletons_and_is_not_repeated() {
        for (two_sorts, prefix, count) in [
            (
                true,
                vec![vec![1, 1], vec![1, MAX_CARDINALITY], vec![2, 2]],
                MAX_CARDINALITY * MAX_CARDINALITY,
            ),
            (
                false,
                vec![vec![1], vec![MAX_CARDINALITY], vec![2]],
                MAX_CARDINALITY,
            ),
        ] {
            let (_source, snapshot) = observed_query(two_sorts);
            let control = CheckControl::new(&crate::query::CheckLimits::default());
            let mut seen = Vec::new();
            assert!(fixed_model::<()>(&snapshot, &control, |candidate| {
                let sizes: Vec<_> = snapshot
                    .live_sorts()
                    .filter(|(sort, _)| *sort != snapshot.bool_sort())
                    .map(|(sort, _)| {
                        candidate
                            .candidate()
                            .domains()
                            .iter()
                            .find(|domain| domain.sort == sort)
                            .unwrap()
                            .members
                            .len()
                    })
                    .collect();
                seen.push(sizes);
                Ok(None)
            })
            .unwrap()
            .is_none());
            assert_eq!(&seen[..prefix.len()], prefix.as_slice());
            assert_eq!(seen.len(), count);
            let unique: std::collections::HashSet<_> = seen.iter().collect();
            assert_eq!(unique.len(), seen.len());
        }
    }

    fn seed_for(text: &str) -> Option<Vec<usize>> {
        let source = crate::query::quantified::smtlib_reader::read(text, false).unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut storage = Poller::bounded(&control, FINITE_MEMORY_BYTES);
        cardinality_seed(&source.snapshot, &control, &mut storage)
            .ok()
            .unwrap()
    }

    #[test]
    fn mixed_cardinality_seed_uses_mandatory_conjuncts_and_maximum_bounds() {
        assert_eq!(
            seed_for(
                "(declare-sort U 0)(declare-sort T 0)
                 (declare-fun a () U)(declare-fun b () U)(declare-fun c () U)
                 (declare-fun f (U) U)
                 (assert (and (distinct a b c) (not (= (f a) (f b)))
                   (forall ((x T)) (= x x))))"
            ),
            Some(vec![3, 1])
        );
        assert_eq!(
            seed_for(
                "(declare-sort U 0)(declare-fun a () U)
                 (declare-fun b () U)(declare-fun c () U)
                 (assert (not (= a b)))(assert (not (= b c)))"
            ),
            Some(vec![2])
        );
    }

    #[test]
    fn cardinality_seed_ignores_conditional_negative_and_quantified_disequalities() {
        assert_eq!(
            seed_for(
                "(declare-sort U 0)(declare-fun a () U)
                 (declare-fun b () U)(declare-fun c () U)(declare-fun p () Bool)
                 (assert (or p (distinct a b)))
                 (assert (=> p (not (= b c))))
                 (assert (not (distinct a b c)))
                 (assert (forall ((x U)) (not (= x a))))"
            ),
            None
        );
        assert_eq!(
            seed_for(
                "(declare-sort U 0)(declare-fun p () Bool)(declare-fun q () Bool)
                 (assert (not (= p q)))(assert (forall ((x U)) (= x x)))"
            ),
            None
        );
    }

    #[test]
    fn cardinality_seed_uses_signed_ground_assumption_roots() {
        fn form(text: &str) -> crate::reader::SExpr {
            let mut reader = crate::reader::SExprReader::new("assumption.smt2");
            reader.feed(text.as_bytes()).unwrap();
            reader.finish();
            let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("expected one expression");
            };
            form
        }
        let mut source = Session::new();
        let sort = source.declare_sort("U").unwrap();
        source.declare("a", &[], sort).unwrap();
        source.declare("b", &[], sort).unwrap();
        crate::command::execute(
            &mut source,
            form("(define-fun p () Bool (= a b))"),
            crate::query::CheckLimits::default(),
        )
        .unwrap();
        for (text, expected) in [("p", None), ("(not p)", Some(vec![2]))] {
            let assumption = crate::elaboration::elaborate(&mut source, form(text)).unwrap();
            let snapshot = source
                .prepare_query_inputs(
                    &[crate::session::QueryAssumption::Textual(&assumption)],
                    crate::query::CheckLimits::default(),
                )
                .unwrap();
            let control = CheckControl::new(&crate::query::CheckLimits::default());
            let mut storage = Poller::bounded(&control, FINITE_MEMORY_BYTES);
            assert_eq!(
                cardinality_seed(&snapshot, &control, &mut storage)
                    .ok()
                    .unwrap(),
                expected
            );
        }
    }

    #[test]
    fn cardinality_seed_keeps_the_existing_maximum_and_stop_conditions() {
        let mut text = String::from("(declare-sort U 0)");
        let mut names = Vec::new();
        for i in 0..=MAX_CARDINALITY {
            let name = format!("a{i}");
            text.push_str(&format!("(declare-fun {name} () U)"));
            names.push(name);
        }
        text.push_str(&format!("(assert (distinct {}))", names.join(" ")));
        assert_eq!(seed_for(&text), None);
        let source = crate::query::quantified::smtlib_reader::read(&text, false).unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let stopped = control.within_work(0);
        let mut storage = Poller::bounded(&stopped, FINITE_MEMORY_BYTES);
        assert!(matches!(
            cardinality_seed(&source.snapshot, &stopped, &mut storage),
            Err(Failure::Stopped(_))
        ));
        let mut storage = Poller::bounded(&control, 0);
        assert!(matches!(
            cardinality_seed(&source.snapshot, &control, &mut storage),
            Err(Failure::Stopped(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            )))
        ));
    }

    #[test]
    fn rejected_cardinality_seed_preserves_search_and_is_not_repeated() {
        for (text, prefix, count) in [
            (
                "(declare-sort A 0)(declare-sort B 0)
                 (declare-fun a () B)(declare-fun b () B)
                 (assert (distinct a b))(assert (forall ((x A)) (= x x)))",
                vec![vec![1, 2], vec![2, 2]],
                MAX_CARDINALITY * (MAX_CARDINALITY - 1),
            ),
            (
                "(declare-sort B 0)(declare-fun a () B)(declare-fun b () B)
                 (assert (distinct a b))",
                vec![vec![2], vec![3]],
                MAX_CARDINALITY - 1,
            ),
        ] {
            let source = crate::query::quantified::smtlib_reader::read(text, false).unwrap();
            let control = CheckControl::new(&crate::query::CheckLimits::default());
            let mut seen = Vec::new();
            assert!(fixed_model::<()>(&source.snapshot, &control, |candidate| {
                let sizes: Vec<_> = source
                    .snapshot
                    .live_sorts()
                    .filter(|(sort, _)| *sort != source.snapshot.bool_sort())
                    .map(|(sort, _)| {
                        candidate
                            .candidate()
                            .domains()
                            .iter()
                            .find(|domain| domain.sort == sort)
                            .unwrap()
                            .members
                            .len()
                    })
                    .collect();
                seen.push(sizes);
                Ok(None)
            })
            .unwrap()
            .is_none());
            assert_eq!(&seen[..prefix.len()], prefix.as_slice());
            assert_eq!(seen.len(), count);
            let unique: std::collections::HashSet<_> = seen.iter().collect();
            assert_eq!(unique.len(), seen.len());
        }
    }

    #[test]
    fn cardinalities_include_mixed_nonempty_domains() {
        let mut sizes = [1, 1];
        let mut actual = vec![sizes];
        while advance_cardinalities(&mut sizes, 2) {
            actual.push(sizes);
        }
        assert_eq!(actual, [[1, 1], [1, 2], [2, 1], [2, 2]]);
    }

    #[test]
    fn boolean_combinations_preserve_empty_and_singleton_products() {
        let mut session = Session::new();
        let source = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut problem = Problem::new(&source, &[], &control).ok().unwrap();
        for operator in [Operator::And, Operator::Or] {
            let empty = problem.apply(operator, &[]).ok().unwrap();
            assert_eq!(
                problem.session.term(empty).unwrap().operator,
                Operator::BoolConst(operator == Operator::And)
            );
            assert_eq!(problem.apply(operator, &[empty]).ok(), Some(empty));
            assert!(problem.apply(operator, &[empty, empty]).is_ok());
        }
    }

    #[test]
    fn empty_universe_and_exhausted_work_never_produce_candidates() {
        let mut source = Session::new();
        source.declare_sort("S").unwrap();
        let snapshot = source
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert!(matches!(
            Problem::new(&snapshot, &[0], &control),
            Err(Failure::Incomplete)
        ));
        assert!(find_model(&snapshot, &control.within_work(0), |_| Ok(Some(()))).is_err());
    }

    #[test]
    fn allocation_budget_is_a_cooperative_memory_stop() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut storage = Poller::bounded(&control, 0);
        let mut values = Vec::<u64>::new();
        assert!(matches!(
            storage.reserve(&mut values, 1),
            Err(CertifierFailure::Stopped(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            )))
        ));
        assert!(values.is_empty());
    }

    #[test]
    fn expansion_cap_is_cumulative_across_nested_quantifiers() {
        let source = crate::query::quantified::smtlib_reader::read(
            "(declare-sort S 0)(declare-fun P (S S S) Bool)
             (assert (forall ((x1 S)(x2 S)(x3 S)(x4 S))
               (exists ((y1 S)(y2 S)(y3 S)(y4 S))
                 (forall ((z1 S)(z2 S)(z3 S)(z4 S)) (P x1 y1 z1)))))",
            false,
        )
        .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut problem = Problem::new(&source.snapshot, &[4], &control).ok().unwrap();
        let root = source
            .snapshot
            .original_view()
            .unwrap()
            .assertions()
            .next()
            .unwrap()
            .root;
        assert!(matches!(
            problem.node(root, &mut Vec::new(), 0),
            Err(Failure::Incomplete)
        ));
        assert_eq!(problem.remaining_instances, 0);
        assert!(control.poll().is_ok());
    }

    #[test]
    fn expansion_cap_is_shared_by_separate_assertions() {
        let source = crate::query::quantified::smtlib_reader::read(
            "(assert (forall ((p Bool)) (or p (not p))))
             (assert (exists ((q Bool)) q))",
            false,
        )
        .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut problem = Problem::new(&source.snapshot, &[], &control).ok().unwrap();
        problem.remaining_instances = 3;
        let roots: Vec<_> = source
            .snapshot
            .original_view()
            .unwrap()
            .assertions()
            .map(|assertion| assertion.root)
            .collect();
        assert!(problem.node(roots[0], &mut Vec::new(), 0).is_ok());
        assert_eq!(problem.remaining_instances, 1);
        assert!(matches!(
            problem.node(roots[1], &mut Vec::new(), 0),
            Err(Failure::Incomplete)
        ));
    }
}
