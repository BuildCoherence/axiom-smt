use std::collections::{HashMap, HashSet};
use std::time::Duration;

use axiom_smt::command::{
    execute_with_reset_config, AppliedCommand, CommandOutcomeKind, CommandRequest, InfoFlag,
    OptionSetting,
};
use axiom_smt::definition::DefinitionId;
use axiom_smt::query::{CheckLimits, ProofMode, QuerySnapshot, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use axiom_smt::session::{AssertionId, Session};
use axiom_smt::term::{Declaration, Operator, Sort, Term};

use crate::trace::{hex, unhex, BindingOrigin, OpRow, OriginRow, TermRow, Trace};

struct Capture {
    events: Vec<Vec<String>>,
    queries: HashMap<usize, Vec<String>>,
    count: usize,
}

fn number(value: &str) -> Result<usize, String> {
    value
        .parse()
        .map_err(|_| format!("invalid number: {value}"))
}

fn capture_record(record: &str, input: &[u8]) -> Result<Capture, String> {
    let mut lines = record.lines();
    if lines.next() != Some("axiom-smt-cli-capture\t1") {
        return Err("unsupported capture version".into());
    }
    let input_row = lines.next().ok_or("capture input missing")?;
    let encoded = input_row
        .strip_prefix("input\t")
        .ok_or("capture input malformed")?;
    if unhex(encoded)? != input {
        return Err("capture input differs from source bytes".into());
    }
    let mut events = Vec::new();
    let mut queries: HashMap<usize, Vec<String>> = HashMap::new();
    let mut complete = None;
    let mut had_gap = false;
    for line in lines {
        let fields: Vec<String> = line.split('\t').map(str::to_owned).collect();
        match fields.first().map(String::as_str) {
            Some("event") => {
                if fields.len() != 9 || number(&fields[1])? != events.len() {
                    return Err("capture event shape or ordinal invalid".into());
                }
                events.push(fields);
            }
            Some("query" | "qsort" | "qdecl" | "qdef" | "qassert" | "qassume" | "qterm") => {
                if fields.len() < 3 {
                    return Err("capture query row malformed".into());
                }
                let id = number(&fields[1])?;
                queries.entry(id).or_default().push(line.to_owned());
            }
            Some("end") => {
                if fields.len() != 3 || complete.is_some() {
                    return Err("capture end malformed".into());
                }
                complete = Some((fields[1].clone(), number(&fields[2])?));
            }
            Some("gap") => had_gap = true,
            _ => return Err("unknown capture row".into()),
        }
    }
    let (status, count) = complete.ok_or("capture end missing")?;
    if status != "complete" {
        return Err(format!("capture not complete: {status}"));
    }
    if had_gap || count == 0 || queries.len() != count {
        return Err("complete capture has gap or missing query".into());
    }
    if events.iter().any(|event| event[2] != "accepted") {
        return Err("complete capture has unaccepted event".into());
    }
    Ok(Capture {
        events,
        queries,
        count,
    })
}

fn source<'a>(input: &'a [u8], form: &SExpr) -> Result<&'a [u8], String> {
    input
        .get(form.span.start..form.span.end)
        .ok_or_else(|| "source span outside input".into())
}

fn command_name(form: &SExpr) -> Result<&str, String> {
    if let SExprKind::List(items) = &form.kind {
        if let Some(SExpr {
            kind: SExprKind::Atom(token),
            ..
        }) = items.first()
        {
            return Ok(&token.text);
        }
    }
    Err("accepted command has no name".into())
}

fn count_argument(form: &SExpr) -> Result<usize, String> {
    if let SExprKind::List(items) = &form.kind {
        if let Some(SExpr {
            kind: SExprKind::Atom(token),
            ..
        }) = items.get(1)
        {
            return number(&token.text);
        }
    }
    Err("scope command has no count".into())
}

struct TermFrame {
    term: Term,
    children: Vec<Term>,
    next_child: usize,
}

fn term_postorder(
    root: Term,
    known: &HashMap<Term, usize>,
    mut children: impl FnMut(Term) -> Result<Vec<Term>, String>,
) -> Result<Vec<Term>, String> {
    if known.contains_key(&root) {
        return Ok(Vec::new());
    }
    let mut active = HashSet::from([root]);
    let mut finished = HashSet::new();
    let mut frames = vec![TermFrame {
        term: root,
        children: children(root)?,
        next_child: 0,
    }];
    let mut order = Vec::new();
    while let Some(frame) = frames.last_mut() {
        if let Some(&child) = frame.children.get(frame.next_child) {
            frame.next_child += 1;
            if known.contains_key(&child) || finished.contains(&child) {
                continue;
            }
            if !active.insert(child) {
                return Err("cyclic term graph".into());
            }
            frames.push(TermFrame {
                term: child,
                children: children(child)?,
                next_child: 0,
            });
        } else {
            let term = frames.pop().expect("frame exists").term;
            active.remove(&term);
            finished.insert(term);
            order.push(term);
        }
    }
    Ok(order)
}

struct Builder {
    input: Vec<u8>,
    capture: Capture,
    trace: Trace,
    sorts: HashMap<Sort, usize>,
    declarations: HashMap<Declaration, usize>,
    definitions: HashMap<DefinitionId, usize>,
    assertions: HashMap<AssertionId, usize>,
    terms: HashMap<Term, usize>,
    source_definition_offset: u64,
    native_mutation_epoch: u64,
    timeout_millis: u64,
    start_mode: bool,
}

impl Builder {
    fn new(input: Vec<u8>, capture: Capture, session: &Session) -> Self {
        Self {
            input,
            capture,
            trace: Trace::default(),
            sorts: HashMap::from([(session.bool_sort(), 0)]),
            declarations: HashMap::new(),
            definitions: HashMap::new(),
            assertions: HashMap::new(),
            terms: HashMap::new(),
            source_definition_offset: 0,
            native_mutation_epoch: 0,
            timeout_millis: 0,
            start_mode: true,
        }
    }

    fn sort(&self, sort: Sort) -> Result<usize, String> {
        self.sorts
            .get(&sort)
            .copied()
            .ok_or("unregistered sort".into())
    }

    fn declaration(&self, declaration: Declaration) -> Result<usize, String> {
        self.declarations
            .get(&declaration)
            .copied()
            .ok_or("unregistered declaration".into())
    }

    fn operator(&self, operator: Operator) -> Result<String, String> {
        Ok(match operator {
            Operator::BoolConst(value) => format!("bool:{}", u8::from(value)),
            Operator::Apply(declaration) => format!("apply:{}", self.declaration(declaration)?),
            Operator::Equal => "equal".into(),
            Operator::Distinct => "distinct".into(),
            Operator::Not => "not".into(),
            Operator::And => "and".into(),
            Operator::Or => "or".into(),
            Operator::Implies => "implies".into(),
            Operator::Xor => "xor".into(),
            Operator::Ite => "ite".into(),
            Operator::BitVector(_) => {
                return Err(
                    "UNREPRESENTABLE:bit-vector operators require native trace support".into(),
                )
            }
        })
    }

    fn term(&mut self, session: &Session, term: Term) -> Result<usize, String> {
        let support = session
            .live_term_support(term)
            .map_err(|error| format!("term graph: {error:?}"))?;
        let order = term_postorder(term, &self.terms, |node| {
            support
                .get(&node)
                .map(|view| view.arguments.clone())
                .ok_or("term graph node missing".into())
        })?;
        for node in order {
            let view = support.get(&node).ok_or("term graph node missing")?;
            let arguments = view
                .arguments
                .iter()
                .copied()
                .map(|child| {
                    self.terms
                        .get(&child)
                        .copied()
                        .ok_or("term child missing".into())
                })
                .collect::<Result<Vec<_>, String>>()?;
            let id = self.trace.terms.len();
            self.trace.terms.push(TermRow {
                id,
                operator: self.operator(view.operator)?,
                sort: self.sort(view.sort)?,
                arguments,
            });
            self.terms.insert(node, id);
        }
        self.terms
            .get(&term)
            .copied()
            .ok_or("term root missing".into())
    }

    fn expansion_ids(
        &self,
        source: &axiom_smt::elaboration::ElaboratedTerm,
    ) -> Result<String, String> {
        source
            .expansions
            .iter()
            .map(|expansion| {
                self.definitions
                    .get(&expansion.definition.id)
                    .copied()
                    .map(|id| id.to_string())
                    .ok_or_else(|| "unregistered definition expansion".into())
            })
            .collect::<Result<Vec<_>, _>>()
            .map(|ids| ids.join(","))
    }

    fn origin(
        &mut self,
        ordinal: usize,
        root: usize,
        source: &axiom_smt::elaboration::ElaboratedTerm,
    ) -> Result<(), String> {
        let expansions = source
            .expansions
            .iter()
            .map(|expansion| {
                self.definitions
                    .get(&expansion.definition.id)
                    .copied()
                    .map(|id| (id, expansion.call_source.start, expansion.call_source.end))
                    .ok_or_else(|| "origin references unregistered definition".into())
            })
            .collect::<Result<Vec<_>, String>>()?;
        let bindings = source
            .bindings
            .iter()
            .map(|binding| BindingOrigin {
                id: binding.id.0,
                name_start: binding.name_source.start,
                name_end: binding.name_source.end,
                value_start: binding.value_source.start,
                value_end: binding.value_source.end,
                scope_start: binding.scope_source.start,
                scope_end: binding.scope_source.end,
            })
            .collect();
        let substitutions = source
            .substitutions
            .iter()
            .map(|substitution| {
                (
                    substitution.binding.0,
                    substitution.source.start,
                    substitution.source.end,
                )
            })
            .collect();
        self.trace.origins.push(OriginRow {
            operation: self.trace.operations.len(),
            ordinal,
            root,
            start: source.original.span.start,
            end: source.original.span.end,
            expansions,
            bindings,
            substitutions,
        });
        Ok(())
    }

    fn applied(
        &mut self,
        session: &Session,
        applied: AppliedCommand,
    ) -> Result<(Option<usize>, String), String> {
        Ok(match applied {
            AppliedCommand::DeclareSort(sort) => {
                let id = self.trace.sorts.len() + 1;
                let name = session
                    .sort_name(sort)
                    .map_err(|error| format!("sort: {error:?}"))?
                    .ok_or("unnamed declared sort")?
                    .to_owned();
                self.sorts.insert(sort, id);
                self.trace.sorts.push((id, name));
                (Some(id), String::new())
            }
            AppliedCommand::DefineSort(_) => {
                return Err("UNREPRESENTABLE:sort aliases require native trace support".into())
            }
            AppliedCommand::Declare(declaration) => {
                let id = self.trace.declarations.len() + 1;
                let view = session
                    .declaration(declaration)
                    .map_err(|error| format!("declaration: {error:?}"))?;
                let args = view
                    .arguments
                    .iter()
                    .map(|&sort| self.sort(sort))
                    .collect::<Result<Vec<_>, _>>()?;
                let result = self.sort(view.result)?;
                self.trace
                    .declarations
                    .push((id, view.name.to_owned(), args, result));
                self.declarations.insert(declaration, id);
                (Some(id), String::new())
            }
            AppliedCommand::DefineFun(definition) => {
                let id = self.trace.definitions.len() + 1;
                let view = session
                    .definition(definition)
                    .map_err(|error| format!("definition: {error:?}"))?;
                let args = view
                    .parameters
                    .iter()
                    .map(|parameter| self.sort(parameter.sort))
                    .collect::<Result<Vec<_>, _>>()?;
                let result = self.sort(view.result)?;
                self.trace.definitions.push((
                    id,
                    view.name.clone(),
                    args,
                    result,
                    view.original.span.start,
                    view.original.span.end,
                ));
                self.definitions.insert(definition, id);
                self.source_definition_offset += 1;
                (Some(id), String::new())
            }
            AppliedCommand::Assert(assertion) => {
                let id = self.assertions.len() + 1;
                let view = session
                    .assertion(assertion)
                    .ok_or("accepted assertion missing")?;
                let root = self.term(session, view.term)?;
                let name = view
                    .original_name
                    .as_deref()
                    .map_or("-".into(), |name| hex(name.as_bytes()));
                let expansions = view
                    .source()
                    .map(|source| self.expansion_ids(source))
                    .transpose()?
                    .unwrap_or_default();
                if let Some(source) = view.source() {
                    self.origin(0, root, source)?;
                }
                self.assertions.insert(assertion, id);
                (Some(id), format!("{root},{name},{expansions}"))
            }
            AppliedCommand::Reset => {
                self.sorts.insert(session.bool_sort(), 0);
                self.timeout_millis = 0;
                self.start_mode = true;
                (None, String::new())
            }
            AppliedCommand::ResetAssertions => (None, String::new()),
            AppliedCommand::Push | AppliedCommand::Pop => (None, String::new()),
        })
    }

    fn query(
        &mut self,
        snapshot: &QuerySnapshot,
        check: usize,
        ordinal: usize,
    ) -> Result<String, String> {
        let rows = self
            .capture
            .queries
            .get(&check)
            .ok_or("capture query missing")?
            .clone();
        let mut expected = Vec::new();
        let timeout = snapshot
            .limits()
            .timeout
            .map_or("-".into(), |value| value.as_millis().to_string());
        expected.push(format!(
            "query\t{check}\t{ordinal}\t{}\t{}\t{timeout}\t{}",
            snapshot.generation(),
            snapshot.mutation_epoch(),
            u8::from(snapshot.config().proof_mode == ProofMode::Enabled)
        ));
        for (sort, view) in snapshot.live_sorts() {
            expected.push(format!(
                "qsort\t{check}\t{}\t{}",
                self.sort(sort)?,
                view.name
                    .as_deref()
                    .map_or("-".into(), |name| hex(name.as_bytes()))
            ));
        }
        for (declaration, view) in snapshot.live_declarations() {
            let arguments = view
                .arguments
                .iter()
                .map(|&sort| self.sort(sort).map(|id| id.to_string()))
                .collect::<Result<Vec<_>, _>>()?
                .join(",");
            expected.push(format!(
                "qdecl\t{check}\t{}\t{}\t{arguments}\t{}",
                self.declaration(declaration)?,
                hex(view.name.as_bytes()),
                self.sort(view.result)?
            ));
        }
        for definition in snapshot.live_definitions() {
            let id = self
                .definitions
                .get(&definition.id)
                .ok_or("query definition lacks registration")?;
            let args = definition
                .parameters
                .iter()
                .map(|p| self.sort(p.sort).map(|id| id.to_string()))
                .collect::<Result<Vec<_>, _>>()?
                .join(",");
            expected.push(format!(
                "qdef\t{check}\t{id}\t{}\t{args}\t{}\t{}",
                hex(definition.name.as_bytes()),
                self.sort(definition.result)?,
                hex(source(&self.input, &definition.original)?)
            ));
        }
        let sorts = self.sorts.clone();
        let declarations = self.declarations.clone();
        let mut dag = QueryDag::new(snapshot, &sorts, &declarations);
        for assertion in snapshot.assertions() {
            let id = self
                .assertions
                .get(&assertion.id)
                .ok_or("query assertion lacks registration")?;
            let root = dag.term(assertion.term)?;
            let name = assertion
                .original_name
                .as_deref()
                .map_or("-".into(), |name| hex(name.as_bytes()));
            let src = assertion
                .source()
                .map(|item| source(&self.input, &item.original).map(hex))
                .transpose()?
                .unwrap_or("-".into());
            let expansions = assertion
                .source()
                .map(|item| self.expansion_ids(item))
                .transpose()?
                .unwrap_or_default();
            expected.push(format!(
                "qassert\t{check}\t{id}\t{name}\t{root}\t{src}\t{expansions}"
            ));
        }
        let mut assumptions = Vec::new();
        for (index, assumption) in snapshot.assumptions().iter().enumerate() {
            let root = dag.term(assumption.term)?;
            let src = snapshot
                .assumption_source(index)
                .map(|item| source(&self.input, &item.original).map(hex))
                .transpose()?
                .unwrap_or("-".into());
            let expansions = snapshot
                .assumption_source(index)
                .map(|item| self.expansion_ids(item))
                .transpose()?
                .unwrap_or_default();
            expected.push(format!(
                "qassume\t{check}\t{index}\t{}\t{root}\t{src}\t{expansions}",
                u8::from(assumption.negated)
            ));
            let global = self.term_from_snapshot(snapshot, assumption.term)?;
            if let Some(origin) = snapshot.assumption_source(index) {
                self.origin(index, global, origin)?;
            }
            let atom = snapshot
                .term(assumption.atom)
                .ok_or("assumption atom missing")?;
            if !matches!(atom.operator, Operator::Apply(_)) || !atom.arguments.is_empty() {
                return Err("UNREPRESENTABLE:defined-symbol assumption expands to nonliteral native assumption".into());
            }
            assumptions.push(format!(
                "{global}:{}:{}",
                u8::from(assumption.negated),
                expansions.replace(',', "+")
            ));
        }
        for (index, row) in dag.rows.iter().enumerate() {
            expected.push(format!("qterm\t{check}\t{index}\t{row}"));
        }
        if expected != rows {
            let mismatch = expected
                .iter()
                .zip(&rows)
                .position(|(left, right)| left != right)
                .unwrap_or(expected.len().min(rows.len()));
            return Err(format!(
                "CLI query differs at check {check}, row {mismatch}: expected {:?}, observed {:?}",
                expected
                    .get(mismatch)
                    .map(|row| row.chars().take(180).collect::<String>()),
                rows.get(mismatch)
                    .map(|row| row.chars().take(180).collect::<String>())
            ));
        }
        Ok(assumptions.join(","))
    }

    fn term_from_snapshot(
        &mut self,
        snapshot: &QuerySnapshot,
        term: Term,
    ) -> Result<usize, String> {
        let order = term_postorder(term, &self.terms, |node| {
            snapshot
                .term(node)
                .map(|view| view.arguments.clone())
                .ok_or("missing snapshot term".into())
        })?;
        for node in order {
            let view = snapshot.term(node).ok_or("missing snapshot term")?;
            let arguments = view
                .arguments
                .iter()
                .map(|child| {
                    self.terms
                        .get(child)
                        .copied()
                        .ok_or("snapshot child missing".into())
                })
                .collect::<Result<Vec<_>, String>>()?;
            let id = self.trace.terms.len();
            self.trace.terms.push(TermRow {
                id,
                operator: self.operator(view.operator)?,
                sort: self.sort(view.sort)?,
                arguments,
            });
            self.terms.insert(node, id);
        }
        self.terms
            .get(&term)
            .copied()
            .ok_or("snapshot root missing".into())
    }

    fn process(&mut self, session: &mut Session, form: SExpr) -> Result<bool, String> {
        let ordinal = self.trace.operations.len();
        let event = self
            .capture
            .events
            .get(ordinal)
            .ok_or("missing capture event")?
            .clone();
        let kind = command_name(&form)?.to_owned();
        if event[2] != "accepted"
            || unhex(&event[3])? != kind.as_bytes()
            || unhex(&event[8])? != source(&self.input, &form)?
        {
            return Err(format!("capture source event mismatch at {ordinal}"));
        }
        let before = session.query_generation();
        if number(&event[4])? as u64 != before {
            return Err(format!("capture generation before mismatch at {ordinal}"));
        }
        let limits = CheckLimits {
            timeout: (self.timeout_millis != 0).then(|| Duration::from_millis(self.timeout_millis)),
            cancellation: None,
        };
        let outcome =
            execute_with_reset_config(session, form.clone(), limits, SessionConfig::default())
                .map_err(|error| format!("preparation command defect at {ordinal}: {error:?}"))?;
        let (source_id, data, stop) = match outcome.kind {
            CommandOutcomeKind::Applied(applied) => {
                let result = self.applied(session, applied)?;
                if applied != AppliedCommand::ResetAssertions && applied != AppliedCommand::Reset {
                    self.start_mode = false;
                }
                (
                    result.0,
                    if matches!(applied, AppliedCommand::Push | AppliedCommand::Pop) {
                        count_argument(&form)?.to_string()
                    } else {
                        result.1
                    },
                    false,
                )
            }
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                self.start_mode = false;
                let snapshot = prepared
                    .snapshot()
                    .ok_or("complete capture check stopped")?;
                let check = self.trace.checks;
                let assumptions = self.query(snapshot, check, ordinal)?;
                self.trace.checks += 1;
                let timeout = snapshot
                    .limits()
                    .timeout
                    .map_or("-".into(), |value| value.as_millis().to_string());
                (
                    Some(check),
                    format!(
                        "{check},{},{},{timeout}:{assumptions}",
                        snapshot.mutation_epoch(),
                        self.native_mutation_epoch
                    ),
                    false,
                )
            }
            CommandOutcomeKind::Request(CommandRequest::SetLogic(_)) => {
                if !self.start_mode {
                    return Err("capture accepted late set-logic".into());
                }
                self.start_mode = false;
                (None, String::new(), false)
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(setting)) => {
                match setting {
                    OptionSetting::TimeoutMillis(value) => self.timeout_millis = value,
                    OptionSetting::ProduceModels(_) | OptionSetting::GlobalDeclarationsFalse
                        if !self.start_mode =>
                    {
                        return Err("capture accepted late start option".into())
                    }
                    _ => {}
                }
                (None, String::new(), false)
            }
            CommandOutcomeKind::Request(
                CommandRequest::GetModel
                | CommandRequest::GetValue(_)
                | CommandRequest::GetValueReadback(_)
                | CommandRequest::GetInfo(InfoFlag::ReasonUnknown),
            ) => return Err("complete capture has result-dependent request".into()),
            CommandOutcomeKind::Request(CommandRequest::Exit) => (None, String::new(), true),
            CommandOutcomeKind::Request(_) => (None, String::new(), false),
        };
        let after = session.query_generation();
        if number(&event[5])? as u64 != after
            || event[6] != source_id.map_or("-".into(), |id| id.to_string())
            || !event[7].is_empty()
        {
            return Err(format!("capture effect mismatch at {ordinal}"));
        }
        let native_before = before
            .checked_sub(self.source_definition_offset - u64::from(kind == "define-fun"))
            .ok_or("definition offset before underflow")?;
        let native_after = after
            .checked_sub(self.source_definition_offset)
            .ok_or("definition offset after underflow")?;
        if matches!(
            kind.as_str(),
            "declare-sort"
                | "declare-const"
                | "declare-fun"
                | "assert"
                | "push"
                | "pop"
                | "reset"
                | "reset-assertions"
        ) && after > before
        {
            self.native_mutation_epoch = native_after;
        }
        self.trace.operations.push(OpRow {
            ordinal,
            kind,
            start: form.span.start,
            end: form.span.end,
            source_id,
            raw_before: before,
            raw_after: after,
            native_before,
            native_after,
            data,
        });
        Ok(stop)
    }
}

struct QueryDag<'a> {
    snapshot: &'a QuerySnapshot,
    sorts: &'a HashMap<Sort, usize>,
    declarations: &'a HashMap<Declaration, usize>,
    indices: HashMap<Term, usize>,
    rows: Vec<String>,
}

impl<'a> QueryDag<'a> {
    fn new(
        snapshot: &'a QuerySnapshot,
        sorts: &'a HashMap<Sort, usize>,
        declarations: &'a HashMap<Declaration, usize>,
    ) -> Self {
        Self {
            snapshot,
            sorts,
            declarations,
            indices: HashMap::new(),
            rows: Vec::new(),
        }
    }

    fn term(&mut self, term: Term) -> Result<usize, String> {
        let order = term_postorder(term, &self.indices, |node| {
            self.snapshot
                .term(node)
                .map(|view| view.arguments.clone())
                .ok_or("missing query DAG term".into())
        })?;
        for node in order {
            let view = self.snapshot.term(node).ok_or("missing query DAG term")?;
            let arguments = view
                .arguments
                .iter()
                .map(|child| {
                    self.indices
                        .get(child)
                        .copied()
                        .map(|id| id.to_string())
                        .ok_or("query DAG child missing".into())
                })
                .collect::<Result<Vec<_>, String>>()?
                .join(",");
            let operator = match view.operator {
                Operator::BoolConst(value) => format!("bool:{}", u8::from(value)),
                Operator::Apply(declaration) => format!(
                    "apply:{}",
                    self.declarations
                        .get(&declaration)
                        .ok_or("missing query DAG declaration")?
                ),
                Operator::Equal => "equal".into(),
                Operator::Distinct => "distinct".into(),
                Operator::Not => "not".into(),
                Operator::And => "and".into(),
                Operator::Or => "or".into(),
                Operator::Implies => "implies".into(),
                Operator::Xor => "xor".into(),
                Operator::Ite => "ite".into(),
                Operator::BitVector(_) => {
                    return Err(
                        "UNREPRESENTABLE:bit-vector operators require native trace support".into(),
                    )
                }
            };
            let sort = self.sorts.get(&view.sort).ok_or("missing query DAG sort")?;
            let id = self.rows.len();
            self.rows.push(format!("{operator}\t{sort}\t{arguments}"));
            self.indices.insert(node, id);
        }
        self.indices
            .get(&term)
            .copied()
            .ok_or("query DAG root missing".into())
    }
}

pub fn compile(input: Vec<u8>, record: &str) -> Result<Trace, String> {
    let capture = capture_record(record, &input)?;
    let mut reader = SExprReader::new("checkpoint");
    reader
        .feed(&input)
        .map_err(|error| format!("reader feed: {error:?}"))?;
    reader.finish();
    let mut session = Session::new();
    let mut builder = Builder::new(input, capture, &session);
    loop {
        match reader
            .next_form()
            .map_err(|error| format!("reader: {error:?}"))?
        {
            ReadOutcome::Item(form) => {
                if builder.process(&mut session, form)? {
                    break;
                }
            }
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => return Err("finished reader needs more bytes".into()),
        }
    }
    if builder.trace.operations.len() != builder.capture.events.len()
        || builder.trace.checks != builder.capture.count
    {
        return Err("source event or check count differs".into());
    }
    builder.trace.validate(builder.input.len())?;
    Ok(builder.trace)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bit_vector_terms_are_unrepresentable_in_source_and_query_dags() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: axiom_smt::query::Logic::QfBv,
            ..SessionConfig::default()
        })
        .unwrap();
        let literal = session.bit_vector_literal("1", 8).unwrap();
        let other = session.bit_vector_literal("2", 8).unwrap();
        let equality = session
            .construct(Operator::Equal, &[literal, other])
            .unwrap();
        session.assert(equality, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let capture = Capture {
            events: Vec::new(),
            queries: HashMap::new(),
            count: 0,
        };
        let mut source = Builder::new(Vec::new(), capture, &session);
        source.sorts.insert(session.term_sort(literal).unwrap(), 1);
        let expected = "UNREPRESENTABLE:bit-vector operators require native trace support";
        assert_eq!(source.term(&session, literal), Err(expected.into()));
        let mut dag = QueryDag::new(&snapshot, &source.sorts, &source.declarations);
        assert_eq!(dag.term(literal), Err(expected.into()));
    }

    #[test]
    fn deep_shared_terms_compile_in_source_and_snapshot_on_small_stack() {
        let mut session = Session::new();
        let mut term = session.bool_const(true).unwrap();
        let depth = 5_000;
        for _ in 0..depth {
            term = session.construct(Operator::Not, &[term]).unwrap();
        }
        let shared = session.construct(Operator::And, &[term, term]).unwrap();
        session.assert(shared, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let capture = || Capture {
            events: Vec::new(),
            queries: HashMap::new(),
            count: 0,
        };
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let mut source = Builder::new(Vec::new(), capture(), &session);
                let root = source.term(&session, shared).unwrap();
                assert_eq!(root, depth + 1);
                assert_eq!(source.trace.terms.len(), depth + 2);
                assert_eq!(source.trace.terms[root].arguments, [depth, depth]);

                let mut owned = Builder::new(Vec::new(), capture(), &session);
                assert_eq!(owned.term_from_snapshot(&snapshot, shared).unwrap(), root);
                assert_eq!(owned.trace.terms[root].arguments, [depth, depth]);

                let mut dag = QueryDag::new(&snapshot, &source.sorts, &source.declarations);
                assert_eq!(dag.term(shared).unwrap(), root);
                assert_eq!(dag.rows.len(), depth + 2);
                assert!(dag.rows[root].ends_with(&format!("\t{depth},{depth}")));
                assert_eq!(dag.term(shared).unwrap(), root);
                assert_eq!(dag.rows.len(), depth + 2);
                assert_eq!(
                    term_postorder(shared, &HashMap::new(), |_| Ok(vec![shared])),
                    Err("cyclic term graph".into())
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
