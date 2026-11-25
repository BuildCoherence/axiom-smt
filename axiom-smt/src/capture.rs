use std::collections::HashMap;

use axiom_smt::command::{AppliedCommand, CommandError, CommandErrorKind};
use axiom_smt::definition::{DefinitionErrorKind, DefinitionId};
use axiom_smt::elaboration::{ElaborateErrorKind, UnsupportedTerm};
use axiom_smt::query::QuerySnapshot;
use axiom_smt::reader::{Node, NodeKind, ReadError, ReadErrorKind, SourceSpan};
use axiom_smt::session::{AssertionId, Session, SessionError};
use axiom_smt::term::{Declaration, Operator, Sort, Term, TermError};

pub(crate) struct Capture {
    bytes: Vec<u8>,
    events: Vec<String>,
    queries: Vec<String>,
    sorts: HashMap<Sort, usize>,
    declarations: HashMap<Declaration, usize>,
    definitions: HashMap<DefinitionId, usize>,
    assertions: HashMap<AssertionId, usize>,
    next_sort_id: usize,
    check_count: usize,
    complete: bool,
}

impl Capture {
    pub(crate) fn new(bytes: Vec<u8>, boolean: Sort) -> Self {
        let mut sorts = HashMap::new();
        sorts.insert(boolean, 0);
        Self {
            bytes,
            events: Vec::new(),
            queries: Vec::new(),
            sorts,
            declarations: HashMap::new(),
            definitions: HashMap::new(),
            assertions: HashMap::new(),
            next_sort_id: 1,
            check_count: 0,
            complete: true,
        }
    }

    fn source(&self, span: &SourceSpan) -> Result<String, String> {
        self.bytes
            .get(span.start..span.end)
            .map(hex)
            .ok_or_else(|| String::from("source span outside input"))
    }

    fn event(
        &mut self,
        form: &Node<'_>,
        status: &str,
        before: u64,
        after: u64,
        reference: Option<usize>,
        detail: &str,
    ) -> Result<(), String> {
        let kind = match form.kind() {
            NodeKind::List(items) => items.first().and_then(|item| match item.kind() {
                NodeKind::Atom(token) => Some(token.text()),
                NodeKind::List(_) => None,
            }),
            NodeKind::Atom(_) => None,
        }
        .unwrap_or("malformed");
        let raw = self.source(&form.span())?;
        self.events.push(format!(
            "event\t{}\t{status}\t{}\t{before}\t{after}\t{}\t{}\t{raw}",
            self.events.len(),
            hex(kind.as_bytes()),
            reference.map_or(String::from("-"), |id| id.to_string()),
            hex(detail.as_bytes()),
        ));
        Ok(())
    }

    pub(crate) fn rejected(
        &mut self,
        form: &Node<'_>,
        error: &CommandError,
        generation: u64,
    ) -> Result<(), String> {
        let status = if matches!(
            error.kind,
            CommandErrorKind::UnsupportedCommand(_)
                | CommandErrorKind::UnsupportedOption(_)
                | CommandErrorKind::UnsupportedInfo(_)
        ) {
            "unsupported"
        } else {
            "rejected"
        };
        self.complete = false;
        self.event(
            form,
            status,
            generation,
            generation,
            None,
            &format!(
                "{}@{}:{}",
                command_error_tag(&error.kind),
                error.span.start,
                error.span.end
            ),
        )
    }

    pub(crate) fn reader_gap(&mut self, label: &str, error: &ReadError) {
        self.gap(
            label,
            &format!(
                "{}@{}:{}",
                reader_error_tag(error.kind),
                error.span.start,
                error.span.end
            ),
        );
    }

    pub(crate) fn gap(&mut self, label: &str, detail: &str) {
        self.complete = false;
        self.events.push(format!(
            "gap\t{}\t{}\t{}",
            self.events.len(),
            hex(label.as_bytes()),
            hex(detail.as_bytes())
        ));
    }

    pub(crate) fn accepted(
        &mut self,
        form: &Node<'_>,
        before: u64,
        session: &Session,
        applied: Option<AppliedCommand>,
        detail: &str,
    ) -> Result<(), String> {
        let reference = match applied {
            Some(AppliedCommand::DeclareSort(sort)) => {
                let index = self.next_sort_id;
                self.next_sort_id += 1;
                self.sorts.insert(sort, index);
                Some(index)
            }
            Some(AppliedCommand::Declare(declaration)) => {
                let index = self.declarations.len() + 1;
                self.declarations.insert(declaration, index);
                Some(index)
            }
            Some(AppliedCommand::DefineFun(definition)) => {
                let index = self.definitions.len() + 1;
                self.definitions.insert(definition, index);
                Some(index)
            }
            Some(AppliedCommand::Assert(assertion)) => {
                let index = self.assertions.len() + 1;
                self.assertions.insert(assertion, index);
                Some(index)
            }
            Some(AppliedCommand::Reset) => {
                self.sorts.insert(session.bool_sort(), 0);
                None
            }
            _ => None,
        };
        self.event(
            form,
            "accepted",
            before,
            session.query_generation(),
            reference,
            detail,
        )
    }

    pub(crate) fn result_dependent(
        &mut self,
        form: &Node<'_>,
        generation: u64,
    ) -> Result<(), String> {
        self.complete = false;
        self.event(form, "result-dependent", generation, generation, None, "")
    }

    pub(crate) fn stopped(
        &mut self,
        form: &Node<'_>,
        before: u64,
        after: u64,
        reason: &str,
    ) -> Result<(), String> {
        self.complete = false;
        self.event(form, "stopped", before, after, None, reason)
    }

    pub(crate) fn rejected_dispatch(&mut self, form: &Node<'_>, generation: u64, detail: &str) {
        self.complete = false;
        if let Err(error) = self.event(form, "rejected", generation, generation, None, detail) {
            self.gap("rejected-dispatch", &error);
        }
    }

    pub(crate) fn check(
        &mut self,
        form: &Node<'_>,
        before: u64,
        snapshot: &QuerySnapshot,
    ) -> Result<(), String> {
        // The record format has no quantified syntax.
        if snapshot.is_quantified() {
            return Err(String::from("quantified syntax is not captured"));
        }
        let check = self.check_count;
        let mut rows = Vec::new();
        let mut dag = Dag::new(snapshot, &self.sorts, &self.declarations);
        let timeout = snapshot
            .limits()
            .timeout
            .map_or(String::from("-"), |value| value.as_millis().to_string());
        rows.push(format!(
            "query\t{check}\t{}\t{}\t{}\t{timeout}\t{}",
            self.events.len(),
            snapshot.generation(),
            snapshot.mutation_epoch(),
            if snapshot.config().proof_mode == axiom_smt::query::ProofMode::Enabled {
                1
            } else {
                0
            }
        ));
        for (sort, support) in snapshot.live_sorts() {
            let index = self.sort_id(sort)?;
            rows.push(format!(
                "qsort\t{check}\t{index}\t{}",
                option_hex(support.name.as_deref())
            ));
        }
        for (declaration, support) in snapshot.live_declarations() {
            let index = self.decl_id(declaration)?;
            let arguments = support
                .arguments
                .iter()
                .map(|&sort| self.sort_id(sort).map(|id| id.to_string()))
                .collect::<Result<Vec<_>, _>>()?
                .join(",");
            rows.push(format!(
                "qdecl\t{check}\t{index}\t{}\t{arguments}\t{}",
                hex(support.name.as_bytes()),
                self.sort_id(support.result)?
            ));
        }
        for definition in snapshot.live_definitions() {
            let index = self.definition_id(definition.id)?;
            let parameters = definition
                .parameters
                .iter()
                .map(|parameter| self.sort_id(parameter.sort).map(|id| id.to_string()))
                .collect::<Result<Vec<_>, _>>()?
                .join(",");
            rows.push(format!(
                "qdef\t{check}\t{index}\t{}\t{parameters}\t{}\t{}",
                hex(definition.name.as_bytes()),
                self.sort_id(definition.result)?,
                self.source(&definition.original.span)?
            ));
        }
        for assertion in snapshot.assertions() {
            let index = self
                .assertions
                .get(&assertion.id)
                .copied()
                .ok_or_else(|| String::from("assertion without accepted source event"))?;
            let root = dag.term(assertion.term)?;
            let source = assertion
                .source()
                .map(|source| self.source(&source.original.span))
                .transpose()?
                .unwrap_or(String::from("-"));
            let expansions = assertion
                .source()
                .map(|source| self.expansions(source))
                .transpose()?
                .unwrap_or_default();
            rows.push(format!(
                "qassert\t{check}\t{index}\t{}\t{root}\t{source}\t{expansions}",
                option_hex(assertion.original_name.as_deref())
            ));
        }
        for (ordinal, assumption) in snapshot.assumptions().iter().enumerate() {
            let root = dag.term(assumption.term)?;
            let source = snapshot
                .assumption_source(ordinal)
                .map(|source| self.source(&source.original.span))
                .transpose()?
                .unwrap_or(String::from("-"));
            let expansions = snapshot
                .assumption_source(ordinal)
                .map(|source| self.expansions(source))
                .transpose()?
                .unwrap_or_default();
            rows.push(format!(
                "qassume\t{check}\t{ordinal}\t{}\t{root}\t{source}\t{expansions}",
                u8::from(assumption.negated)
            ));
        }
        for (index, row) in dag.rows.into_iter().enumerate() {
            rows.push(format!("qterm\t{check}\t{index}\t{row}"));
        }
        self.event(
            form,
            "accepted",
            before,
            snapshot.generation(),
            Some(check),
            "",
        )?;
        self.check_count += 1;
        self.queries.extend(rows);
        Ok(())
    }

    fn sort_id(&self, sort: Sort) -> Result<usize, String> {
        self.sorts
            .get(&sort)
            .copied()
            .ok_or_else(|| String::from("sort without accepted source event"))
    }

    fn decl_id(&self, declaration: Declaration) -> Result<usize, String> {
        self.declarations
            .get(&declaration)
            .copied()
            .ok_or_else(|| String::from("declaration without accepted source event"))
    }

    fn definition_id(&self, definition: DefinitionId) -> Result<usize, String> {
        self.definitions
            .get(&definition)
            .copied()
            .ok_or_else(|| String::from("definition without accepted source event"))
    }

    fn expansions(
        &self,
        source: &axiom_smt::elaboration::ElaboratedTerm,
    ) -> Result<String, String> {
        source
            .expansions
            .iter()
            .map(|expansion| {
                self.definition_id(expansion.definition.id)
                    .map(|id| id.to_string())
            })
            .collect::<Result<Vec<_>, _>>()
            .map(|ids| ids.join(","))
    }

    pub(crate) fn finish(self) -> String {
        let mut lines = vec![
            String::from("axiom-smt-cli-capture\t1"),
            format!("input\t{}", hex(&self.bytes)),
        ];
        lines.extend(self.events);
        lines.extend(self.queries);
        lines.push(format!(
            "end\t{}\t{}",
            if self.complete {
                "complete"
            } else {
                "incomplete"
            },
            self.check_count
        ));
        lines.join("\n") + "\n"
    }

    pub(crate) fn complete(&self) -> bool {
        self.complete
    }

    pub(crate) fn require_check(&mut self) {
        if self.check_count == 0 {
            self.gap("missing-capture", "no check snapshot was captured");
        }
    }
}

struct Dag<'a> {
    snapshot: &'a QuerySnapshot,
    sorts: &'a HashMap<Sort, usize>,
    declarations: &'a HashMap<Declaration, usize>,
    indices: HashMap<Term, usize>,
    rows: Vec<String>,
}

impl<'a> Dag<'a> {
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
        let mut pending = vec![(term, false)];
        while let Some((current, ready)) = pending.pop() {
            if self.indices.contains_key(&current) {
                continue;
            }
            let view = self
                .snapshot
                .term(current)
                .ok_or_else(|| String::from("missing captured term support"))?;
            if !ready {
                pending.push((current, true));
                pending.extend(view.arguments.iter().rev().map(|&child| (child, false)));
                continue;
            }
            let children = view
                .arguments
                .iter()
                .map(|child| {
                    self.indices
                        .get(child)
                        .map(usize::to_string)
                        .ok_or_else(|| String::from("missing captured child support"))
                })
                .collect::<Result<Vec<_>, _>>()?
                .join(",");
            let operator = match view.operator {
                Operator::BitVector(_) => {
                    return Err(String::from("unsupported bit-vector capture"))
                }
                Operator::BoolConst(value) => format!("bool:{}", u8::from(value)),
                Operator::Apply(declaration) => format!(
                    "apply:{}",
                    self.declarations
                        .get(&declaration)
                        .ok_or_else(|| String::from("term references unregistered declaration"))?
                ),
                Operator::Equal => String::from("equal"),
                Operator::Distinct => String::from("distinct"),
                Operator::Not => String::from("not"),
                Operator::And => String::from("and"),
                Operator::Or => String::from("or"),
                Operator::Implies => String::from("implies"),
                Operator::Xor => String::from("xor"),
                Operator::Ite => String::from("ite"),
            };
            let sort = self
                .sorts
                .get(&view.sort)
                .ok_or_else(|| String::from("term references unregistered sort"))?;
            let index = self.rows.len();
            self.rows.push(format!("{operator}\t{sort}\t{children}"));
            self.indices.insert(current, index);
        }
        self.indices
            .get(&term)
            .copied()
            .ok_or_else(|| String::from("missing captured term support"))
    }
}

fn option_hex(text: Option<&str>) -> String {
    text.map_or(String::from("-"), |text| hex(text.as_bytes()))
}

fn command_error_tag(kind: &CommandErrorKind) -> String {
    match kind {
        CommandErrorKind::DepthExceeded { .. } => "depth-exceeded".into(),
        CommandErrorKind::Malformed => "malformed".into(),
        CommandErrorKind::InvalidSymbol => "invalid-symbol".into(),
        CommandErrorKind::InvalidSort => "invalid-sort".into(),
        CommandErrorKind::InvalidNumeral => "invalid-numeral".into(),
        CommandErrorKind::InvalidValue => "invalid-value".into(),
        CommandErrorKind::UnsupportedCommand(_) => "unsupported-command".into(),
        CommandErrorKind::UnsupportedLogic(_) => "unsupported-logic".into(),
        CommandErrorKind::UnsupportedSortArity(_) => "unsupported-sort-arity".into(),
        CommandErrorKind::UnsupportedOption(_) => "unsupported-option".into(),
        CommandErrorKind::UnsupportedInfo(_) => "unsupported-info".into(),
        CommandErrorKind::DuplicateName(_) => "duplicate-name".into(),
        CommandErrorKind::Session(error) => format!("session.{}", session_error_tag(error)),
        CommandErrorKind::NamedCore(_) => "unsupported-array-core".into(),
        CommandErrorKind::Elaborate(error) => {
            format!("elaborate.{}", elaborate_error_tag(&error.kind))
        }
        CommandErrorKind::Definition(error) => {
            format!("definition.{}", definition_error_tag(&error.kind))
        }
    }
}

fn elaborate_error_tag(kind: &ElaborateErrorKind) -> String {
    match kind {
        ElaborateErrorKind::BitVector(_) => "bit-vector".into(),
        ElaborateErrorKind::EmptyApplication => "empty-application".into(),
        ElaborateErrorKind::NonSymbolHead => "non-symbol-head".into(),
        ElaborateErrorKind::Unsupported(term) => {
            format!("unsupported.{}", unsupported_term_tag(*term))
        }
        ElaborateErrorKind::UnknownSymbol(_) => "unknown-symbol".into(),
        ElaborateErrorKind::Arity { .. } => "arity".into(),
        ElaborateErrorKind::MalformedLet => "malformed-let".into(),
        ElaborateErrorKind::MalformedNamedAssertion => "malformed-named-assertion".into(),
        ElaborateErrorKind::MalformedQuantifier => "malformed-quantifier".into(),
        ElaborateErrorKind::MalformedAnnotation => "malformed-annotation".into(),
        ElaborateErrorKind::DuplicateBinder(_) => "duplicate-binder".into(),
        ElaborateErrorKind::CoreSymbolBinder(_) => "core-symbol-binder".into(),
        ElaborateErrorKind::BoundSymbolApplication(_) => "bound-symbol-application".into(),
        ElaborateErrorKind::Session(error) => format!("session.{}", session_error_tag(error)),
        ElaborateErrorKind::DepthExceeded { .. } => "depth-exceeded".into(),
        ElaborateErrorKind::SortMismatch { .. } => "sort-mismatch".into(),
        ElaborateErrorKind::ExpansionDepthExceeded { .. } => "expansion-depth-exceeded".into(),
        ElaborateErrorKind::ExpansionNodeLimitExceeded { .. } => {
            "expansion-node-limit-exceeded".into()
        }
        ElaborateErrorKind::ResourceLimit(_) => "resource-limit".into(),
    }
}

fn definition_error_tag(kind: &DefinitionErrorKind) -> String {
    match kind {
        DefinitionErrorKind::MalformedCommand => "malformed-command".into(),
        DefinitionErrorKind::MalformedParameter => "malformed-parameter".into(),
        DefinitionErrorKind::DuplicateParameter(_) => "duplicate-parameter".into(),
        DefinitionErrorKind::InvalidName(_) => "invalid-name".into(),
        DefinitionErrorKind::CoreSymbolBinder(_) => "core-symbol-binder".into(),
        DefinitionErrorKind::BoundSymbolApplication(_) => "bound-symbol-application".into(),
        DefinitionErrorKind::UnknownSymbol(_) => "unknown-symbol".into(),
        DefinitionErrorKind::UnknownSort(_) => "unknown-sort".into(),
        DefinitionErrorKind::RecursiveDefinition(_) => "recursive-definition".into(),
        DefinitionErrorKind::UnsupportedCommand(_) => "unsupported-command".into(),
        DefinitionErrorKind::UnsupportedTerm(_) => "unsupported-term".into(),
        DefinitionErrorKind::Arity { .. } => "arity".into(),
        DefinitionErrorKind::SortMismatch { .. } => "sort-mismatch".into(),
        DefinitionErrorKind::Session(error) => format!("session.{}", session_error_tag(error)),
        DefinitionErrorKind::DepthExceeded { .. } => "depth-exceeded".into(),
    }
}

fn session_error_tag(kind: &SessionError) -> String {
    match kind {
        SessionError::Term(error) => format!("term.{}", term_error_tag(error)),
        SessionError::DuplicateSort(_) => "duplicate-sort".into(),
        SessionError::DuplicateDeclaration(_) => "duplicate-declaration".into(),
        SessionError::RetiredDefinition => "retired-definition".into(),
        SessionError::UnknownDefinition => "unknown-definition".into(),
        SessionError::DefinitionIdentityExhausted => "definition-identity-exhausted".into(),
        SessionError::StaleDefinitionPreparation => "stale-definition-preparation".into(),
        SessionError::UnknownSort(_) => "unknown-sort".into(),
        SessionError::UnknownDeclaration(_) => "unknown-declaration".into(),
        SessionError::RetiredSort => "retired-sort".into(),
        SessionError::RetiredDeclaration => "retired-declaration".into(),
        SessionError::NonBooleanAssertion { .. } => "non-boolean-assertion".into(),
        SessionError::ScopeUnderflow { .. } => "scope-underflow".into(),
        SessionError::ScopeOverflow => "scope-overflow".into(),
        SessionError::AssertionIdentityExhausted => "assertion-identity-exhausted".into(),
        SessionError::UnsupportedGlobalDeclarations => "unsupported-global-declarations".into(),
        SessionError::ProofsUnavailable => "proofs-unavailable".into(),
        SessionError::UnsupportedProofLogic(_) => "unsupported-proof-logic".into(),
        SessionError::ArrayReductionUnavailable => "array-reduction-unavailable".into(),
        SessionError::ArrayLogicRequired => "array-logic-required".into(),
        SessionError::NotArraySort(_) => "not-array-sort".into(),
        SessionError::UnsupportedArrayUnsatCores => "array-unsat-cores-unavailable".into(),
        SessionError::InvalidAssumption(_) => "invalid-assumption".into(),
        SessionError::InternalCapture(error) => {
            format!("internal-capture.{}", term_error_tag(error))
        }
        SessionError::InvalidElaboratedTerm => "invalid-elaborated-term".into(),
        SessionError::InvalidTextualAssumption => "invalid-textual-assumption".into(),
        SessionError::ForeignQuery => "foreign-query".into(),
        SessionError::StaleQuery => "stale-query".into(),
        SessionError::QueryGenerationExhausted => "query-generation-exhausted".into(),
        SessionError::QuantifierOutsideLogic(_) => "quantifier-outside-logic".into(),
        SessionError::OpenAssertion => "open-assertion".into(),
        SessionError::UnsupportedModelQuery => "unsupported-model-query".into(),
    }
}

fn term_error_tag(kind: &TermError) -> &'static str {
    match kind {
        TermError::InvalidBitVector => "invalid-bit-vector",
        TermError::ForeignContext => "foreign-context",
        TermError::StaleHandle => "stale-handle",
        TermError::UnknownHandle(_) => "unknown-handle",
        TermError::IdentityExhausted(_) => "identity-exhausted",
        TermError::Arity { .. } => "arity",
        TermError::SortMismatch { .. } => "sort-mismatch",
    }
}

fn unsupported_term_tag(kind: UnsupportedTerm) -> &'static str {
    match kind {
        UnsupportedTerm::Let => "let",
        UnsupportedTerm::Definition => "definition",
        UnsupportedTerm::Annotation => "annotation",
        UnsupportedTerm::IndexedIdentifier => "indexed-identifier",
        UnsupportedTerm::QualifiedIdentifier => "qualified-identifier",
        UnsupportedTerm::Quantifier => "quantifier",
        UnsupportedTerm::Binder => "binder",
        UnsupportedTerm::Literal => "literal",
        UnsupportedTerm::Keyword => "keyword",
        UnsupportedTerm::ReservedWord => "reserved-word",
    }
}

fn reader_error_tag(kind: ReadErrorKind) -> &'static str {
    match kind {
        ReadErrorKind::InvalidEncoding => "invalid-encoding",
        ReadErrorKind::InvalidCharacter => "invalid-character",
        ReadErrorKind::InvalidSymbol => "invalid-symbol",
        ReadErrorKind::InvalidKeyword => "invalid-keyword",
        ReadErrorKind::InvalidNumeral => "invalid-numeral",
        ReadErrorKind::InvalidDecimal => "invalid-decimal",
        ReadErrorKind::InvalidBinary => "invalid-binary",
        ReadErrorKind::InvalidHexadecimal => "invalid-hexadecimal",
        ReadErrorKind::UnterminatedString => "unterminated-string",
        ReadErrorKind::UnterminatedQuotedSymbol => "unterminated-quoted-symbol",
        ReadErrorKind::UnterminatedList => "unterminated-list",
        ReadErrorKind::UnexpectedCloseParen => "unexpected-close-paren",
        ReadErrorKind::FeedAfterEnd => "feed-after-end",
    }
}

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut output = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        output.push(char::from(DIGITS[usize::from(byte >> 4)]));
        output.push(char::from(DIGITS[usize::from(byte & 15)]));
    }
    output
}
