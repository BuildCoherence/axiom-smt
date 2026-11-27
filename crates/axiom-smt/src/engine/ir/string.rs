use std::ops::Range;
use std::sync::Arc;

use crate::exact::ExactInteger;
use crate::term::Sort;

use super::{FxHashMap, IrArena, IrError, IrId, IrKind};

pub(crate) use crate::regular_language::MAX_STRING_CODE_POINT;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct StringValueId(u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct RegexIndexId(u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum StringRegLanKind {
    Literal(StringValueId),
    ToRegLan,
    RegLanNone,
    Power(RegexIndexId),
    Loop {
        lower: RegexIndexId,
        upper: RegexIndexId,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringSyntaxSort {
    String,
    RegLan,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SyntaxContext {
    owner: u64,
    generation: u64,
}

impl SyntaxContext {
    pub(crate) fn new(owner: u64, generation: u64) -> Self {
        Self { owner, generation }
    }

    pub(crate) fn owner(self) -> u64 {
        self.owner
    }

    pub(crate) fn generation(self) -> u64 {
        self.generation
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct IrSyntaxId {
    epoch: u64,
    index: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StringSyntaxFragment {
    pub(crate) kind: StringSyntaxFragmentKind,
    pub(crate) span: Range<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum StringSyntaxFragmentKind {
    DirectAscii,
    DoubledQuote,
    UnicodeFixed(u32),
    UnicodeBraced(u32),
    CharacterHex(u32),
    Index(Arc<ExactInteger>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PreparedStringId(u32);

enum PreparedStringKind {
    Literal(Arc<[u32]>),
    ToRegLan(PreparedStringId),
    RegLanNone,
    Power {
        index: Arc<ExactInteger>,
        argument: PreparedStringId,
    },
    Loop {
        lower: Arc<ExactInteger>,
        upper: Arc<ExactInteger>,
        argument: PreparedStringId,
    },
}

struct PreparedStringNode {
    kind: PreparedStringKind,
    sort: StringSyntaxSort,
    span: Range<usize>,
    fragments: Box<[StringSyntaxFragment]>,
}

pub(crate) struct StringSyntaxBatch {
    context: SyntaxContext,
    source_name: Arc<str>,
    source_text: Arc<str>,
    nodes: Vec<PreparedStringNode>,
}

impl StringSyntaxBatch {
    pub(crate) fn new(
        context: SyntaxContext,
        source_name: Arc<str>,
        source_text: Arc<str>,
    ) -> Self {
        Self {
            context,
            source_name,
            source_text,
            nodes: Vec::new(),
        }
    }

    pub(crate) fn context(&self) -> SyntaxContext {
        self.context
    }

    pub(crate) fn source_text(&self) -> &str {
        &self.source_text
    }

    pub(crate) fn push_literal(
        &mut self,
        value: Arc<[u32]>,
        span: Range<usize>,
        fragments: Vec<StringSyntaxFragment>,
    ) -> PreparedStringId {
        self.push(
            PreparedStringKind::Literal(value),
            StringSyntaxSort::String,
            span,
            fragments,
        )
    }

    pub(crate) fn push_to_reglan(
        &mut self,
        argument: PreparedStringId,
        span: Range<usize>,
    ) -> PreparedStringId {
        self.push(
            PreparedStringKind::ToRegLan(argument),
            StringSyntaxSort::RegLan,
            span,
            Vec::new(),
        )
    }

    pub(crate) fn push_reglan_none(&mut self, span: Range<usize>) -> PreparedStringId {
        self.push(
            PreparedStringKind::RegLanNone,
            StringSyntaxSort::RegLan,
            span,
            Vec::new(),
        )
    }

    pub(crate) fn push_power(
        &mut self,
        index: Arc<ExactInteger>,
        argument: PreparedStringId,
        span: Range<usize>,
        fragment: StringSyntaxFragment,
    ) -> PreparedStringId {
        self.push(
            PreparedStringKind::Power { index, argument },
            StringSyntaxSort::RegLan,
            span,
            vec![fragment],
        )
    }

    pub(crate) fn push_loop(
        &mut self,
        lower: Arc<ExactInteger>,
        upper: Arc<ExactInteger>,
        argument: PreparedStringId,
        span: Range<usize>,
        fragments: [StringSyntaxFragment; 2],
    ) -> PreparedStringId {
        self.push(
            PreparedStringKind::Loop {
                lower,
                upper,
                argument,
            },
            StringSyntaxSort::RegLan,
            span,
            Vec::from(fragments),
        )
    }

    fn push(
        &mut self,
        kind: PreparedStringKind,
        sort: StringSyntaxSort,
        span: Range<usize>,
        fragments: Vec<StringSyntaxFragment>,
    ) -> PreparedStringId {
        let index = u32::try_from(self.nodes.len()).expect("batch identity preflighted at commit");
        self.nodes.push(PreparedStringNode {
            kind,
            sort,
            span,
            fragments: fragments.into_boxed_slice(),
        });
        PreparedStringId(index)
    }
}

pub(crate) fn parse_regex_index(text: &str) -> Option<Arc<ExactInteger>> {
    let bytes = text.as_bytes();
    let valid = !bytes.is_empty()
        && bytes.iter().all(u8::is_ascii_digit)
        && (bytes.len() == 1 || bytes[0] != b'0');
    valid
        .then(|| ExactInteger::parse(text).ok().map(Arc::new))
        .flatten()
}

struct IrSyntaxRecord {
    term: IrId,
    context: SyntaxContext,
    source_name: Arc<str>,
    source_text: Arc<str>,
    span: Range<usize>,
    fragments: Box<[StringSyntaxFragment]>,
}

#[derive(Default)]
pub(super) struct StringStore {
    sorts: Option<(Sort, Sort)>,
    values: Vec<Arc<[u32]>>,
    value_ids: FxHashMap<Arc<[u32]>, StringValueId>,
    indices: Vec<Arc<ExactInteger>>,
    index_ids: FxHashMap<Arc<ExactInteger>, RegexIndexId>,
    syntax: Vec<IrSyntaxRecord>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct StringSyntaxCommit {
    pub(crate) root: IrId,
    pub(crate) root_syntax: IrSyntaxId,
    pub(crate) occurrences: Box<[IrSyntaxId]>,
}

#[derive(Clone, Debug)]
pub(crate) struct StringSyntaxSnapshot {
    pub(crate) term: IrId,
    pub(crate) context: SyntaxContext,
    pub(crate) source_name: Arc<str>,
    pub(crate) source_text: Arc<str>,
    pub(crate) span: Range<usize>,
    pub(crate) fragments: Box<[StringSyntaxFragment]>,
    pub(crate) kind: StringRegLanKind,
    pub(crate) sort: Sort,
    pub(crate) arguments: Box<[IrId]>,
    pub(crate) value: Option<Arc<[u32]>>,
    pub(crate) indices: Box<[Arc<ExactInteger>]>,
}

impl StringSyntaxSnapshot {
    pub(crate) fn reconstruction(&self) -> &str {
        self.source_text
            .get(self.span.clone())
            .expect("validated syntax span")
    }
}

impl IrArena {
    pub(crate) fn preflight_string_syntax(
        &mut self,
        batch: &StringSyntaxBatch,
        sorts: (Sort, Sort),
    ) -> Result<(), IrError> {
        if batch.nodes.is_empty()
            || sorts.0 == sorts.1
            || sorts.0 == self.boolean
            || sorts.1 == self.boolean
        {
            return Err(IrError::InvalidStringSyntax);
        }
        if self
            .strings
            .sorts
            .is_some_and(|registered| registered != sorts)
        {
            return Err(IrError::StringSortRegistrationMismatch);
        }
        for (position, node) in batch.nodes.iter().enumerate() {
            if batch.source_text.get(node.span.clone()).is_none() {
                return Err(IrError::InvalidStringSyntax);
            }
            for fragment in &node.fragments {
                if fragment.span.start < node.span.start
                    || fragment.span.end > node.span.end
                    || batch.source_text.get(fragment.span.clone()).is_none()
                {
                    return Err(IrError::InvalidStringSyntax);
                }
                match &fragment.kind {
                    StringSyntaxFragmentKind::UnicodeFixed(value)
                    | StringSyntaxFragmentKind::UnicodeBraced(value)
                    | StringSyntaxFragmentKind::CharacterHex(value)
                        if *value > MAX_STRING_CODE_POINT =>
                    {
                        return Err(IrError::InvalidCodePoint(*value));
                    }
                    StringSyntaxFragmentKind::Index(value) if value.is_negative() => {
                        return Err(IrError::InvalidStringSyntax);
                    }
                    _ => {}
                }
            }
            let child_sort = |id: PreparedStringId| {
                ((id.0 as usize) < position)
                    .then(|| batch.nodes[id.0 as usize].sort)
                    .ok_or(IrError::InvalidStringSyntax)
            };
            let valid = match &node.kind {
                PreparedStringKind::Literal(value) => {
                    node.sort == StringSyntaxSort::String
                        && value.iter().all(|value| *value <= MAX_STRING_CODE_POINT)
                }
                PreparedStringKind::ToRegLan(argument) => {
                    node.sort == StringSyntaxSort::RegLan
                        && child_sort(*argument)? == StringSyntaxSort::String
                }
                PreparedStringKind::RegLanNone => node.sort == StringSyntaxSort::RegLan,
                PreparedStringKind::Power { index, argument } => {
                    node.sort == StringSyntaxSort::RegLan
                        && !index.is_negative()
                        && child_sort(*argument)? == StringSyntaxSort::RegLan
                }
                PreparedStringKind::Loop {
                    lower,
                    upper,
                    argument,
                } => {
                    node.sort == StringSyntaxSort::RegLan
                        && !lower.is_negative()
                        && !upper.is_negative()
                        && child_sort(*argument)? == StringSyntaxSort::RegLan
                }
            };
            if !valid {
                return Err(IrError::InvalidStringSyntax);
            }
        }
        let new_nodes = self
            .nodes
            .len()
            .checked_add(batch.nodes.len())
            .ok_or(IrError::IdExhausted)?;
        let new_arguments = self
            .arguments
            .len()
            .checked_add(batch.nodes.len())
            .ok_or(IrError::IdExhausted)?;
        let new_syntax = self
            .strings
            .syntax
            .len()
            .checked_add(batch.nodes.len())
            .ok_or(IrError::IdExhausted)?;
        if new_nodes > u32::MAX as usize
            || new_arguments > u32::MAX as usize
            || new_syntax > u32::MAX as usize
            || self
                .strings
                .values
                .len()
                .checked_add(batch.nodes.len())
                .is_none_or(|length| length > u32::MAX as usize)
            || self
                .strings
                .indices
                .len()
                .checked_add(batch.nodes.len().saturating_mul(2))
                .is_none_or(|length| length > u32::MAX as usize)
        {
            return Err(IrError::IdExhausted);
        }
        self.nodes.reserve(batch.nodes.len());
        self.arguments.reserve(batch.nodes.len());
        self.interned.reserve(batch.nodes.len());
        self.strings.values.reserve(batch.nodes.len());
        self.strings.value_ids.reserve(batch.nodes.len());
        self.strings
            .indices
            .reserve(batch.nodes.len().saturating_mul(2));
        self.strings
            .index_ids
            .reserve(batch.nodes.len().saturating_mul(2));
        self.strings.syntax.reserve(batch.nodes.len());
        Ok(())
    }

    pub(crate) fn commit_string_syntax(
        &mut self,
        batch: StringSyntaxBatch,
        sorts: (Sort, Sort),
    ) -> StringSyntaxCommit {
        self.strings.sorts.get_or_insert(sorts);
        let mut terms = Vec::with_capacity(batch.nodes.len());
        let mut occurrences = Vec::with_capacity(batch.nodes.len());
        for node in batch.nodes {
            let (kind, arguments) = match node.kind {
                PreparedStringKind::Literal(value) => {
                    let value = self.intern_string_value(value);
                    (StringRegLanKind::Literal(value), None)
                }
                PreparedStringKind::ToRegLan(argument) => {
                    (StringRegLanKind::ToRegLan, Some(terms[argument.0 as usize]))
                }
                PreparedStringKind::RegLanNone => (StringRegLanKind::RegLanNone, None),
                PreparedStringKind::Power { index, argument } => {
                    let index = self.intern_regex_index(index);
                    (
                        StringRegLanKind::Power(index),
                        Some(terms[argument.0 as usize]),
                    )
                }
                PreparedStringKind::Loop {
                    lower,
                    upper,
                    argument,
                } => {
                    let lower = self.intern_regex_index(lower);
                    let upper = self.intern_regex_index(upper);
                    (
                        StringRegLanKind::Loop { lower, upper },
                        Some(terms[argument.0 as usize]),
                    )
                }
            };
            let sort = match node.sort {
                StringSyntaxSort::String => sorts.0,
                StringSyntaxSort::RegLan => sorts.1,
            };
            let term = match arguments {
                Some(argument) => self
                    .intern(IrKind::StringRegLan(kind), sort, &[argument], &[])
                    .expect("string syntax batch was preflighted"),
                None => self
                    .intern(IrKind::StringRegLan(kind), sort, &[], &[])
                    .expect("string syntax batch was preflighted"),
            };
            let index = u32::try_from(self.strings.syntax.len())
                .expect("string syntax identity was preflighted");
            self.strings.syntax.push(IrSyntaxRecord {
                term,
                context: batch.context,
                source_name: Arc::clone(&batch.source_name),
                source_text: Arc::clone(&batch.source_text),
                span: node.span,
                fragments: node.fragments,
            });
            terms.push(term);
            occurrences.push(IrSyntaxId {
                epoch: self.epoch,
                index,
            });
        }
        StringSyntaxCommit {
            root: *terms.last().expect("nonempty preflighted batch"),
            root_syntax: *occurrences.last().expect("nonempty preflighted batch"),
            occurrences: occurrences.into_boxed_slice(),
        }
    }

    pub(crate) fn string_syntax_snapshot(
        &self,
        id: IrSyntaxId,
    ) -> Result<StringSyntaxSnapshot, IrError> {
        if id.epoch != self.epoch {
            return Err(IrError::ForeignEpoch);
        }
        let record = self
            .strings
            .syntax
            .get(id.index as usize)
            .ok_or(IrError::UnknownId)?;
        let view = self.view(record.term)?;
        let (value, indices): (Option<_>, Box<[_]>) = match view.kind {
            IrKind::StringRegLan(StringRegLanKind::Literal(id)) => (
                Some(Arc::clone(
                    self.strings
                        .values
                        .get(id.0 as usize)
                        .ok_or(IrError::UnknownId)?,
                )),
                Box::new([]),
            ),
            IrKind::StringRegLan(StringRegLanKind::Power(id)) => (
                None,
                Box::new([Arc::clone(
                    self.strings
                        .indices
                        .get(id.0 as usize)
                        .ok_or(IrError::UnknownId)?,
                )]),
            ),
            IrKind::StringRegLan(StringRegLanKind::Loop { lower, upper }) => (
                None,
                Box::new([
                    Arc::clone(
                        self.strings
                            .indices
                            .get(lower.0 as usize)
                            .ok_or(IrError::UnknownId)?,
                    ),
                    Arc::clone(
                        self.strings
                            .indices
                            .get(upper.0 as usize)
                            .ok_or(IrError::UnknownId)?,
                    ),
                ]),
            ),
            IrKind::StringRegLan(StringRegLanKind::ToRegLan | StringRegLanKind::RegLanNone) => {
                (None, Box::new([]))
            }
            _ => return Err(IrError::InvalidStringSyntax),
        };
        Ok(StringSyntaxSnapshot {
            term: record.term,
            context: record.context,
            source_name: Arc::clone(&record.source_name),
            source_text: Arc::clone(&record.source_text),
            span: record.span.clone(),
            fragments: record.fragments.clone(),
            kind: match view.kind {
                IrKind::StringRegLan(kind) => kind,
                _ => return Err(IrError::InvalidStringSyntax),
            },
            sort: view.sort,
            arguments: view.arguments().collect::<Vec<_>>().into_boxed_slice(),
            value,
            indices,
        })
    }

    fn intern_string_value(&mut self, value: Arc<[u32]>) -> StringValueId {
        if let Some(&id) = self.strings.value_ids.get(value.as_ref()) {
            return id;
        }
        let id = StringValueId(
            u32::try_from(self.strings.values.len()).expect("string value identity preflighted"),
        );
        self.strings.values.push(Arc::clone(&value));
        self.strings.value_ids.insert(value, id);
        id
    }

    fn intern_regex_index(&mut self, value: Arc<ExactInteger>) -> RegexIndexId {
        if let Some(&id) = self.strings.index_ids.get(value.as_ref()) {
            return id;
        }
        let id = RegexIndexId(
            u32::try_from(self.strings.indices.len()).expect("regex index identity preflighted"),
        );
        self.strings.indices.push(Arc::clone(&value));
        self.strings.index_ids.insert(value, id);
        id
    }

    #[cfg(test)]
    pub(crate) fn string_syntax_counts(&self) -> (usize, usize, usize, usize) {
        (
            self.nodes.len(),
            self.strings.values.len(),
            self.strings.indices.len(),
            self.strings.syntax.len(),
        )
    }

    #[cfg(test)]
    pub(crate) fn string_sorts(&self) -> Option<(Sort, Sort)> {
        self.strings.sorts
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::Context;

    fn span(source: &str) -> Range<usize> {
        0..source.len()
    }

    fn batch(context: SyntaxContext, source: &str) -> StringSyntaxBatch {
        StringSyntaxBatch::new(context, Arc::from("string-ir.smt2"), Arc::from(source))
    }

    #[test]
    fn string_and_reglan_sorts_never_alias_in_ir() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sorts = context.string_reglan_sorts().unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let syntax_context = SyntaxContext::new(context.identity(), 0);
        let source = "\"x\" re.none";
        let mut prepared = batch(syntax_context, source);
        prepared.push_literal(Arc::from([u32::from(b'x')]), 0..3, Vec::new());
        prepared.push_reglan_none(4..11);
        arena.preflight_string_syntax(&prepared, sorts).unwrap();
        let committed = arena.commit_string_syntax(prepared, sorts);
        let string = arena
            .string_syntax_snapshot(committed.occurrences[0])
            .unwrap();
        let reglan = arena
            .string_syntax_snapshot(committed.occurrences[1])
            .unwrap();

        assert_eq!(string.sort, sorts.0);
        assert_eq!(reglan.sort, sorts.1);
        assert_ne!(string.sort, reglan.sort);
        assert_ne!(string.sort, boolean);
        let counts = (
            arena.len(),
            arena.strings.values.len(),
            arena.strings.indices.len(),
            arena.strings.syntax.len(),
            arena.atom_len(),
        );
        assert_eq!(
            arena.intern_equality_atom(string.term, reglan.term),
            Err(IrError::SortMismatch {
                expected: sorts.0,
                actual: sorts.1,
            })
        );
        assert_eq!(
            (
                arena.len(),
                arena.strings.values.len(),
                arena.strings.indices.len(),
                arena.strings.syntax.len(),
                arena.atom_len(),
            ),
            counts
        );

        let mut invalid = batch(syntax_context, source);
        let wrong = invalid.push_reglan_none(4..11);
        invalid.push_to_reglan(wrong, span(source));
        assert_eq!(
            arena.preflight_string_syntax(&invalid, sorts),
            Err(IrError::InvalidStringSyntax)
        );
        assert_eq!(
            (
                arena.len(),
                arena.strings.values.len(),
                arena.strings.indices.len(),
                arena.strings.syntax.len(),
                arena.atom_len(),
            ),
            counts
        );
    }

    #[test]
    fn indexed_reglan_parameters_are_exact_and_reverse_loop_bounds_are_valid() {
        let mut context = Context::new();
        let sorts = context.string_reglan_sorts().unwrap();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let syntax_context = SyntaxContext::new(context.identity(), 7);
        let source = "indexed";
        let mut prepared = batch(syntax_context, source);
        let none = prepared.push_reglan_none(span(source));
        let zero = parse_regex_index("0").unwrap();
        let huge = parse_regex_index("18446744073709551616").unwrap();
        let three = parse_regex_index("3").unwrap();
        let two = parse_regex_index("2").unwrap();
        let zero_power = prepared.push_power(
            Arc::clone(&zero),
            none,
            span(source),
            StringSyntaxFragment {
                kind: StringSyntaxFragmentKind::Index(zero),
                span: span(source),
            },
        );
        let huge_power = prepared.push_power(
            Arc::clone(&huge),
            none,
            span(source),
            StringSyntaxFragment {
                kind: StringSyntaxFragmentKind::Index(huge),
                span: span(source),
            },
        );
        let reverse = prepared.push_loop(
            Arc::clone(&three),
            Arc::clone(&two),
            none,
            span(source),
            [
                StringSyntaxFragment {
                    kind: StringSyntaxFragmentKind::Index(three),
                    span: span(source),
                },
                StringSyntaxFragment {
                    kind: StringSyntaxFragmentKind::Index(two),
                    span: span(source),
                },
            ],
        );
        arena.preflight_string_syntax(&prepared, sorts).unwrap();
        let committed = arena.commit_string_syntax(prepared, sorts);
        let zero = arena
            .string_syntax_snapshot(committed.occurrences[zero_power.0 as usize])
            .unwrap();
        let huge = arena
            .string_syntax_snapshot(committed.occurrences[huge_power.0 as usize])
            .unwrap();
        let reverse = arena
            .string_syntax_snapshot(committed.occurrences[reverse.0 as usize])
            .unwrap();

        assert_eq!(zero.indices[0].to_string(), "0");
        assert_eq!(huge.indices[0].to_string(), "18446744073709551616");
        assert_eq!(
            reverse
                .indices
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>(),
            ["3", "2"]
        );
        assert_eq!(zero.sort, sorts.1);
        assert_eq!(huge.sort, sorts.1);
        assert_eq!(reverse.sort, sorts.1);
        assert_eq!(zero.arguments.len(), 1);
        assert_eq!(huge.arguments.len(), 1);
        assert_eq!(reverse.arguments.len(), 1);
        assert!(matches!(zero.kind, StringRegLanKind::Power(_)));
        assert!(matches!(huge.kind, StringRegLanKind::Power(_)));
        assert!(matches!(reverse.kind, StringRegLanKind::Loop { .. }));
    }
}
