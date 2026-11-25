use std::ops::Range;
use std::sync::Arc;

use crate::engine::ir::{
    parse_regex_index, PreparedStringId, StringSyntaxBatch, StringSyntaxCommit,
    StringSyntaxFragment, StringSyntaxFragmentKind, SyntaxContext, MAX_STRING_CODE_POINT,
};
use crate::reader::{Node, NodeKind, SourceSpan, TokenKind, TokenRef};
use crate::session::{InternalStringSyntaxError, Session};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum InternalSyntaxSort {
    Boolean,
    String,
    RegLan,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringSyntaxErrorKind {
    Unsupported,
    InvalidSource,
    InvalidStringCharacter,
    InvalidCharacterLiteral,
    InvalidIndex,
    IndexCount {
        expected: usize,
        actual: usize,
    },
    Arity {
        expected: usize,
        actual: usize,
    },
    SortMismatch {
        expected: InternalSyntaxSort,
        actual: InternalSyntaxSort,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StringSyntaxError {
    pub(crate) span: SourceSpan,
    pub(crate) kind: StringSyntaxErrorKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum InternalStringElaborationError {
    Syntax(StringSyntaxError),
    Commit(InternalStringSyntaxError),
}

enum PreparedTerm {
    Stored {
        id: PreparedStringId,
        sort: InternalSyntaxSort,
    },
    Boolean,
}

impl PreparedTerm {
    fn sort(&self) -> InternalSyntaxSort {
        match self {
            Self::Stored { sort, .. } => *sort,
            Self::Boolean => InternalSyntaxSort::Boolean,
        }
    }

    fn stored(self) -> Option<PreparedStringId> {
        match self {
            Self::Stored { id, .. } => Some(id),
            Self::Boolean => None,
        }
    }
}

enum Finish<'a> {
    ToRegLan {
        form: Node<'a>,
        operand: Node<'a>,
    },
    Power {
        form: Node<'a>,
        operand: Node<'a>,
        index: Arc<crate::exact::ExactInteger>,
        fragment: StringSyntaxFragment,
    },
    Loop {
        form: Node<'a>,
        operand: Node<'a>,
        lower: Arc<crate::exact::ExactInteger>,
        upper: Arc<crate::exact::ExactInteger>,
        fragments: [StringSyntaxFragment; 2],
    },
}

enum Step<'a> {
    Visit(Node<'a>),
    Finish(Finish<'a>),
}

enum Classified<'a> {
    Literal {
        value: Arc<[u32]>,
        fragments: Vec<StringSyntaxFragment>,
    },
    Character {
        value: u32,
        fragment: StringSyntaxFragment,
    },
    RegLanNone,
    Boolean,
    Unary {
        operand: Node<'a>,
        finish: Finish<'a>,
    },
}

pub(crate) fn prepare(
    root: Node<'_>,
    context: SyntaxContext,
    source_text: Arc<str>,
) -> Result<StringSyntaxBatch, StringSyntaxError> {
    let root_span = root.span();
    let source_name = Arc::clone(&root_span.source);
    let mut batch = StringSyntaxBatch::new(context, source_name, source_text);
    let mut steps = vec![Step::Visit(root)];
    let mut results = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(form) => match classify(form, batch.source_text(), &root_span.source)? {
                Classified::Literal { value, fragments } => {
                    let id = batch.push_literal(value, range(form), fragments);
                    results.push(PreparedTerm::Stored {
                        id,
                        sort: InternalSyntaxSort::String,
                    });
                }
                Classified::Character { value, fragment } => {
                    let id = batch.push_literal(Arc::from([value]), range(form), vec![fragment]);
                    results.push(PreparedTerm::Stored {
                        id,
                        sort: InternalSyntaxSort::String,
                    });
                }
                Classified::RegLanNone => {
                    let id = batch.push_reglan_none(range(form));
                    results.push(PreparedTerm::Stored {
                        id,
                        sort: InternalSyntaxSort::RegLan,
                    });
                }
                Classified::Boolean => results.push(PreparedTerm::Boolean),
                Classified::Unary { operand, finish } => {
                    steps.push(Step::Finish(finish));
                    steps.push(Step::Visit(operand));
                }
            },
            Step::Finish(finish) => {
                let operand = results.pop().expect("one result per visited operand");
                let (expected, form, operand_form) = match &finish {
                    Finish::ToRegLan { form, operand } => {
                        (InternalSyntaxSort::String, *form, *operand)
                    }
                    Finish::Power { form, operand, .. } | Finish::Loop { form, operand, .. } => {
                        (InternalSyntaxSort::RegLan, *form, *operand)
                    }
                };
                if operand.sort() != expected {
                    return Err(error(
                        operand_form,
                        StringSyntaxErrorKind::SortMismatch {
                            expected,
                            actual: operand.sort(),
                        },
                    ));
                }
                let argument = operand
                    .stored()
                    .expect("Boolean cannot satisfy a String or RegLan operand");
                let id = match finish {
                    Finish::ToRegLan { .. } => batch.push_to_reglan(argument, range(form)),
                    Finish::Power {
                        index, fragment, ..
                    } => batch.push_power(index, argument, range(form), fragment),
                    Finish::Loop {
                        lower,
                        upper,
                        fragments,
                        ..
                    } => batch.push_loop(lower, upper, argument, range(form), fragments),
                };
                results.push(PreparedTerm::Stored {
                    id,
                    sort: InternalSyntaxSort::RegLan,
                });
            }
        }
    }
    let result = results.pop().expect("root result");
    if !results.is_empty() || result.stored().is_none() {
        return Err(error(root, StringSyntaxErrorKind::Unsupported));
    }
    Ok(batch)
}

pub(crate) fn elaborate_internal(
    session: &mut Session,
    root: Node<'_>,
    source_text: Arc<str>,
) -> Result<StringSyntaxCommit, InternalStringElaborationError> {
    let context = SyntaxContext::new(session.identity(), session.query_generation());
    let batch =
        prepare(root, context, source_text).map_err(InternalStringElaborationError::Syntax)?;
    session
        .commit_internal_string_syntax(batch)
        .map_err(InternalStringElaborationError::Commit)
}

fn classify<'a>(
    form: Node<'a>,
    source: &str,
    source_name: &Arc<str>,
) -> Result<Classified<'a>, StringSyntaxError> {
    validate_form(form, source, source_name)?;
    match form.kind() {
        NodeKind::Atom(token) => match (token.kind(), token.text()) {
            (TokenKind::String, _) => {
                let (value, fragments) = decode_string(token, source)?;
                Ok(Classified::Literal { value, fragments })
            }
            (TokenKind::SimpleSymbol, "re.none") => Ok(Classified::RegLanNone),
            (TokenKind::SimpleSymbol, "true" | "false") => Ok(Classified::Boolean),
            _ => Err(error(form, StringSyntaxErrorKind::Unsupported)),
        },
        NodeKind::List(items) => {
            if items.is_empty() {
                return Err(error(form, StringSyntaxErrorKind::Unsupported));
            }
            if atom_text(items.get(0), TokenKind::Reserved) == Some("_") {
                return classify_character(form, source);
            }
            if let NodeKind::List(_) = items.get(0).kind() {
                return classify_indexed_application(form, source);
            }
            let Some(head) = atom_text(items.get(0), TokenKind::SimpleSymbol) else {
                return Err(error(form, StringSyntaxErrorKind::Unsupported));
            };
            if head != "str.to_re" {
                return Err(error(form, StringSyntaxErrorKind::Unsupported));
            }
            if items.len() != 2 {
                return Err(error(
                    form,
                    StringSyntaxErrorKind::Arity {
                        expected: 1,
                        actual: items.len() - 1,
                    },
                ));
            }
            let operand = items.get(1);
            Ok(Classified::Unary {
                operand,
                finish: Finish::ToRegLan { form, operand },
            })
        }
    }
}

fn classify_character<'a>(
    form: Node<'a>,
    source: &str,
) -> Result<Classified<'a>, StringSyntaxError> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!("character form is a list")
    };
    if atom_text(items.get(1.min(items.len() - 1)), TokenKind::SimpleSymbol) != Some("char") {
        return Err(error(form, StringSyntaxErrorKind::Unsupported));
    }
    if items.len() != 3 {
        return Err(error(
            form,
            StringSyntaxErrorKind::Arity {
                expected: 1,
                actual: items.len().saturating_sub(2),
            },
        ));
    }
    let NodeKind::Atom(token) = items.get(2).kind() else {
        return Err(error(
            items.get(2),
            StringSyntaxErrorKind::InvalidCharacterLiteral,
        ));
    };
    let raw = raw_token(token, source)?;
    if token.kind() != TokenKind::Hexadecimal || raw != token.text() {
        return Err(error(
            token.node(),
            StringSyntaxErrorKind::InvalidCharacterLiteral,
        ));
    }
    let Some(digits) = raw.strip_prefix("#x") else {
        return Err(error(
            token.node(),
            StringSyntaxErrorKind::InvalidCharacterLiteral,
        ));
    };
    if !(1..=5).contains(&digits.len()) || !digits.bytes().all(|digit| digit.is_ascii_hexdigit()) {
        return Err(error(
            token.node(),
            StringSyntaxErrorKind::InvalidCharacterLiteral,
        ));
    }
    let value = u32::from_str_radix(digits, 16)
        .ok()
        .filter(|value| *value <= MAX_STRING_CODE_POINT)
        .ok_or_else(|| error(token.node(), StringSyntaxErrorKind::InvalidCharacterLiteral))?;
    Ok(Classified::Character {
        value,
        fragment: StringSyntaxFragment {
            kind: StringSyntaxFragmentKind::CharacterHex(value),
            span: range(token.node()),
        },
    })
}

fn classify_indexed_application<'a>(
    form: Node<'a>,
    source: &str,
) -> Result<Classified<'a>, StringSyntaxError> {
    let NodeKind::List(outer) = form.kind() else {
        unreachable!("indexed application is a list")
    };
    let head = outer.get(0);
    let NodeKind::List(indices) = head.kind() else {
        unreachable!("indexed head is a list")
    };
    if indices.is_empty()
        || atom_text(indices.get(0), TokenKind::Reserved) != Some("_")
        || indices.len() < 2
    {
        return Err(error(head, StringSyntaxErrorKind::Unsupported));
    }
    let Some(operator) = atom_text(indices.get(1), TokenKind::SimpleSymbol) else {
        return Err(error(head, StringSyntaxErrorKind::Unsupported));
    };
    let expected_indices = match operator {
        "re.^" => 1,
        "re.loop" => 2,
        _ => return Err(error(head, StringSyntaxErrorKind::Unsupported)),
    };
    let actual_indices = indices.len() - 2;
    if actual_indices != expected_indices {
        return Err(error(
            head,
            StringSyntaxErrorKind::IndexCount {
                expected: expected_indices,
                actual: actual_indices,
            },
        ));
    }
    if outer.len() != 2 {
        return Err(error(
            form,
            StringSyntaxErrorKind::Arity {
                expected: 1,
                actual: outer.len() - 1,
            },
        ));
    }
    let first = parse_index(indices.get(2), source)?;
    let first_fragment = StringSyntaxFragment {
        kind: StringSyntaxFragmentKind::Index(Arc::clone(&first)),
        span: range(indices.get(2)),
    };
    let operand = outer.get(1);
    if operator == "re.^" {
        return Ok(Classified::Unary {
            operand,
            finish: Finish::Power {
                form,
                operand,
                index: first,
                fragment: first_fragment,
            },
        });
    }
    let second = parse_index(indices.get(3), source)?;
    let second_fragment = StringSyntaxFragment {
        kind: StringSyntaxFragmentKind::Index(Arc::clone(&second)),
        span: range(indices.get(3)),
    };
    Ok(Classified::Unary {
        operand,
        finish: Finish::Loop {
            form,
            operand,
            lower: first,
            upper: second,
            fragments: [first_fragment, second_fragment],
        },
    })
}

fn parse_index(
    form: Node<'_>,
    source: &str,
) -> Result<Arc<crate::exact::ExactInteger>, StringSyntaxError> {
    let NodeKind::Atom(token) = form.kind() else {
        return Err(error(form, StringSyntaxErrorKind::InvalidIndex));
    };
    let raw = raw_token(token, source)?;
    if token.kind() != TokenKind::Numeral || raw != token.text() {
        return Err(error(form, StringSyntaxErrorKind::InvalidIndex));
    }
    parse_regex_index(raw).ok_or_else(|| error(form, StringSyntaxErrorKind::InvalidIndex))
}

/// Decodes a source token under the SMT-LIB string rules, retaining lexical fragments.
pub(crate) fn decode_string(
    token: TokenRef<'_>,
    source: &str,
) -> Result<(Arc<[u32]>, Vec<StringSyntaxFragment>), StringSyntaxError> {
    let raw = raw_token(token, source)?;
    let span = token.span();
    let bytes = raw.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
        return Err(error(token.node(), StringSyntaxErrorKind::InvalidSource));
    }
    let end = bytes.len() - 1;
    let mut values = Vec::new();
    let mut fragments = Vec::new();
    let mut lexical = String::new();
    let mut direct = 1;
    let mut cursor = 1;
    while cursor < end {
        let byte = bytes[cursor];
        if byte == b'"' {
            if bytes.get(cursor + 1) != Some(&b'"') || cursor + 1 >= end {
                return Err(error(token.node(), StringSyntaxErrorKind::InvalidSource));
            }
            push_direct_fragment(&mut fragments, &span, direct, cursor);
            values.push(u32::from(b'"'));
            lexical.push('"');
            fragments.push(StringSyntaxFragment {
                kind: StringSyntaxFragmentKind::DoubledQuote,
                span: absolute(&span, cursor..cursor + 2),
            });
            cursor += 2;
            direct = cursor;
            continue;
        }
        if !byte.is_ascii() || !(b' '..=b'~').contains(&byte) {
            let width = raw[cursor..].chars().next().map_or(1, char::len_utf8);
            return Err(StringSyntaxError {
                span: SourceSpan {
                    source: Arc::clone(&span.source),
                    start: span.start + cursor,
                    end: span.start + cursor + width,
                },
                kind: StringSyntaxErrorKind::InvalidStringCharacter,
            });
        }
        if let Some((length, value, braced)) = unicode_escape(&bytes[cursor..end]) {
            push_direct_fragment(&mut fragments, &span, direct, cursor);
            values.push(value);
            lexical.push_str(&raw[cursor..cursor + length]);
            fragments.push(StringSyntaxFragment {
                kind: if braced {
                    StringSyntaxFragmentKind::UnicodeBraced(value)
                } else {
                    StringSyntaxFragmentKind::UnicodeFixed(value)
                },
                span: absolute(&span, cursor..cursor + length),
            });
            cursor += length;
            direct = cursor;
            continue;
        }
        values.push(u32::from(byte));
        lexical.push(char::from(byte));
        cursor += 1;
    }
    push_direct_fragment(&mut fragments, &span, direct, end);
    if lexical != token.text() {
        return Err(error(token.node(), StringSyntaxErrorKind::InvalidSource));
    }
    Ok((Arc::from(values), fragments))
}

fn unicode_escape(bytes: &[u8]) -> Option<(usize, u32, bool)> {
    if bytes.get(..3) == Some(&[b'\\', b'u', b'{'][..]) {
        let close = bytes.iter().position(|byte| *byte == b'}')?;
        let digits = bytes.get(3..close)?;
        if !(1..=5).contains(&digits.len()) || !digits.iter().all(u8::is_ascii_hexdigit) {
            return None;
        }
        let value = parse_hex(digits)?;
        return (value <= MAX_STRING_CODE_POINT).then_some((close + 1, value, true));
    }
    let digits = bytes.get(2..6)?;
    if bytes.get(..2) != Some(&[b'\\', b'u'][..]) || !digits.iter().all(u8::is_ascii_hexdigit) {
        return None;
    }
    Some((6, parse_hex(digits)?, false))
}

fn parse_hex(digits: &[u8]) -> Option<u32> {
    digits.iter().try_fold(0u32, |value, digit| {
        value
            .checked_mul(16)?
            .checked_add(char::from(*digit).to_digit(16)?)
    })
}

fn push_direct_fragment(
    fragments: &mut Vec<StringSyntaxFragment>,
    span: &SourceSpan,
    start: usize,
    end: usize,
) {
    if start < end {
        fragments.push(StringSyntaxFragment {
            kind: StringSyntaxFragmentKind::DirectAscii,
            span: absolute(span, start..end),
        });
    }
}

fn raw_token<'a>(token: TokenRef<'_>, source: &'a str) -> Result<&'a str, StringSyntaxError> {
    let span = token.span();
    source
        .get(span.start..span.end)
        .ok_or_else(|| error(token.node(), StringSyntaxErrorKind::InvalidSource))
}

fn validate_form(
    form: Node<'_>,
    source: &str,
    source_name: &Arc<str>,
) -> Result<(), StringSyntaxError> {
    let span = form.span();
    if span.source.as_ref() != source_name.as_ref() || source.get(span.start..span.end).is_none() {
        return Err(error(form, StringSyntaxErrorKind::InvalidSource));
    }
    if matches!(form.kind(), NodeKind::List(_)) {
        let raw = &source[span.start..span.end];
        if !raw.starts_with('(') || !raw.ends_with(')') {
            return Err(error(form, StringSyntaxErrorKind::InvalidSource));
        }
    }
    Ok(())
}

fn atom_text(form: Node<'_>, kind: TokenKind) -> Option<&str> {
    let NodeKind::Atom(token) = form.kind() else {
        return None;
    };
    (token.kind() == kind).then(|| token.text())
}

fn range(form: Node<'_>) -> Range<usize> {
    let span = form.span();
    span.start..span.end
}

fn absolute(span: &SourceSpan, relative: Range<usize>) -> Range<usize> {
    span.start + relative.start..span.start + relative.end
}

fn error(form: Node<'_>, kind: StringSyntaxErrorKind) -> StringSyntaxError {
    StringSyntaxError {
        span: form.span(),
        kind,
    }
}

#[cfg(test)]
#[path = "string_syntax_tests.rs"]
mod tests;
