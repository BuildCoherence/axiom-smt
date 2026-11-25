//! Both tables of the two landed kernels, through the independent
//! evaluator: every row of the string reference table and every row of
//! the membership table is built as a one-assertion node table, the
//! expected value is asserted, and the evaluation must be `Valid`;
//! after the expected value is changed by one, the evaluation must be
//! `FalseAssertion` at position zero. The row counts are asserted
//! against the headers.

use crate::certify::string_eval::{
    evaluate, StrEvalResult, StrKind, StrNode, StrPayload, StrSort, StrValue, WorkBudget,
};
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;
use crate::query::CheckLimits;
use crate::regular_language::MAX_STRING_CODE_POINT;

const MY_TABLE: &str = "tests/fixtures/strings/string_reference_vectors.tsv";
const MEMBERSHIP_TABLE: &str = "tests/fixtures/strings/regex_membership_vectors.tsv";

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn unb() -> WorkBudget {
    WorkBudget::unbounded()
}

/// A word built from code points known to be in the alphabet.
fn word(pts: &[u32]) -> crate::certify::strings::Word {
    crate::certify::strings::Word::from(pts)
}

fn word_lit(pts: &[u32]) -> StrNode {
    StrNode::literal(
        StrKind::WordLit,
        StrSort::String,
        StrPayload::Word(word(pts)),
    )
}

// --- the SMT-LIB regular-language syntax, onto this evaluator's table --------

struct Parser<'a> {
    s: &'a str,
    i: usize,
    nodes: Vec<StrNode>,
}

impl<'a> Parser<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            s,
            i: 0,
            nodes: Vec::new(),
        }
    }

    fn peek(&self) -> Option<char> {
        self.s[self.i..].chars().next()
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(' ') | Some('\t') | Some('\n')) {
            self.i += 1;
        }
    }

    fn expect(&mut self, c: char) {
        assert_eq!(
            self.peek(),
            Some(c),
            "expected {c:?} at {} in {:?}",
            self.i,
            self.s
        );
        self.i += 1;
    }

    fn int(&mut self) -> i64 {
        self.ws();
        let start = self.i;
        while self.s[self.i..]
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_digit())
        {
            self.i += 1;
        }
        assert!(self.i > start, "no integer at {start} in {:?}", self.s);
        self.s[start..self.i].parse().expect("a decimal integer")
    }

    fn atom(&mut self) -> String {
        self.ws();
        let start = self.i;
        while matches!(
            self.peek(),
            Some(c) if c != ' ' && c != '\t' && c != '\n' && c != ')' && c != '('
        ) {
            self.i += 1;
        }
        self.s[start..self.i].to_string()
    }

    /// A string literal: a word of code points, `\u{hex}` escaped.
    fn string_word(&mut self) -> Vec<u32> {
        self.ws();
        self.expect('"');
        let mut pts = Vec::new();
        loop {
            match self.peek() {
                None => panic!("unterminated string in {:?}", self.s),
                Some('"') => {
                    self.i += 1;
                    break;
                }
                Some('\\') => {
                    self.i += 1;
                    match self.peek() {
                        Some('"') => {
                            pts.push(0x22);
                            self.i += 1;
                        }
                        Some('\\') => {
                            pts.push(0x5c);
                            self.i += 1;
                        }
                        Some('u') => {
                            self.i += 1;
                            self.expect('{');
                            let start = self.i;
                            if self.peek() == Some('}') {
                                break;
                            }
                            while !matches!(self.peek(), Some('}') | None) {
                                self.i += 1;
                            }
                            let hex = &self.s[start..self.i];
                            pts.push(u32::from_str_radix(hex, 16).expect("a \\u escape"));
                            self.expect('}');
                        }
                        other => panic!("unknown escape {other:?} in {:?}", self.s),
                    }
                }
                Some(c) => {
                    pts.push(c as u32);
                    self.i += c.len_utf8();
                }
            }
        }
        pts
    }

    /// One regular-language node, appended to the table.
    fn node(&mut self) -> u32 {
        self.ws();
        if self.peek() == Some('(') {
            self.i += 1;
            self.ws();
            if self.peek() == Some('(') {
                // An operand-prefixed head: ((_ re.^ n) e) or
                // ((_ re.loop n1 n2) e).
                self.i += 1;
                self.expect('_');
                let op = self.atom();
                if op == "re.^" {
                    let n = self.int();
                    self.expect(')');
                    let child = self.node();
                    self.expect(')');
                    let id = self.nodes.len() as u32;
                    self.nodes.push(StrNode::op_with_payload(
                        StrKind::RePow,
                        StrSort::RegLan,
                        vec![child],
                        StrPayload::RePow(ExactInteger::from(n)),
                    ));
                    return id;
                }
                if op == "re.loop" {
                    let n1 = self.int();
                    let n2 = self.int();
                    self.expect(')');
                    let child = self.node();
                    self.expect(')');
                    let id = self.nodes.len() as u32;
                    self.nodes.push(StrNode::op_with_payload(
                        StrKind::ReLoop,
                        StrSort::RegLan,
                        vec![child],
                        StrPayload::ReLoop(ExactInteger::from(n1), ExactInteger::from(n2)),
                    ));
                    return id;
                }
                panic!("unknown head op {op:?} in {:?}", self.s);
            }
            let op = self.atom();
            let kind = match op.as_str() {
                "str.to_re" => {
                    let w = self.string_word();
                    self.expect(')');
                    let id = self.nodes.len() as u32;
                    self.nodes.push(StrNode::literal(
                        StrKind::ReToRe,
                        StrSort::RegLan,
                        StrPayload::Word(word(&w)),
                    ));
                    return id;
                }
                "re.range" => {
                    let lo = self.string_word();
                    let hi = self.string_word();
                    self.expect(')');
                    let id = self.nodes.len() as u32;
                    self.nodes.push(StrNode::literal(
                        StrKind::ReRange,
                        StrSort::RegLan,
                        StrPayload::ReRange(word(&lo), word(&hi)),
                    ));
                    return id;
                }
                "re.++" => StrKind::ReConcat,
                "re.union" => StrKind::ReUnion,
                "re.inter" => StrKind::ReInter,
                "re.*" => StrKind::ReStar,
                "re.+" => StrKind::RePlus,
                "re.opt" => StrKind::ReOpt,
                "re.comp" => StrKind::ReComp,
                "re.diff" => StrKind::ReDiff,
                _ => panic!("unknown operator {op:?} in {:?}", self.s),
            };
            let unary = matches!(
                kind,
                StrKind::ReStar
                    | StrKind::RePlus
                    | StrKind::ReOpt
                    | StrKind::ReComp
                    | StrKind::ReDiff
            );
            let mut cs = Vec::new();
            loop {
                cs.push(self.node());
                self.ws();
                if self.peek() == Some(')') {
                    self.i += 1;
                    break;
                }
            }
            if unary && cs.len() != 1 && !(kind == StrKind::ReDiff && cs.len() == 2) {
                panic!("wrong operand count for {op:?} in {:?}", self.s);
            }
            let id = self.nodes.len() as u32;
            self.nodes.push(StrNode::op(kind, StrSort::RegLan, cs));
            id
        } else {
            let atom = self.atom();
            let kind = match atom.as_str() {
                "re.none" => StrKind::ReNone,
                "re.all" => StrKind::ReAll,
                "re.allchar" => StrKind::ReAllChar,
                _ => panic!("unknown atom {atom:?} in {:?}", self.s),
            };
            let id = self.nodes.len() as u32;
            self.nodes
                .push(StrNode::op(kind, StrSort::RegLan, Vec::new()));
            id
        }
    }
}

/// The one-assertion table of `(str.in_re <word> <expression>)`, with
/// the membership as the assertion.
fn membership_table(expr: &str, word: &[u32]) -> Vec<StrNode> {
    let mut p = Parser::new(expr);
    let root = p.node();
    p.ws();
    assert!(p.peek().is_none(), "trailing tokens in {expr:?}");
    let mut table = p.nodes;
    let w = table.len() as u32;
    table.push(word_lit(word));
    table.push(StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![w, root]));
    assert!(root < w);
    table
}

/// The evaluation of a membership row: `Valid` when the expected
/// truth is the membership's own, `FalseAssertion` when it is flipped.
fn membership_row(table: Vec<StrNode>, expected: bool) -> StrEvalResult {
    let mut table = table;
    let model: Vec<Option<StrValue>> = (0..table.len()).map(|_| None).collect();
    if expected {
        evaluate(
            &table,
            &model,
            &[table.len() as u32 - 1],
            &[],
            &live(),
            unb(),
        )
    } else {
        table.push(StrNode::op(
            StrKind::Not,
            StrSort::Bool,
            vec![table.len() as u32 - 1],
        ));
        evaluate(
            &table,
            &model,
            &[table.len() as u32 - 1],
            &[],
            &live(),
            unb(),
        )
    }
}

// --- the fixture files ---------------------------------------------------------

fn declared_rows(text: &str) -> Option<usize> {
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("# rows ") {
            return rest.trim().parse().ok();
        }
    }
    None
}

fn parse_word_field(field: &str) -> Vec<u32> {
    let inner = field.trim_matches(|c| c == '[' || c == ']' || c == ' ');
    if inner.trim().is_empty() {
        return Vec::new();
    }
    inner
        .split(',')
        .map(|c| c.trim().parse().expect("a decimal code point"))
        .collect()
}

/// A row of the string reference table: the operator kind, its
/// result sort, and the expected value.
struct RefRow {
    kind: StrKind,
    sort: StrSort,
    expected_word: Option<Vec<u32>>,
    expected_int: Option<ExactInteger>,
    expected_bool: Option<bool>,
}

fn ref_row(op: &str, expected: &str) -> RefRow {
    let (kind, sort) = match op {
        "len" => (StrKind::StrLen, StrSort::Int),
        "at" => (StrKind::StrAt, StrSort::String),
        "substr" => (StrKind::StrSubstr, StrSort::String),
        "indexof" => (StrKind::StrIndexof, StrSort::Int),
        "contains" => (StrKind::StrContains, StrSort::Bool),
        "prefixof" => (StrKind::StrPrefixof, StrSort::Bool),
        "suffixof" => (StrKind::StrSuffixof, StrSort::Bool),
        "<" => (StrKind::StrLt, StrSort::Bool),
        "<=" => (StrKind::StrLe, StrSort::Bool),
        "++" => (StrKind::StrConcat, StrSort::String),
        "replace" => (StrKind::StrReplace, StrSort::String),
        "replace_all" => (StrKind::StrReplaceAll, StrSort::String),
        "is_digit" => (StrKind::StrIsDigit, StrSort::Bool),
        "to_int" => (StrKind::StrToInt, StrSort::Int),
        "from_int" => (StrKind::StrFromInt, StrSort::String),
        "to_code" => (StrKind::StrToCode, StrSort::Int),
        "from_code" => (StrKind::StrFromCode, StrSort::String),
        _ => panic!("unknown operator {op:?}"),
    };
    let expected = if let Some(inner) = expected.strip_prefix('[') {
        ("word", inner.trim_end_matches(']'))
    } else if expected == "true" || expected == "false" {
        ("bool", expected)
    } else {
        ("int", expected)
    };
    let (expected_word, expected_int, expected_bool) = match expected.0 {
        "word" => (Some(parse_word_field(expected.1)), None, None),
        "int" => (
            None,
            Some(ExactInteger::parse(expected.1).expect("a decimal")),
            None,
        ),
        _ => (None, None, Some(expected.1 == "true")),
    };
    RefRow {
        kind,
        sort,
        expected_word,
        expected_int,
        expected_bool,
    }
}

/// The one-assertion table of a string reference row, with the
/// expected value as given or changed by one.
fn ref_table(row: &RefRow, args: &str, changed: bool) -> Vec<StrNode> {
    let mut table = Vec::new();
    // The operands, in row order: a word literal or an integer
    // literal per argument.
    let mut operand_nodes = Vec::new();
    for tok in args.split_whitespace() {
        let id = table.len() as u32;
        if tok.starts_with('[') {
            table.push(word_lit(&parse_word_field(tok)));
        } else {
            table.push(StrNode::literal(
                StrKind::IntLit,
                StrSort::Int,
                StrPayload::Int(ExactInteger::parse(tok).expect("a decimal")),
            ));
        }
        operand_nodes.push(id);
    }
    let op_node = table.len() as u32;
    table.push(StrNode::op(row.kind, row.sort, operand_nodes));

    // The expected value: as given, or changed by one.
    let expected_node = if let Some(pts) = &row.expected_word {
        let pts: Vec<u32> = if changed {
            let mut p = pts.clone();
            if let Some(last) = p.last_mut() {
                // A different code point, inside the alphabet.
                *last = if *last == MAX_STRING_CODE_POINT {
                    MAX_STRING_CODE_POINT - 1
                } else {
                    *last + 1
                };
            } else {
                p.push(0x61);
            }
            p
        } else {
            pts.clone()
        };
        let id = table.len() as u32;
        table.push(word_lit(&pts));
        id
    } else if let Some(v) = &row.expected_int {
        let v = if changed {
            v.add(&ExactInteger::from(1i64))
        } else {
            v.clone()
        };
        let id = table.len() as u32;
        table.push(StrNode::literal(
            StrKind::IntLit,
            StrSort::Int,
            StrPayload::Int(v),
        ));
        id
    } else {
        let b = row.expected_bool.expect("a row's expected value is set");
        let b = if changed { !b } else { b };
        let id = table.len() as u32;
        table.push(StrNode::literal(
            StrKind::BoolLit,
            StrSort::Bool,
            StrPayload::Bool(b),
        ));
        id
    };
    table.push(StrNode::op(
        StrKind::Equal,
        StrSort::Bool,
        vec![op_node, expected_node],
    ));
    table
}

#[test]
fn the_string_reference_table_confirms_every_row_and_vetoes_every_change() {
    let path = format!("{}/{}", std::env!("CARGO_MANIFEST_DIR"), MY_TABLE);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let declared = declared_rows(&text).expect("no row count in header");
    let mut header_seen = false;
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        if !header_seen {
            header_seen = true;
            continue; // the column header
        }
        let mut it = line.split('\t');
        let op = it.next().expect("row column 1");
        let args = it.next().expect("row column 2");
        let expected = it.next().expect("row column 3");
        rows.push((op, args, expected));
    }
    assert_eq!(
        rows.len(),
        declared,
        "row count {} != header's {}",
        rows.len(),
        declared
    );
    for (op, args, expected) in &rows {
        let row = ref_row(op, expected);
        let table = ref_table(&row, args, false);
        let model: Vec<Option<StrValue>> = (0..table.len()).map(|_| None).collect();
        let root = table.len() as u32 - 1;
        assert_eq!(
            evaluate(&table, &model, &[root], &[], &live(), unb()),
            StrEvalResult::Valid,
            "row {op} {args} {expected}"
        );
        let table = ref_table(&row, args, true);
        let model: Vec<Option<StrValue>> = (0..table.len()).map(|_| None).collect();
        let root = table.len() as u32 - 1;
        assert_eq!(
            evaluate(&table, &model, &[root], &[], &live(), unb()),
            StrEvalResult::FalseAssertion { position: 0 },
            "changed row {op} {args} {expected}"
        );
    }
}

// --- the membership table ---------------------------------------------------------

#[test]
fn the_membership_table_confirms_every_row_and_vetoes_every_change() {
    let path = format!("{}/{}", std::env!("CARGO_MANIFEST_DIR"), MEMBERSHIP_TABLE);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let declared = declared_rows(&text).expect("no row count in header");
    let mut header_seen = false;
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        if !header_seen {
            header_seen = true;
            continue; // the column header
        }
        let mut it = line.split('\t');
        let expr = it.next().expect("row column 1");
        let word_field = it.next().expect("row column 2");
        let expected = it.next().expect("row column 3");
        rows.push((expr, word_field, expected));
    }
    assert_eq!(
        rows.len(),
        declared,
        "row count {} != header's {}",
        rows.len(),
        declared
    );
    for (expr, word_field, expected) in &rows {
        let word = parse_word_field(word_field);
        let table = membership_table(expr, &word);
        let want = *expected == "true";
        assert_eq!(
            membership_row(table.clone(), want),
            StrEvalResult::Valid,
            "row {expr} {word_field}"
        );
        assert_eq!(
            membership_row(table, !want),
            StrEvalResult::FalseAssertion { position: 0 },
            "flipped row {expr} {word_field}"
        );
    }
}

// --- the whole-formula table -------------------------------------------------

const FORMULA_TABLE: &str = "tests/fixtures/strings/string_formula_vectors.tsv";

fn declared_count(text: &str, prefix: &str) -> Option<usize> {
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(prefix) {
            return rest.trim().parse().ok();
        }
    }
    None
}

/// The node table of one whole-formula row: one constant node per
/// modelled constant, then every assertion term, each appended in
/// dependency order; the assertion roots, each declared Boolean.
fn formula_table(
    formula: &str,
    model_field: &str,
) -> (Vec<StrNode>, Vec<Option<StrValue>>, Vec<u32>) {
    let mut nodes: Vec<StrNode> = Vec::new();
    let mut model: Vec<Option<StrValue>> = Vec::new();
    let mut consts: std::collections::HashMap<String, (u32, StrSort)> =
        std::collections::HashMap::new();
    for field in model_field.split_whitespace() {
        let (name, value) = field.split_once(':').expect("a name:value model field");
        let sort = match name {
            "x" | "y" => StrSort::String,
            "n" | "m" => StrSort::Int,
            "b" => StrSort::Bool,
            other => panic!("unknown constant {other:?}"),
        };
        let id = nodes.len() as u32;
        nodes.push(StrNode::constant(sort));
        let value = match (name, value) {
            ("x" | "y", v) => StrValue::Word(word(&parse_word_field(v))),
            ("n" | "m", v) => StrValue::Int(ExactInteger::parse(v).expect("an integer")),
            ("b", v) => StrValue::Bool(v == "true"),
            _ => unreachable!("the sort matched the name"),
        };
        model.push(Some(value));
        consts.insert(name.to_string(), (id, sort));
    }
    let body = formula
        .strip_prefix('(')
        .and_then(|f| f.strip_suffix(')'))
        .expect("the formula is one parenthesised list");
    let mut parser = FormulaParser {
        s: body,
        i: 0,
        nodes: &mut nodes,
        consts: &consts,
    };
    let mut roots = Vec::new();
    loop {
        parser.ws();
        if parser.peek().is_none() {
            break;
        }
        let (root, sort) = parser.term();
        assert_eq!(sort, StrSort::Bool, "an assertion is not Boolean");
        roots.push(root);
    }
    (nodes, model, roots)
}

struct FormulaParser<'a> {
    s: &'a str,
    i: usize,
    nodes: &'a mut Vec<StrNode>,
    consts: &'a std::collections::HashMap<String, (u32, StrSort)>,
}

impl<'a> FormulaParser<'a> {
    fn peek(&self) -> Option<char> {
        self.s[self.i..].chars().next()
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(' ') | Some('\t') | Some('\n')) {
            self.i += 1;
        }
    }

    fn atom(&mut self) -> String {
        self.ws();
        let start = self.i;
        while matches!(
            self.peek(),
            Some(c) if c != ' ' && c != '\t' && c != '\n' && c != ')' && c != '('
        ) {
            self.i += 1;
        }
        self.s[start..self.i].to_string()
    }

    fn int_lit(&mut self) -> ExactInteger {
        self.ws();
        let start = self.i;
        if self.peek() == Some('-') {
            self.i += 1;
        }
        while self.s[self.i..]
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_digit())
        {
            self.i += 1;
        }
        assert!(
            self.i > start + usize::from(self.s.as_bytes().get(start) == Some(&b'-')),
            "no integer"
        );
        ExactInteger::parse(&self.s[start..self.i]).expect("a signed decimal integer")
    }

    fn string_word(&mut self) -> Vec<u32> {
        let mut p = Parser {
            s: self.s,
            i: self.i,
            nodes: Vec::new(),
        };
        let w = p.string_word();
        self.i = p.i;
        w
    }

    /// One regular-language node: the shared parser's job, merged into
    /// this table with its indices shifted.
    fn re_term(&mut self) -> u32 {
        let mut p = Parser {
            s: self.s,
            i: self.i,
            nodes: Vec::new(),
        };
        let local = p.node();
        let base = self.nodes.len() as u32;
        // The sub-parser's indices are local to its own table; shift
        // them by the merge offset.
        for nd in &p.nodes {
            let args: Vec<u32> = nd.args().iter().map(|a| a + base).collect();
            match nd.payload() {
                StrPayload::None => self.nodes.push(StrNode::op(nd.kind(), nd.sort(), args)),
                payload => self.nodes.push(StrNode::op_with_payload(
                    nd.kind(),
                    nd.sort(),
                    args,
                    payload.clone(),
                )),
            }
        }
        self.i = p.i;
        base + local
    }

    /// One term: the node's index and its declared sort.
    fn term(&mut self) -> (u32, StrSort) {
        self.ws();
        if self.peek() == Some('(') {
            if self.s[self.i + 1..].starts_with('(') {
                // An operand-prefixed head: a bound regular operator.
                return (self.re_term(), StrSort::RegLan);
            }
            // The head without consuming: a regular-language operator
            // is read by the shared parser from the opening paren;
            // every other operator is parsed here.
            let mut q = Parser {
                s: self.s,
                i: self.i + 1,
                nodes: Vec::new(),
            };
            let head = q.atom();
            if matches!(
                head.as_str(),
                "str.to_re"
                    | "re.range"
                    | "re.++"
                    | "re.union"
                    | "re.inter"
                    | "re.*"
                    | "re.+"
                    | "re.opt"
                    | "re.comp"
                    | "re.diff"
            ) {
                return (self.re_term(), StrSort::RegLan);
            }
            self.i = q.i;
            let mut cs: Vec<(u32, StrSort)> = Vec::new();
            loop {
                cs.push(self.term());
                self.ws();
                if self.peek() == Some(')') {
                    self.i += 1;
                    break;
                }
            }
            let sort = match head.as_str() {
                "=" | "distinct" => {
                    let first = cs[0].1;
                    for c in &cs[1..] {
                        assert_eq!(c.1, first, "one sort under {head} in {:?}", self.s);
                    }
                    first
                }
                "ite" => {
                    assert_eq!(cs[0].1, StrSort::Bool, "ite condition in {:?}", self.s);
                    assert_eq!(cs[1].1, cs[2].1, "ite branches in {:?}", self.s);
                    cs[1].1
                }
                _ => StrSort::Bool,
            };
            let id = self.nodes.len() as u32;
            let args: Vec<u32> = cs.iter().map(|c| c.0).collect();
            let (node, op_sort) = self.operator_node(&head, args, sort);
            self.nodes.push(node);
            return (id, op_sort);
        }
        let atom = self.atom();
        if matches!(atom.as_str(), "re.none" | "re.all" | "re.allchar") {
            let kind = match atom.as_str() {
                "re.none" => StrKind::ReNone,
                "re.all" => StrKind::ReAll,
                _ => StrKind::ReAllChar,
            };
            let id = self.nodes.len() as u32;
            self.nodes
                .push(StrNode::op(kind, StrSort::RegLan, Vec::new()));
            return (id, StrSort::RegLan);
        }
        if atom == "true" || atom == "false" {
            let id = self.nodes.len() as u32;
            self.nodes.push(StrNode::literal(
                StrKind::BoolLit,
                StrSort::Bool,
                StrPayload::Bool(atom == "true"),
            ));
            return (id, StrSort::Bool);
        }
        let is_int = if let Some(rest) = atom.strip_prefix('-') {
            !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit())
        } else {
            !atom.is_empty() && atom.chars().all(|c| c.is_ascii_digit())
        };
        if is_int {
            let v = {
                let start = self.i - atom.len();
                self.i = start;
                self.int_lit()
            };
            let id = self.nodes.len() as u32;
            self.nodes.push(StrNode::literal(
                StrKind::IntLit,
                StrSort::Int,
                StrPayload::Int(v),
            ));
            return (id, StrSort::Int);
        }
        if atom.starts_with('"') {
            let start = self.i - atom.len();
            self.i = start;
            let pts = self.string_word();
            let id = self.nodes.len() as u32;
            self.nodes.push(word_lit(&pts));
            return (id, StrSort::String);
        }
        let (id, sort) = self
            .consts
            .get(&atom)
            .cloned()
            .unwrap_or_else(|| panic!("unmodelled constant {atom:?}"));
        (id, sort)
    }

    fn operator_node(&self, head: &str, args: Vec<u32>, sort: StrSort) -> (StrNode, StrSort) {
        if head == "-" && args.len() == 1 {
            return (
                StrNode::op(StrKind::IntNeg, StrSort::Int, args),
                StrSort::Int,
            );
        }
        let (kind, op_sort) = match (head, sort) {
            ("=", _) => (StrKind::Equal, StrSort::Bool),
            ("distinct", _) => (StrKind::Distinct, StrSort::Bool),
            ("not", _) => (StrKind::Not, StrSort::Bool),
            ("and", _) => (StrKind::And, StrSort::Bool),
            ("or", _) => (StrKind::Or, StrSort::Bool),
            ("xor", _) => (StrKind::Xor, StrSort::Bool),
            ("=>", _) => (StrKind::Implies, StrSort::Bool),
            ("ite", s) => (StrKind::Ite, s),
            ("+", _) => (StrKind::IntAdd, StrSort::Int),
            ("-", _) => (StrKind::IntSub, StrSort::Int),
            ("*", _) => (StrKind::IntMul, StrSort::Int),
            ("<", _) => (StrKind::IntLt, StrSort::Bool),
            ("<=", _) => (StrKind::IntLe, StrSort::Bool),
            (">", _) => (StrKind::IntGt, StrSort::Bool),
            (">=", _) => (StrKind::IntGe, StrSort::Bool),
            ("str.len", _) => (StrKind::StrLen, StrSort::Int),
            ("str.++", _) => (StrKind::StrConcat, StrSort::String),
            ("str.at", _) => (StrKind::StrAt, StrSort::String),
            ("str.substr", _) => (StrKind::StrSubstr, StrSort::String),
            ("str.indexof", _) => (StrKind::StrIndexof, StrSort::Int),
            ("str.contains", _) => (StrKind::StrContains, StrSort::Bool),
            ("str.prefixof", _) => (StrKind::StrPrefixof, StrSort::Bool),
            ("str.suffixof", _) => (StrKind::StrSuffixof, StrSort::Bool),
            ("str.<", _) => (StrKind::StrLt, StrSort::Bool),
            ("str.<=", _) => (StrKind::StrLe, StrSort::Bool),
            ("str.replace", _) => (StrKind::StrReplace, StrSort::String),
            ("str.replace_all", _) => (StrKind::StrReplaceAll, StrSort::String),
            ("str.is_digit", _) => (StrKind::StrIsDigit, StrSort::Bool),
            ("str.to_int", _) => (StrKind::StrToInt, StrSort::Int),
            ("str.from_int", _) => (StrKind::StrFromInt, StrSort::String),
            ("str.to_code", _) => (StrKind::StrToCode, StrSort::Int),
            ("str.from_code", _) => (StrKind::StrFromCode, StrSort::String),
            ("str.in_re", _) => (StrKind::StrInRe, StrSort::Bool),
            _ => panic!("unknown operator {head:?} in {:?}", self.s),
        };
        if head == "str.in_re" {
            assert_eq!(args.len(), 2);
            assert_eq!(self.nodes[args[0] as usize].sort(), StrSort::String);
            assert_eq!(self.nodes[args[1] as usize].sort(), StrSort::RegLan);
        }
        (StrNode::op(kind, op_sort, args), op_sort)
    }
}

#[test]
fn the_formula_table_confirms_every_verdict_and_the_named_position() {
    let path = format!("{}/{}", std::env!("CARGO_MANIFEST_DIR"), FORMULA_TABLE);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let declared = declared_count(&text, "# rows ").expect("no row count in header");
    let declared_models = declared_count(&text, "# models ").expect("no model count in header");
    let declared_nonmodels =
        declared_count(&text, "# nonmodels ").expect("no nonmodel count in header");
    let mut header_seen = false;
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        if !header_seen {
            header_seen = true;
            continue; // the column header
        }
        let mut it = line.split('\t');
        let formula = it.next().expect("row column 1");
        let model = it.next().expect("row column 2");
        let kind = it.next().expect("row column 3");
        let first_false = it.next().expect("row column 4");
        rows.push((formula, model, kind, first_false));
    }
    assert_eq!(
        rows.len(),
        declared,
        "row count {} != header's {}",
        rows.len(),
        declared
    );
    let models = rows.iter().filter(|r| r.2 == "model").count();
    assert_eq!(
        models, declared_models,
        "model count {} != header's {}",
        models, declared_models
    );
    assert_eq!(
        rows.len() - models,
        declared_nonmodels,
        "nonmodel count {} != header's {}",
        rows.len() - models,
        declared_nonmodels
    );
    for (formula, model, kind, first_false) in &rows {
        let (table, model_values, roots) = formula_table(formula, model);
        let want = match *kind {
            "model" => StrEvalResult::Valid,
            "nonmodel" => StrEvalResult::FalseAssertion {
                position: first_false.parse().expect("a first-false position"),
            },
            other => panic!("unknown kind {other:?}"),
        };
        assert_eq!(
            evaluate(&table, &model_values, &roots, &[], &live(), unb()),
            want,
            "row {formula} {model}"
        );
    }
}
