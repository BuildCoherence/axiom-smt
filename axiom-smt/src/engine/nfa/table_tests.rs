//! The two-solver reference table, row by row. Every row's expression is
//! parsed by this file's own reader, built with the library's constructions,
//! and compared against the table's expected column. A disagreement is
//! reported in full, never repaired in the table.

use super::boolean::{complement, difference, emptiness, intersection};
use super::operations::{concat, loop_, membership, option, plus, power, star, union};
use super::{Nfa, NfaBudget, Provenanced};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::regular_language::CodePoint;

const EXPECTED_MEMBER_ROWS: usize = 4_000;
const EXPECTED_EMPTY_ROWS: usize = 3_024;

/// The state bound of the suite's budget: far below machine memory, and
/// far above every automaton these suites build.
const TEST_STATES: u32 = 4_000_000;

/// The budget the suite carries: a hard ceiling below machine memory. If
/// the budget gate is ever missing, a construction that overruns it is
/// caught by `within_test_budget` at the first such automaton, rather
/// than exhausting the scope.
fn test_budget() -> NfaBudget {
    NfaBudget::new(TEST_STATES, 16_000_000, 4_000_000_000)
}

/// The assertion on the size reached: an automaton built by this suite
/// must stay inside the test budget.
fn within_test_budget(nfa: &Provenanced) {
    assert!(
        nfa.contents().state_count() <= TEST_STATES,
        "a constructed automaton exceeds the test budget"
    );
}

// --- Row storage -----------------------------------------------------------

#[derive(Debug)]
struct Table {
    member: Vec<Row>,
    empty: Vec<Row>,
}

#[derive(Debug)]
struct Row {
    expr: String,
    word: Option<Vec<u32>>,
    expected: Option<Verdict>,
    cvc5: Option<Verdict>,
    z3: Option<Verdict>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verdict {
    True,
    False,
    Empty,
    Nonempty,
}

fn load_table() -> Table {
    let text = std::fs::read_to_string("tests/fixtures/nfa/reference-vectors.tsv")
        .expect("the reference table is tracked in the repository");
    let mut lines = text.lines();
    let header = loop {
        let line = lines.next().expect("the table has a header");
        if !line.starts_with('#') {
            break line;
        }
    };
    assert_eq!(
        header, "kind\texpr\tword\texpected\tcvc5\tz3",
        "the column-name row is fixed"
    );
    let mut member = Vec::new();
    let mut empty = Vec::new();
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let mut cols = line.split('\t');
        let kind = cols.next().expect("kind");
        let expr = cols.next().expect("expr");
        let word = cols.next().expect("word");
        let expected = cols.next().expect("expected");
        let cvc5 = cols.next().expect("cvc5");
        let z3 = cols.next().expect("z3");
        assert_eq!(cols.next(), None, "a row has exactly six columns: {line:?}");
        let row = Row {
            expr: expr.to_owned(),
            word: match kind {
                "member" => Some(parse_word(word)),
                "empty" => None,
                other => panic!("unknown row kind {other:?}"),
            },
            expected: parse_verdict(expected),
            cvc5: parse_verdict(cvc5),
            z3: parse_verdict(z3),
        };
        match kind {
            "member" => member.push(row),
            "empty" => empty.push(row),
            _ => unreachable!(),
        }
    }
    assert_eq!(
        member.len(),
        EXPECTED_MEMBER_ROWS,
        "the member row count changed"
    );
    assert_eq!(
        empty.len(),
        EXPECTED_EMPTY_ROWS,
        "the empty row count changed"
    );
    Table { member, empty }
}

fn parse_verdict(cell: &str) -> Option<Verdict> {
    match cell {
        "" => None,
        "true" => Some(Verdict::True),
        "false" => Some(Verdict::False),
        "empty" => Some(Verdict::Empty),
        "nonempty" => Some(Verdict::Nonempty),
        other => panic!("unknown verdict cell {other:?}"),
    }
}

fn parse_word(cell: &str) -> Vec<u32> {
    assert!(
        cell.starts_with('[') && cell.ends_with(']'),
        "the word column is a code-point list: {cell:?}"
    );
    cell[1..cell.len() - 1]
        .split(',')
        .filter(|c| !c.trim().is_empty())
        .map(|c| {
            c.trim()
                .parse()
                .unwrap_or_else(|_| panic!("a word code point is not a number: {c:?}"))
        })
        .collect()
}

// --- A small SMT-LIB reader --------------------------------------------------

#[derive(Debug, PartialEq)]
enum Term {
    Symbol(String),
    Str(Vec<u32>),
    Int(i64),
    Open,
    Close,
}

impl Term {
    fn as_symbol(&self) -> &str {
        match self {
            Term::Symbol(s) => s,
            other => panic!("expected a symbol, found {other:?}"),
        }
    }
}

struct Tokenizer<'a> {
    rest: Vec<char>,
    pos: usize,
    src: &'a str,
}

impl<'a> Tokenizer<'a> {
    fn new(src: &'a str) -> Self {
        Tokenizer {
            rest: src.chars().collect(),
            pos: 0,
            src,
        }
    }

    fn peek(&self) -> Option<char> {
        self.rest.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek();
        if c.is_some() {
            self.pos += 1;
        }
        c
    }

    fn term(&mut self) -> Result<Term, String> {
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => return Err(format!("unexpected end of input in {self}")),
            };
            self.next();
            if c.is_whitespace() {
                continue;
            }
            return match c {
                '(' => Ok(Term::Open),
                ')' => Ok(Term::Close),
                '"' => Ok(Term::Str(self.read_string())),
                '-' | '0'..='9' => Ok(Term::Int(self.read_int(c))),
                _ => Ok(Term::Symbol(self.read_symbol(c))),
            };
        }
    }

    fn skip_ws(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.next();
        }
    }

    fn read_string(&mut self) -> Vec<u32> {
        let mut out = Vec::new();
        loop {
            let c = self.next().expect("a string has a closing quote");
            match c {
                '"' => break,
                '\\' => {
                    let e = self.next().expect("an escape has a second character");
                    match e {
                        '"' => out.push(0x22),
                        '\\' => out.push(0x5C),
                        'b' => out.push(0x8),
                        'f' => out.push(0xC),
                        'n' => out.push(0xA),
                        'r' => out.push(0xD),
                        't' => out.push(0x9),
                        'u' => {
                            let open = self.next().expect("a \\u escape opens with a brace");
                            assert_eq!(open, '{', "a \\u escape opens with a brace");
                            let mut hex = String::new();
                            loop {
                                let h = self.next().expect("a \\u escape closes with a brace");
                                if h == '}' {
                                    break;
                                }
                                assert!(h.is_ascii_hexdigit(), "a \\u escape holds hex digits");
                                hex.push(h);
                            }
                            let code = u32::from_str_radix(&hex, 16)
                                .expect("a \\u escape is a code point");
                            assert!(
                                code <= 0x2FFFF,
                                "a string escape stays inside the fixed alphabet"
                            );
                            out.push(code);
                        }
                        other => panic!("an unknown escape \\{other} in {self}"),
                    }
                }
                _ => {
                    let code = c as u32;
                    assert!(
                        code <= 0x2FFFF,
                        "a table string stays inside the fixed alphabet"
                    );
                    out.push(code);
                }
            }
        }
        out
    }

    fn read_int(&mut self, first: char) -> i64 {
        let mut s = String::new();
        if first == '-' {
            s.push('-');
            let d = self.next().expect("a negative sign has a digit");
            assert!(d.is_ascii_digit(), "a negative sign has a digit");
            s.push(d);
        } else {
            s.push(first);
        }
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            s.push(self.next().unwrap());
        }
        s.parse().expect("an SMT-LIB integer fits in an i64")
    }

    fn read_symbol(&mut self, first: char) -> String {
        let mut name = String::new();
        name.push(first);
        while matches!(self.peek(), Some(c)
            if !c.is_whitespace() && c != '(' && c != ')')
        {
            name.push(self.next().unwrap());
        }
        name
    }

    fn finish(&mut self) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            None => Ok(()),
            Some(c) => Err(format!("trailing {c:?} in {self}")),
        }
    }
}

impl std::fmt::Display for Tokenizer<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.src)
    }
}

#[derive(Debug)]
enum Re {
    None,
    All,
    AllChar,
    Range(u32, u32),
    Concat(Box<Re>, Box<Re>),
    Union(Box<Re>, Box<Re>),
    Star(Box<Re>),
    Plus(Box<Re>),
    Opt(Box<Re>),
    Inter(Box<Re>, Box<Re>),
    Diff(Box<Re>, Box<Re>),
    Comp(Box<Re>),
    Power(Box<Re>, u32),
    Loop(u32, u32, Box<Re>),
    Literal(Vec<u32>),
}

fn parse_re(expr: &str) -> Re {
    let mut t = Tokenizer::new(expr);
    let re = parse_language(&mut t);
    t.finish()
        .unwrap_or_else(|e| panic!("a row leaves trailing input: {e}"));
    re
}

fn parse_language(t: &mut Tokenizer) -> Re {
    match t.term().expect("a language term") {
        Term::Symbol(s) => match s.as_str() {
            "re.none" => Re::None,
            "re.all" => Re::All,
            "re.allchar" => Re::AllChar,
            "str.to_re" => {
                let word = t
                    .term()
                    .expect("str.to_re takes a string literal")
                    .expect_str("str.to_re takes a string literal");
                Re::Literal(word)
            }
            "re.range" => {
                let a = parse_range_endpoint(t);
                let b = parse_range_endpoint(t);
                Re::Range(a, b)
            }
            "re.++" | "re.concat" => {
                let a = parse_language(t);
                let b = parse_language(t);
                Re::Concat(Box::new(a), Box::new(b))
            }
            "re.union" => {
                let a = parse_language(t);
                let b = parse_language(t);
                Re::Union(Box::new(a), Box::new(b))
            }
            "re.*" | "re.star" => Re::Star(Box::new(parse_language(t))),
            "re.+" | "re.plus" => Re::Plus(Box::new(parse_language(t))),
            "re.opt" => Re::Opt(Box::new(parse_language(t))),
            "re.inter" => {
                let a = parse_language(t);
                let b = parse_language(t);
                Re::Inter(Box::new(a), Box::new(b))
            }
            "re.diff" => {
                let a = parse_language(t);
                let b = parse_language(t);
                Re::Diff(Box::new(a), Box::new(b))
            }
            "re.comp" => Re::Comp(Box::new(parse_language(t))),
            other => panic!("an operator the reader does not know: {other:?}"),
        },
        Term::Open => parse_parenthesized(t),
        other => panic!("an unexpected term where a language is expected: {other:?}"),
    }
}

fn parse_range_endpoint(t: &mut Tokenizer) -> u32 {
    // Endpoints appear as one-code-point literals: re.range "a" "b".
    match t.term().expect("a re.range endpoint") {
        Term::Str(s) if s.len() == 1 => s[0],
        Term::Open => {
            // the parenthesized form: (str.to_re "a")
            let op = t.term().expect("the endpoint names str.to_re");
            assert_eq!(op.as_symbol(), "str.to_re", "the endpoint names str.to_re");
            let s = t
                .term()
                .expect("the endpoint's literal")
                .expect_str("the endpoint's literal is one character");
            assert_eq!(
                t.term().expect("the endpoint closes"),
                Term::Close,
                "the endpoint closes after its literal"
            );
            if s.len() != 1 {
                panic!("the endpoint's literal is one code point: {s:?}");
            }
            s[0]
        }
        other => panic!("an unexpected re.range endpoint: {other:?}"),
    }
}

fn parse_parenthesized(t: &mut Tokenizer) -> Re {
    let head = t.term().expect("a parenthesized form has a head");
    match head {
        Term::Open => parse_parameterized(t),
        Term::Symbol(s) => parse_operator_list(t, &s),
        other => panic!("an unexpected term opens a parenthesized form: {other:?}"),
    }
}

/// `(_ re.^ n) base` and `(_ re.loop lo hi) base`: the parameterized
/// operator is its own list, and the base follows it.
fn parse_parameterized(t: &mut Tokenizer) -> Re {
    let blank = t.term().expect("the parameterized form has a blank");
    assert_eq!(
        blank.as_symbol(),
        "_",
        "the parameterized form starts with the blank symbol"
    );
    let op = t
        .term()
        .expect("the parameterized form names an operator")
        .as_symbol()
        .to_owned();
    match op.as_str() {
        "re.^" => {
            let e = t
                .term()
                .expect("the exponent")
                .expect_int("the exponent is an integer");
            assert_eq!(
                t.term().expect("the exponent closes the parameters"),
                Term::Close,
                "the power parameters close after the exponent"
            );
            let base = parse_language(t);
            assert_eq!(
                t.term().expect("the power closes"),
                Term::Close,
                "the power form closes after the base"
            );
            if e < 0 {
                panic!("the exponent is non-negative");
            }
            Re::Power(Box::new(base), e as u32)
        }
        "re.loop" => {
            let lo = t
                .term()
                .expect("the loop lower bound")
                .expect_int("the loop lower bound is an integer");
            let hi = t
                .term()
                .expect("the loop upper bound")
                .expect_int("the loop upper bound is an integer");
            assert_eq!(
                t.term().expect("the bounds close the parameters"),
                Term::Close,
                "the loop parameters close after the bounds"
            );
            let base = parse_language(t);
            assert_eq!(
                t.term().expect("the loop closes"),
                Term::Close,
                "the loop form closes after the base"
            );
            if lo < 0 || hi < 0 {
                panic!("the loop bounds are non-negative");
            }
            Re::Loop(lo as u32, hi as u32, Box::new(base))
        }
        other => panic!("an operator the reader does not know: {other:?}"),
    }
}

fn expect_close(t: &mut Tokenizer) {
    assert_eq!(
        t.term().expect("the form closes after its arguments"),
        Term::Close,
        "the form closes after its arguments"
    );
}

/// `(op arg1 ... )`: the operator symbol, its language arguments, the close.
fn parse_operator_list(t: &mut Tokenizer, op: &str) -> Re {
    match op {
        "str.to_re" => {
            let word = t
                .term()
                .expect("str.to_re takes a string literal")
                .expect_str("str.to_re takes a string literal");
            expect_close(t);
            Re::Literal(word)
        }
        "re.range" => {
            let a = parse_range_endpoint(t);
            let b = parse_range_endpoint(t);
            expect_close(t);
            Re::Range(a, b)
        }
        "re.union" => {
            let a = parse_language(t);
            let b = parse_language(t);
            expect_close(t);
            Re::Union(Box::new(a), Box::new(b))
        }
        "re.inter" => {
            let a = parse_language(t);
            let b = parse_language(t);
            expect_close(t);
            Re::Inter(Box::new(a), Box::new(b))
        }
        "re.diff" => {
            let a = parse_language(t);
            let b = parse_language(t);
            expect_close(t);
            Re::Diff(Box::new(a), Box::new(b))
        }
        "re.comp" => {
            let a = parse_language(t);
            expect_close(t);
            Re::Comp(Box::new(a))
        }
        "re.*" | "re.star" => {
            let a = parse_language(t);
            expect_close(t);
            Re::Star(Box::new(a))
        }
        "re.+" | "re.plus" => {
            let a = parse_language(t);
            expect_close(t);
            Re::Plus(Box::new(a))
        }
        "re.opt" => {
            let a = parse_language(t);
            expect_close(t);
            Re::Opt(Box::new(a))
        }
        "re.++" | "re.concat" => {
            let a = parse_language(t);
            let b = parse_language(t);
            expect_close(t);
            Re::Concat(Box::new(a), Box::new(b))
        }
        other => panic!("an operator the reader does not know: {other:?}"),
    }
}

impl Term {
    fn expect_str(&self, what: &str) -> Vec<u32> {
        match self {
            Term::Str(s) => s.clone(),
            other => panic!("{what}: found {other:?}"),
        }
    }

    fn expect_int(&self, what: &str) -> i64 {
        match self {
            Term::Int(n) => *n,
            other => panic!("{what}: found {other:?}"),
        }
    }
}

// --- From the table's syntax to the library's constructions -------------------

fn build(re: &Re, control: &CheckControl) -> Provenanced {
    let budget = test_budget();
    let nfa = match re {
        Re::None => Nfa::empty(),
        Re::All => Nfa::universal(),
        Re::AllChar => Nfa::allchar(),
        Re::Literal(word) => literal_word(word),
        Re::Range(a, b) => Nfa::range(cp(*a), cp(*b)),
        Re::Concat(a, b) => {
            let fa = build(a, control);
            let fb = build(b, control);
            concat(&fa, &fb, &budget, control).expect("the table row fits the test budget")
        }
        Re::Union(a, b) => {
            let fa = build(a, control);
            let fb = build(b, control);
            union(&fa, &fb, &budget, control).expect("the table row fits the test budget")
        }
        Re::Star(a) => {
            let fa = build(a, control);
            star(&fa, &budget, control).expect("the table row fits the test budget")
        }
        Re::Plus(a) => {
            let fa = build(a, control);
            plus(&fa, &budget, control).expect("the table row fits the test budget")
        }
        Re::Opt(a) => {
            let fa = build(a, control);
            option(&fa, &budget, control).expect("the table row fits the test budget")
        }
        Re::Power(a, e) => {
            let fa = build(a, control);
            power(&fa, *e, &budget, control).expect("the table row fits the test budget")
        }
        Re::Loop(lo, hi, a) => {
            let fa = build(a, control);
            loop_(&fa, *lo, *hi, &budget, control).expect("the table row fits the test budget")
        }
        Re::Inter(a, b) => {
            let fa = build(a, control);
            let fb = build(b, control);
            intersection(&fa, &fb, &budget, control).expect("the table row fits the test budget")
        }
        Re::Diff(a, b) => {
            let fa = build(a, control);
            let fb = build(b, control);
            difference(&fa, &fb, &budget, control).expect("the table row fits the test budget")
        }
        Re::Comp(a) => {
            let fa = build(a, control);
            complement(&fa, &budget, control).expect("the table row fits the test budget")
        }
    };
    within_test_budget(&nfa);
    nfa
}

fn cp(v: u32) -> CodePoint {
    CodePoint::new(v).expect("a table code point is in the alphabet")
}

fn live_control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn literal_word(word: &[u32]) -> Provenanced {
    Nfa::literal(&word.iter().map(|c| cp(*c)).collect::<Vec<_>>())
}

// --- The comparisons ---------------------------------------------------------

struct Disagreement {
    kind: &'static str,
    expr: String,
    word: Option<String>,
    mine: String,
    expected: String,
}

fn word_display(word: &[u32]) -> String {
    format!("{word:?}")
}

fn check_member_rows(table: &Table, disagreements: &mut Vec<Disagreement>) -> (usize, usize) {
    let control = live_control();
    let mut agreed = 0usize;
    for row in &table.member {
        let word: Vec<CodePoint> = row
            .word
            .as_ref()
            .expect("member rows carry a word")
            .iter()
            .map(|c| cp(*c))
            .collect();
        let re = parse_re(&row.expr);
        let nfa = build(&re, &control);
        let mine = membership(&nfa, &word, &test_budget(), &control).expect("membership completes");
        let expected = row.expected.expect("member rows have an expected verdict");
        if Verdict::from_bool(mine) == expected {
            agreed += 1;
        } else {
            disagreements.push(Disagreement {
                kind: "member",
                expr: row.expr.clone(),
                word: Some(word_display(
                    row.word.as_deref().expect("member rows carry a word"),
                )),
                mine: format!("{mine}"),
                expected: format!("{expected:?}"),
            });
        }
    }
    (agreed, table.member.len())
}

fn check_empty_rows(
    table: &Table,
    disagreements: &mut Vec<Disagreement>,
) -> (usize, usize, usize, usize, usize, usize) {
    let control = live_control();
    let mut agreed = 0usize;
    let mut by_expected = 0usize;
    let mut by_solvers = 0usize;
    let mut witnesses = 0usize;
    let mut witnesses_accepted = 0usize;
    for row in &table.empty {
        let re = parse_re(&row.expr);
        let nfa = build(&re, &control);
        let witness = emptiness(&nfa, &test_budget(), &control).expect("emptiness completes");
        let mine = if witness.is_some() {
            Verdict::Nonempty
        } else {
            Verdict::Empty
        };
        let reference = match row.expected {
            Some(v) => {
                by_expected += 1;
                v
            }
            None => {
                by_solvers += 1;
                let cvc5 = row.cvc5.expect("a blank expected column is backed by cvc5");
                let z3 = row.z3.expect("a blank expected column is backed by z3");
                assert_eq!(
                    cvc5, z3,
                    "the two solvers agree where the expected column is blank: {}",
                    row.expr
                );
                cvc5
            }
        };
        if mine == reference {
            agreed += 1;
        } else {
            disagreements.push(Disagreement {
                kind: "empty",
                expr: row.expr.clone(),
                word: None,
                mine: format!("{mine:?}"),
                expected: format!("{reference:?}"),
            });
        }
        if let Some(w) = &witness {
            witnesses += 1;
            let word = w.to_vec();
            let accepted =
                membership(&nfa, &word, &test_budget(), &control).expect("membership completes");
            if accepted {
                witnesses_accepted += 1;
            } else {
                disagreements.push(Disagreement {
                    kind: "witness",
                    expr: row.expr.clone(),
                    word: Some(word_display(
                        w.iter().map(|c| c.as_u32()).collect::<Vec<_>>().as_slice(),
                    )),
                    mine: "rejected by own membership".to_owned(),
                    expected: "accepted".to_owned(),
                });
            }
        }
    }
    (
        agreed,
        table.empty.len(),
        by_expected,
        by_solvers,
        witnesses,
        witnesses_accepted,
    )
}

impl Verdict {
    fn from_bool(b: bool) -> Self {
        if b {
            Verdict::True
        } else {
            Verdict::False
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_shape_is_exact_and_every_row_parses() {
        let table = load_table();
        for row in table.member.iter().chain(table.empty.iter()) {
            parse_re(&row.expr);
        }
        for row in &table.member {
            assert!(row.word.is_some(), "member rows carry a word");
            assert!(
                row.expected.is_some(),
                "member rows have an expected verdict: {}",
                row.expr
            );
        }
        for row in &table.empty {
            assert!(row.word.is_none(), "empty rows have no word");
        }
    }

    #[test]
    fn the_member_rows_agree_with_the_table() {
        let table = load_table();
        let mut disagreements = Vec::new();
        let start = std::time::Instant::now();
        let (agreed, total) = check_member_rows(&table, &mut disagreements);
        let elapsed = start.elapsed().as_secs_f64();
        if !disagreements.is_empty() {
            for d in &disagreements {
                eprintln!(
                    "DISAGREEMENT kind={} expr={} word={} mine={} expected={}",
                    d.kind,
                    d.expr,
                    d.word.as_deref().unwrap_or("-"),
                    d.mine,
                    d.expected
                );
            }
            panic!(
                "{} member disagreements; the table is ground truth, see the lines above",
                disagreements.len()
            );
        }
        eprintln!("MEMBER-ROWS agreed={agreed}/{total} in {elapsed:.1}s");
    }

    #[test]
    fn the_empty_rows_agree_with_the_table_and_their_witnesses_are_accepted() {
        let table = load_table();
        let mut disagreements = Vec::new();
        let start = std::time::Instant::now();
        let (agreed, total, by_expected, by_solvers, witnesses, witnesses_accepted) =
            check_empty_rows(&table, &mut disagreements);
        let elapsed = start.elapsed().as_secs_f64();
        if !disagreements.is_empty() {
            for d in &disagreements {
                eprintln!(
                    "DISAGREEMENT kind={} expr={} word={} mine={} expected={}",
                    d.kind,
                    d.expr,
                    d.word.as_deref().unwrap_or("-"),
                    d.mine,
                    d.expected
                );
            }
            panic!(
                "{} empty-row disagreements; the table is ground truth, see the lines above",
                disagreements.len()
            );
        }
        eprintln!(
            "EMPTY-ROWS agreed={agreed}/{total} (expected={by_expected}, solvers={by_solvers}) witnesses={witnesses_accepted}/{witnesses} in {elapsed:.1}s"
        );
    }
}
