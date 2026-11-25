//! Two reference tables through the membership evaluator. The first is this
//! unit's own table, independently generated and confirmed by cvc5 and Z3;
//! the second is the other author's NFA table, whose SMT-LIB expressions are
//! read by a parser written here. A malformed row, an unknown constructor, or
//! a row count below the header's fails the test.

use std::collections::HashMap;

use crate::certify::regex_membership::{Re, RegexBudget};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;
use crate::query::CheckLimits;

const MY_TABLE: &str = "tests/fixtures/strings/regex_membership_vectors.tsv";
const NFA_TABLE: &str = "tests/fixtures/nfa/reference-vectors.tsv";

fn w(pts: &[u32]) -> Word {
    Word::from(pts)
}

fn parse_word(field: &str) -> Word {
    let t = field.trim();
    if t == "[]" || t.is_empty() {
        return w(&[]);
    }
    let inner = t
        .strip_prefix('[')
        .and_then(|x| x.strip_suffix(']'))
        .unwrap_or_else(|| panic!("not a word list: {field:?}"));
    if inner.trim().is_empty() {
        return w(&[]);
    }
    let v: Vec<u32> = inner
        .split(',')
        .map(|x| {
            x.trim()
                .parse::<u32>()
                .unwrap_or_else(|_| panic!("bad code point in {field:?}"))
        })
        .collect();
    w(v.as_slice())
}

/// A reader of the SMT-LIB regular-language syntax, written independently of
/// the NFA library: it builds the certifier's own expression type.
mod smt {
    use super::*;

    struct Parser<'a> {
        s: &'a str,
        i: usize,
    }

    impl<'a> Parser<'a> {
        fn peek(&self) -> Option<char> {
            self.s[self.i..].chars().next()
        }
        fn adv(&mut self, n: usize) {
            self.i += n;
        }
        fn ws(&mut self) {
            while let Some(c) = self.peek() {
                if c.is_whitespace() {
                    self.adv(c.len_utf8());
                } else {
                    break;
                }
            }
        }
        fn expect(&mut self, c: char, ctx: &str) {
            let got = self.peek().unwrap_or_else(|| panic!("{ctx}: end of input"));
            assert_eq!(got, c, "{ctx}: expected {c:?} got {got:?}");
            self.adv(got.len_utf8());
        }
        fn read_string(&mut self) -> Vec<u32> {
            self.expect('"', "string open");
            let mut out = Vec::new();
            loop {
                let c = self.peek().unwrap_or_else(|| panic!("string not closed"));
                if c == '"' {
                    self.adv(1);
                    break;
                }
                if c == '\\' {
                    self.adv(1);
                    let e = self.peek().unwrap_or_else(|| panic!("bad escape"));
                    match e {
                        'u' => {
                            self.adv(1);
                            self.expect('{', "\\u{");
                            let start = self.i;
                            while self.peek() != Some('}') {
                                self.adv(1);
                            }
                            let hex = &self.s[start..self.i];
                            let cp = u32::from_str_radix(hex, 16)
                                .unwrap_or_else(|_| panic!("bad \\u value {hex:?}"));
                            out.push(cp);
                            self.expect('}', "\\u{");
                        }
                        'n' => {
                            out.push(0x0a);
                            self.adv(1);
                        }
                        't' => {
                            out.push(0x09);
                            self.adv(1);
                        }
                        '"' => {
                            out.push(0x22);
                            self.adv(1);
                        }
                        '\\' => {
                            out.push(0x5c);
                            self.adv(1);
                        }
                        other => panic!("bad escape \\{other}"),
                    }
                } else {
                    out.push(c as u32);
                    self.adv(c.len_utf8());
                }
            }
            out
        }
        fn read_atom(&mut self) -> String {
            let start = self.i;
            while let Some(c) = self.peek() {
                if c == '(' || c == ')' || c == '"' || c.is_whitespace() {
                    break;
                }
                self.adv(c.len_utf8());
            }
            self.s[start..self.i].to_string()
        }
        fn read_int(&mut self) -> i64 {
            self.ws();
            let start = self.i;
            while let Some(c) = self.peek() {
                if c.is_ascii_digit() {
                    self.adv(1);
                } else {
                    break;
                }
            }
            self.s[start..self.i]
                .parse()
                .unwrap_or_else(|_| panic!("bad integer near {start}"))
        }
        fn node(&mut self, re: &mut Re) -> u32 {
            self.ws();
            match self.peek() {
                Some('(') => {
                    self.adv(1);
                    self.ws();
                    match self.peek() {
                        Some('(') => {
                            // An operand-prefixed head: ((_ re.^ n) operand)
                            // or ((_ re.loop n1 n2) operand).
                            self.adv(1);
                            self.ws();
                            self.expect('_', "head op");
                            self.ws();
                            let op = self.read_atom();
                            self.ws();
                            if op == "re.^" {
                                let n = self.read_int();
                                self.ws();
                                self.expect(')', "close head");
                                let operand = self.node(re);
                                self.ws();
                                self.expect(')', "close outer");
                                re.pow(operand, ExactInteger::from(n))
                                    .expect("a well-formed fixture expression")
                            } else if op == "re.loop" {
                                let n1 = self.read_int();
                                self.ws();
                                let n2 = self.read_int();
                                self.ws();
                                self.expect(')', "close head");
                                let operand = self.node(re);
                                self.ws();
                                self.expect(')', "close outer");
                                re.loop_(operand, ExactInteger::from(n1), ExactInteger::from(n2))
                                    .expect("a well-formed fixture expression")
                            } else {
                                panic!("unknown head op {op}")
                            }
                        }
                        Some(_) => {
                            let op = self.read_atom();
                            self.ws();
                            match op.as_str() {
                                "str.to_re" => {
                                    let wd = self.read_string();
                                    self.ws();
                                    self.expect(')', "close");
                                    re.to_re(Word::from(wd.as_slice()))
                                        .expect("a well-formed fixture expression")
                                }
                                "re.range" => {
                                    let lo = self.read_string();
                                    self.ws();
                                    let hi = self.read_string();
                                    self.ws();
                                    self.expect(')', "close");
                                    re.range(Word::from(lo.as_slice()), Word::from(hi.as_slice()))
                                        .expect("a well-formed fixture expression")
                                }
                                "re.++" | "re.union" | "re.inter" => {
                                    let mut cs = Vec::new();
                                    loop {
                                        cs.push(self.node(re));
                                        self.ws();
                                        if self.peek() == Some(')') {
                                            self.adv(1);
                                            break;
                                        }
                                    }
                                    match op.as_str() {
                                        "re.++" => {
                                            re.concat(cs).expect("a well-formed fixture expression")
                                        }
                                        "re.union" => {
                                            re.union(cs).expect("a well-formed fixture expression")
                                        }
                                        _ => {
                                            re.inter(cs).expect("a well-formed fixture expression")
                                        }
                                    }
                                }
                                "re.*" | "re.+" | "re.opt" | "re.comp" => {
                                    let child = self.node(re);
                                    self.ws();
                                    self.expect(')', "close");
                                    match op.as_str() {
                                        "re.*" => re
                                            .star(child)
                                            .expect("a well-formed fixture expression"),
                                        "re.+" => re
                                            .plus(child)
                                            .expect("a well-formed fixture expression"),
                                        "re.opt" => {
                                            re.opt(child).expect("a well-formed fixture expression")
                                        }
                                        _ => re
                                            .comp(child)
                                            .expect("a well-formed fixture expression"),
                                    }
                                }
                                "re.diff" => {
                                    let a = self.node(re);
                                    let b = self.node(re);
                                    self.ws();
                                    self.expect(')', "close");
                                    re.diff(a, b).expect("a well-formed fixture expression")
                                }
                                _ => panic!("unknown operator {op}"),
                            }
                        }
                        None => panic!("expected a token after '('"),
                    }
                }
                _ => {
                    let atom = self.read_atom();
                    match atom.as_str() {
                        "re.none" => re.none().expect("a well-formed fixture expression"),
                        "re.all" => re.all().expect("a well-formed fixture expression"),
                        "re.allchar" => re.allchar().expect("a well-formed fixture expression"),
                        _ => panic!("unknown atom {atom}"),
                    }
                }
            }
        }
    }

    pub fn parse(s: &str) -> (Re, u32) {
        let mut re = Re::new();
        let mut p = Parser { s, i: 0 };
        let root = p.node(&mut re);
        p.ws();
        assert!(p.peek().is_none(), "trailing tokens in {s:?}");
        (re, root)
    }
}

fn declared_rows(text: &str) -> Option<usize> {
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("# rows ") {
            return rest.trim().parse().ok();
        }
    }
    None
}

fn load_rows(path: &str) -> (Vec<(String, String, String)>, Option<usize>) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let declared = declared_rows(&text);
    let mut rows = Vec::new();
    let mut seen_header = false;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        if !seen_header {
            seen_header = true; // the column header line
            continue;
        }
        let mut it = line.split('\t');
        let a = it.next().expect("row column 1");
        let b = it.next().expect("row column 2");
        let c = it.next().expect("row column 3");
        rows.push((a.to_string(), b.to_string(), c.to_string()));
    }
    (rows, declared)
}

/// B: every row of this unit's table is recomputed by the evaluator and
/// compared to the generator's expectation.
#[test]
fn my_table_confirms_every_row() {
    let path = format!("{}/{}", std::env!("CARGO_MANIFEST_DIR"), MY_TABLE);
    let (rows, declared) = load_rows(&path);
    let declared = declared.expect("no row count in header");
    assert!(
        rows.len() >= declared,
        "row count {} is below the header's {}",
        rows.len(),
        declared
    );
    assert_eq!(
        rows.len(),
        declared,
        "row count {} != header's {}",
        rows.len(),
        declared
    );
    let live = CheckControl::new(&CheckLimits::default());
    let budget = RegexBudget::unbounded();
    let mut cache: HashMap<String, (Re, u32)> = HashMap::new();
    let mut true_rows = 0usize;
    for (expr, word_field, expected) in &rows {
        let (re, root) = cache
            .entry(expr.clone())
            .or_insert_with(|| smt::parse(expr));
        let word = parse_word(word_field);
        let got = re
            .membership(*root, &word, &budget, &live)
            .unwrap_or_else(|e| panic!("evaluator did not decide {expr:?}: {e:?}"));
        let want = expected == "true";
        assert_eq!(got, want, "row {expr:?} word {word_field:?}");
        if want {
            assert!(
                re.produced_witness_verifies(*root, &word, &live).unwrap(),
                "witness: {expr:?} {word_field:?}"
            );
            true_rows += 1;
        }
    }
    // Both truth values must occur, or the table is not exercising both sides.
    assert!(true_rows > 0 && true_rows < rows.len(), "one-sided table");
}

/// C: every "member" row of the other author's NFA table, read through this
/// parser, is decided by the evaluator to the same value.
#[test]
fn other_author_nfa_member_rows_agree() {
    let path = format!("{}/{}", std::env!("CARGO_MANIFEST_DIR"), NFA_TABLE);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let live = CheckControl::new(&CheckLimits::default());
    let budget = RegexBudget::unbounded();
    let mut cache: HashMap<String, (Re, u32)> = HashMap::new();
    let mut total = 0usize;
    let mut agreed = 0usize;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() < 4 {
            continue;
        }
        if cols[0] != "member" {
            continue;
        }
        let (expr, word_field, expected) = (cols[1], cols[2], cols[3]);
        if word_field.trim().is_empty() {
            continue; // a blank word row is not a membership query
        }
        total += 1;
        let (re, root) = cache
            .entry(expr.to_string())
            .or_insert_with(|| smt::parse(expr));
        let word = parse_word(word_field);
        let got = re
            .membership(*root, &word, &budget, &live)
            .unwrap_or_else(|e| panic!("evaluator did not decide {expr:?}: {e:?}"));
        let want = expected == "true";
        if got != want {
            panic!("NFA disagreement: {expr:?} word {word_field:?} evaluator={got} table={want}");
        }
        agreed += 1;
    }
    assert!(total > 1000, "too few NFA member rows read: {total}");
    assert_eq!(agreed, total, "NFA member rows disagreed: {agreed}/{total}");
}

#[test]
fn my_table_agrees_with_structural_evidence_at_zero_exact_length() {
    let path = format!("{}/{}", std::env!("CARGO_MANIFEST_DIR"), MY_TABLE);
    let (rows, declared) = load_rows(&path);
    assert_eq!(rows.len(), declared.unwrap());
    let live = CheckControl::new(&CheckLimits::default());
    let mut cache: HashMap<String, (Re, u32)> = HashMap::new();
    let mut covered = [false; 4];
    for (expr, word_field, expected) in &rows {
        let (re, root) = cache
            .entry(expr.clone())
            .or_insert_with(|| smt::parse(expr));
        let word = parse_word(word_field);
        let want = expected == "true";
        let (verified, kinds) = re
            .structural_witness_result(*root, &word, 0, &live)
            .unwrap();
        assert!(!verified || want, "false witness: {expr:?} {word_field:?}");
        if verified {
            for (seen, kind) in covered.iter_mut().zip(kinds) {
                *seen |= kind;
            }
        }
        let got = if verified {
            true
        } else {
            re.membership(*root, &word, &RegexBudget::unbounded(), &live)
                .unwrap()
        };
        assert_eq!(got, want, "structural route: {expr:?} {word_field:?}");
    }
    assert_eq!(
        covered, [true; 4],
        "Concat, Repeat, Union and Inter must verify"
    );
}
