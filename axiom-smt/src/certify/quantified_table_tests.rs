//! Table-driven check of the universal-instance kernel against the instance
//! vectors: every expected instance is accepted and every planted wrong claim
//! is refused, built through the same fixture builder as the by-hand cases.
//! The table is read from the fixture directory; a malformed row, a row count
//! other than the header's or below the table's minimum, or a row whose solver
//! cells do not show the claims it makes, fails the test.

use std::collections::HashMap;

use crate::certify::quantified::{
    check_universal_instance, ClaimNode, FreshSymbol, InstanceBudget, QuantifiedChecker,
    QuantifiedStep, Refusal, SkolemClaim, UniversalInstanceClaim, Verdict, Witness,
};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CheckLimits, QuerySnapshot};
use crate::session::Session;
use crate::term::quantified::{OriginalBinderLocation, OriginalKind, OriginalRootId};
use crate::term::{Declaration, Operator, Sort};

// --- S-Expression parsing ---------------------------------------------------

enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

struct Parser<'a> {
    text: &'a str,
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str) -> Self {
        Self { text, pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.text.len()
            && matches!(self.text.as_bytes()[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<char> {
        self.text[self.pos..].chars().next()
    }

    fn parse(&mut self) -> Result<SExpr, String> {
        self.skip_ws();
        let c = self
            .peek()
            .ok_or_else(|| format!("unexpected end in {:?}", &self.text))?;
        if c == '(' {
            self.pos += 1;
            let mut items = Vec::new();
            loop {
                self.skip_ws();
                let c = self
                    .peek()
                    .ok_or_else(|| format!("unbalanced ( in {:?}", self.text))?;
                if c == ')' {
                    self.pos += 1;
                    return Ok(SExpr::List(items));
                }
                if c == '(' {
                    items.push(self.parse()?);
                } else {
                    items.push(self.parse_atom()?);
                }
            }
        } else if c == ')' {
            Err(format!("unexpected ) in {:?}", self.text))
        } else {
            self.parse_atom()
        }
    }

    fn parse_atom(&mut self) -> Result<SExpr, String> {
        self.skip_ws();
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '(' || c == ')' {
                break;
            }
            self.pos += 1;
        }
        if self.pos == start {
            return Err(format!("empty atom in {:?}", self.text));
        }
        Ok(SExpr::Atom(self.text[start..self.pos].to_string()))
    }
}

fn parse_smt(text: &str) -> Result<SExpr, String> {
    let mut p = Parser::new(text);
    let expr = p.parse()?;
    p.skip_ws();
    if p.pos != text.len() {
        return Err(format!("trailing text in {text:?}"));
    }
    Ok(expr)
}

// --- the fixture: the table's symbols ---------------------------------------

struct TableFixture {
    seed: QuerySnapshot,
    u: Sort,
    v: Sort,
    ca: Declaration,
    cb: Declaration,
    cv: Declaration,
    f: Declaration,
    g: Declaration,
    p: Declaration,
    q: Declaration,
    qv: Declaration,
    wu: Declaration,
    wv: Declaration,
}

impl TableFixture {
    fn new() -> Self {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let ca = session.declare("ca", &[], u).unwrap();
        let cb = session.declare("cb", &[], u).unwrap();
        let cv = session.declare("cv", &[], v).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let g = session.declare("g", &[u, v], u).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let q = session.declare("q", &[u, u], session.bool_sort()).unwrap();
        let qv = session.declare("qv", &[u, v], session.bool_sort()).unwrap();
        // The wrong instances' stand-in constants (an unsubstituted variable
        // appears as a fresh constant of the block variable's sort).
        let wu = session.declare("wu", &[], u).unwrap();
        let wv = session.declare("wv", &[], v).unwrap();
        let guard = session.declare("guard", &[], session.bool_sort()).unwrap();
        let yes = session.bool_const(true).unwrap();
        session.assert(yes, None).unwrap();
        session.assert(yes, None).unwrap();
        let guard_term = session.apply(guard, &[]).unwrap();
        let seed = session
            .prepare_query(&[guard_term, guard_term], CheckLimits::default())
            .unwrap();
        Self {
            seed,
            u,
            v,
            ca,
            cb,
            cv,
            f,
            g,
            p,
            q,
            qv,
            wu,
            wv,
        }
    }

    fn bool(&self) -> Sort {
        self.seed.bool_sort()
    }

    fn sort_of(&self, name: &str) -> Result<Sort, String> {
        match name {
            "U" => Ok(self.u),
            "V" => Ok(self.v),
            _ => Err(format!("unknown sort {name}")),
        }
    }

    /// The declaration and sort of a named constant (ca, cb, cv, or a wrong
    /// instance's stand-in wu or wv).
    fn constant(&self, name: &str) -> Result<(Declaration, Sort), String> {
        match name {
            "ca" => Ok((self.ca, self.u)),
            "cb" => Ok((self.cb, self.u)),
            "cv" => Ok((self.cv, self.v)),
            "wu" => Ok((self.wu, self.u)),
            "wv" => Ok((self.wv, self.v)),
            _ => Err(format!("unknown constant {name}")),
        }
    }

    /// The operator and result sort of a named application (function,
    /// predicate, connective, or equality).
    fn application(&self, name: &str, _args: &[SExpr]) -> Result<(Operator, Sort), String> {
        match name {
            "and" => Ok((Operator::And, self.bool())),
            "or" => Ok((Operator::Or, self.bool())),
            "not" => Ok((Operator::Not, self.bool())),
            "=>" | "implies" => Ok((Operator::Implies, self.bool())),
            "=" => Ok((Operator::Equal, self.bool())),
            "f" => Ok((Operator::Apply(self.f), self.u)),
            "g" => Ok((Operator::Apply(self.g), self.u)),
            "p" => Ok((Operator::Apply(self.p), self.bool())),
            "q" => Ok((Operator::Apply(self.q), self.bool())),
            "qv" => Ok((Operator::Apply(self.qv), self.bool())),
            _ => Err(format!("unknown operator {name}")),
        }
    }

    fn capture(
        &self,
        build: impl FnOnce(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode,
    ) -> (QuerySnapshot, OriginalRootId) {
        let control = crate::check_control::CheckControl::new(&CheckLimits::default());
        let mut builder = QuantifiedFixtureBuilder::new(&self.seed).unwrap();
        let root = build(&mut builder);
        let assertion_id = self.seed.assertions()[0].id;
        builder.assertion(assertion_id, root).unwrap();
        let snapshot = builder.finish(&control).unwrap();
        let root_id = snapshot
            .original_view()
            .unwrap()
            .assertion(assertion_id)
            .expect("the captured assertion is present")
            .source
            .expect("a captured assertion has a root identity");
        (snapshot, root_id)
    }
}

// --- assertion builder: SMT-LIB -> fixture builder ---------------------------

/// Build the captured assertion from an SMT-LIB term. The binder stack is
/// outermost-first; a bound name resolves to its de Bruijn index (zero is the
/// innermost binder in scope).
struct AssertionBuilder<'a> {
    fixture: &'a TableFixture,
    stack: Vec<(String, Sort)>,
}

impl<'a> AssertionBuilder<'a> {
    fn bound(&self, name: &str) -> Option<(Sort, u32)> {
        for (index, (bound_name, sort)) in self.stack.iter().rev().enumerate() {
            if bound_name == name {
                return Some((*sort, index as u32));
            }
        }
        None
    }

    fn env(&self) -> Vec<Sort> {
        self.stack.iter().map(|(_, s)| *s).collect()
    }

    fn build(
        &mut self,
        b: &mut QuantifiedFixtureBuilder<'_>,
        s: &SExpr,
    ) -> Result<FixtureNode, String> {
        match s {
            SExpr::Atom(name) => {
                if let Some((_, index)) = self.bound(name) {
                    let env = self.env();
                    b.bound(&env, index)
                        .map_err(|e| format!("bound {name}: {e:?}"))
                } else {
                    let (decl, sort) = self.fixture.constant(name)?;
                    b.ground(Operator::Apply(decl), sort, &[])
                        .map_err(|e| format!("const {name}: {e:?}"))
                }
            }
            SExpr::List(items) => {
                let head = match items.first().expect("a list has a head") {
                    SExpr::Atom(name) => name.clone(),
                    _ => return Err("a compound head is not SMT-LIB".into()),
                };
                if head == "forall" || head == "exists" {
                    if items.len() != 3 {
                        return Err(format!("quantifier needs 2 args, got {}", items.len() - 1));
                    }
                    let kind = if head == "forall" {
                        OriginalKind::Forall
                    } else {
                        OriginalKind::Exists
                    };
                    let binder_entries = parse_binders(&items[1], self.fixture)?;
                    let outer = self.env();
                    for entry in &binder_entries {
                        self.stack.push(entry.clone());
                    }
                    let body = self.build(b, &items[2])?;
                    for _ in 0..binder_entries.len() {
                        self.stack.pop();
                    }
                    let binder_sorts: Vec<Sort> = binder_entries.iter().map(|(_, s)| *s).collect();
                    b.quantifier(&outer, kind, &binder_sorts, body)
                        .map_err(|e| format!("quantifier {head}: {e:?}"))
                } else {
                    let args: Vec<FixtureNode> = items[1..]
                        .iter()
                        .map(|a| self.build(b, a))
                        .collect::<Result<Vec<_>, _>>()?;
                    let (operator, sort) = self.fixture.application(&head, &items[1..])?;
                    b.ground(operator, sort, &args)
                        .map_err(|e| format!("app {head}: {e:?}"))
                }
            }
        }
    }
}

fn parse_binders(s: &SExpr, fixture: &TableFixture) -> Result<Vec<(String, Sort)>, String> {
    let list = match s {
        SExpr::List(items) => items,
        _ => return Err("the binder list must be a list".into()),
    };
    let mut out = Vec::new();
    for binder in list {
        let pair = match binder {
            SExpr::List(items) if items.len() == 2 => items,
            _ => return Err("each binder is (name sort)".into()),
        };
        let name = match &pair[0] {
            SExpr::Atom(name) => name.clone(),
            _ => return Err("the binder name is not an atom".into()),
        };
        let sort_name = match &pair[1] {
            SExpr::Atom(name) => name.clone(),
            _ => return Err("the binder sort is not an atom".into()),
        };
        out.push((name, fixture.sort_of(&sort_name)?));
    }
    Ok(out)
}

// --- instance builder: SMT-LIB -> ClaimNode ----------------------------------

/// Build a claimed instance (or a vector term) as a `ClaimNode`. The binder
/// stack is the instance's own binders (the block's binders are gone after
/// substitution); a bound name resolves to its de Bruijn index within it. A
/// witness name `sk<i>` is fresh identity `i`, of the sort the list gives.
struct InstanceBuilder<'a> {
    fixture: &'a TableFixture,
    stack: Vec<(String, Sort)>,
    witnesses: &'a [(String, Sort)],
}

impl<'a> InstanceBuilder<'a> {
    fn bound(&self, name: &str) -> Option<(Sort, u32)> {
        for (index, (bound_name, sort)) in self.stack.iter().rev().enumerate() {
            if bound_name == name {
                return Some((*sort, index as u32));
            }
        }
        None
    }

    /// The fresh identity and sort of a witness name.
    fn witness(&self, name: &str) -> Option<(FreshSymbol, Sort)> {
        let (_, sort) = self.witnesses.iter().find(|(witness, _)| witness == name)?;
        let symbol = name.strip_prefix("sk")?.parse::<u32>().ok()?;
        Some((FreshSymbol(symbol), *sort))
    }

    fn build(&mut self, s: &SExpr) -> Result<ClaimNode, String> {
        match s {
            SExpr::Atom(name) => {
                if let Some((sort, index)) = self.bound(name) {
                    Ok(ClaimNode::Bound { index, sort })
                } else if let Some((symbol, sort)) = self.witness(name) {
                    Ok(ClaimNode::Fresh {
                        symbol,
                        sort,
                        arguments: Box::new([]),
                    })
                } else {
                    let (decl, sort) = self.fixture.constant(name)?;
                    Ok(ClaimNode::Ground {
                        operator: Operator::Apply(decl),
                        sort,
                        arguments: Box::new([]),
                    })
                }
            }
            SExpr::List(items) => {
                let head = match items.first().expect("a list has a head") {
                    SExpr::Atom(name) => name.clone(),
                    _ => return Err("a compound head is not SMT-LIB".into()),
                };
                if head == "forall" || head == "exists" {
                    if items.len() != 3 {
                        return Err("a quantifier needs 2 args".into());
                    }
                    let binder_entries = parse_binders(&items[1], self.fixture)?;
                    for entry in &binder_entries {
                        self.stack.push(entry.clone());
                    }
                    let body = self.build(&items[2])?;
                    for _ in 0..binder_entries.len() {
                        self.stack.pop();
                    }
                    let binders: Vec<Sort> = binder_entries.iter().map(|(_, s)| *s).collect();
                    if head == "forall" {
                        Ok(ClaimNode::Forall {
                            binders: binders.into_boxed_slice(),
                            body: Box::new(body),
                        })
                    } else {
                        Ok(ClaimNode::Exists {
                            binders: binders.into_boxed_slice(),
                            body: Box::new(body),
                        })
                    }
                } else {
                    let arguments: Vec<ClaimNode> = items[1..]
                        .iter()
                        .map(|a| self.build(a))
                        .collect::<Result<Vec<_>, _>>()?;
                    if let Some((symbol, sort)) = self.witness(&head) {
                        return Ok(ClaimNode::Fresh {
                            symbol,
                            sort,
                            arguments: arguments.into_boxed_slice(),
                        });
                    }
                    let (operator, sort) = self.fixture.application(&head, &items[1..])?;
                    Ok(ClaimNode::Ground {
                        operator,
                        sort,
                        arguments: arguments.into_boxed_slice(),
                    })
                }
            }
        }
    }
}

// --- the table ---------------------------------------------------------------

/// The fewest rows the table may hold.
const MINIMUM_ROWS: usize = 200;

struct Row {
    id: String,
    assertion: String,
    vector: String,
    expected: String,
    wrong_kind: String,
    wrong_vector: String,
    wrong: String,
    cvc5_expected: String,
    z3_expected: String,
    cvc5_wrong: String,
    z3_wrong: String,
}

fn read_table() -> Result<(usize, Vec<Row>), String> {
    let path = format!(
        "{}/tests/fixtures/quantified-instances/instances.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).map_err(|e| format!("reading {path}: {e}"))?;
    let mut declared_rows: Option<usize> = None;
    let mut columns: Option<Vec<String>> = None;
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') {
            if let Some(rest) = line.strip_prefix("# rows ") {
                declared_rows = Some(
                    rest.trim()
                        .parse::<usize>()
                        .map_err(|e| format!("the header's row count is not a number: {e}"))?,
                );
            }
            continue;
        }
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let Some(columns) = &columns else {
            columns = Some(fields.iter().map(|field| field.to_string()).collect());
            continue;
        };
        if fields.len() != columns.len() {
            return Err(format!(
                "a row has {} fields, not {}",
                fields.len(),
                columns.len()
            ));
        }
        let get = |name: &str| -> Result<String, String> {
            columns
                .iter()
                .position(|column| column == name)
                .map(|index| fields[index].to_string())
                .ok_or_else(|| format!("the table has no column {name}"))
        };
        rows.push(Row {
            id: get("id")?,
            assertion: get("assertion")?,
            vector: get("vector")?,
            expected: get("expected")?,
            wrong_kind: get("wrong_kind")?,
            wrong_vector: get("wrong_vector")?,
            wrong: get("wrong")?,
            cvc5_expected: get("cvc5_expected")?,
            z3_expected: get("z3_expected")?,
            cvc5_wrong: get("cvc5_wrong")?,
            z3_wrong: get("z3_wrong")?,
        });
    }
    let declared = declared_rows.ok_or("the header has no row count")?;
    Ok((declared, rows))
}

// --- the test ----------------------------------------------------------------

/// The vector cell: one list of closed terms in de Bruijn order.
fn parse_vector(fixture: &TableFixture, text: &str) -> Result<Vec<ClaimNode>, String> {
    let SExpr::List(items) = parse_smt(text)? else {
        return Err(format!("the vector {text:?} is not a list"));
    };
    items
        .iter()
        .map(|item| {
            InstanceBuilder {
                fixture,
                stack: Vec::new(),
                witnesses: &[],
            }
            .build(item)
        })
        .collect()
}

fn parse_instance(fixture: &TableFixture, text: &str) -> Result<ClaimNode, String> {
    InstanceBuilder {
        fixture,
        stack: Vec::new(),
        witnesses: &[],
    }
    .build(&parse_smt(text)?)
}

/// The solver cells must show what the row claims: both solvers refute the
/// negated expected instance, and at least one finds a model of the assertion
/// with the planted wrong instance false.
fn check_solver_cells(row: &Row) -> Result<(), String> {
    if (row.cvc5_expected.as_str(), row.z3_expected.as_str()) != ("unsat", "unsat") {
        return Err(format!(
            "row {}: the expected instance is not confirmed by both solvers",
            row.id
        ));
    }
    let shown = match row.wrong_kind.as_str() {
        "unsubstituted" | "wrong_term" => row.cvc5_wrong == "sat" || row.z3_wrong == "sat",
        "ill_sorted" => row.wrong == "-" && row.cvc5_wrong == "-" && row.z3_wrong == "-",
        kind => return Err(format!("row {}: unknown wrong kind {kind}", row.id)),
    };
    if !shown {
        return Err(format!(
            "row {}: the planted wrong claim is not shown wrong",
            row.id
        ));
    }
    Ok(())
}

fn run_row(fixture: &TableFixture, row: &Row) -> Result<(), String> {
    check_solver_cells(row)?;
    // Build the assertion through the fixture builder.
    let assertion = parse_smt(&row.assertion)?;
    let (snapshot, root_id) = fixture.capture(|b| {
        AssertionBuilder {
            fixture,
            stack: Vec::new(),
        }
        .build(b, &assertion)
        .unwrap()
    });
    let assertion_id = snapshot.assertions()[0].id;
    let control = crate::check_control::CheckControl::new(&CheckLimits::default());
    let budget = InstanceBudget::default();
    let check = |vector: Vec<ClaimNode>, claimed: ClaimNode| {
        let claim = UniversalInstanceClaim {
            assertion_id,
            block: OriginalBinderLocation {
                root: root_id,
                path: Box::new([]),
            },
            vector: vector.into_boxed_slice(),
            claimed,
        };
        check_universal_instance(&snapshot, &claim, &budget, &control)
    };

    // The expected instance is accepted.
    let vector = parse_vector(fixture, &row.vector)?;
    let expected = parse_instance(fixture, &row.expected)?;
    match check(vector.clone(), expected.clone()) {
        Verdict::Accepted => {}
        verdict => {
            return Err(format!(
                "row {}: expected accepted, got {verdict:?}",
                row.id
            ));
        }
    }

    // The planted wrong claim is refused: a wrong instance as a differing
    // conclusion, an ill-sorted vector as a sort mismatch.
    let verdict = if row.wrong_kind == "ill_sorted" {
        check(parse_vector(fixture, &row.wrong_vector)?, expected)
    } else {
        if row.wrong_vector != row.vector {
            return Err(format!(
                "row {}: a wrong instance changes the vector",
                row.id
            ));
        }
        check(vector, parse_instance(fixture, &row.wrong)?)
    };
    let refused = matches!(
        (&verdict, row.wrong_kind.as_str()),
        (Verdict::Refused(Refusal::SortMismatch { .. }), "ill_sorted")
            | (
                Verdict::Refused(Refusal::ConclusionDiffers { .. }),
                "unsubstituted" | "wrong_term"
            )
    );
    if !refused {
        return Err(format!(
            "row {}: the {} claim should be refused, got {verdict:?}",
            row.id, row.wrong_kind
        ));
    }
    Ok(())
}

#[test]
fn table_rows_are_checked() {
    let fixture = TableFixture::new();
    let (declared, rows) = read_table().expect("the table is well formed");
    assert_eq!(rows.len(), declared, "the table's rows against its header");
    assert!(
        rows.len() >= MINIMUM_ROWS,
        "the table has {} rows, below {MINIMUM_ROWS}",
        rows.len()
    );
    for row in &rows {
        run_row(&fixture, row).unwrap_or_else(|e| panic!("{e}"));
    }
}

// --- the Skolem table --------------------------------------------------------

/// A row of a table read by its column names, from column to cell.
type NamedRow = HashMap<String, String>;

/// A table read by its column names: the header's row count and its rows.
fn read_named_table(relative: &str) -> Result<(usize, Vec<NamedRow>), String> {
    let path = format!("{}/{relative}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(&path).map_err(|e| format!("reading {path}: {e}"))?;
    let mut declared_rows: Option<usize> = None;
    let mut columns: Option<Vec<String>> = None;
    let mut rows = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("# rows ") {
            declared_rows = Some(
                rest.trim()
                    .parse::<usize>()
                    .map_err(|e| format!("the header's row count is not a number: {e}"))?,
            );
            continue;
        }
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let Some(columns) = &columns else {
            columns = Some(fields.iter().map(|field| field.to_string()).collect());
            continue;
        };
        if fields.len() != columns.len() {
            return Err(format!(
                "a row has {} fields, not {}",
                fields.len(),
                columns.len()
            ));
        }
        rows.push(
            columns
                .iter()
                .cloned()
                .zip(fields.iter().map(|field| field.to_string()))
                .collect(),
        );
    }
    let declared = declared_rows.ok_or("the header has no row count")?;
    Ok((declared, rows))
}

fn cell<'r>(row: &'r NamedRow, column: &str) -> Result<&'r str, String> {
    row.get(column)
        .map(String::as_str)
        .ok_or_else(|| format!("the table has no column {column}"))
}

fn parse_numbers(text: &str) -> Result<Box<[u32]>, String> {
    let SExpr::List(items) = parse_smt(text)? else {
        return Err(format!("{text:?} is not a list"));
    };
    items
        .iter()
        .map(|item| match item {
            SExpr::Atom(number) => number.parse::<u32>().map_err(|e| format!("{number}: {e}")),
            SExpr::List(_) => Err(format!("{text:?} holds a list")),
        })
        .collect()
}

/// Each witness's name and result sort, in de Bruijn order.
type WitnessNames = Vec<(String, Sort)>;

/// The witness cell: `(name (argument sorts) result (dependencies))` for each
/// variable in de Bruijn order; the name `sk<i>` is fresh identity `i`.
fn parse_witnesses(
    fixture: &TableFixture,
    text: &str,
) -> Result<(Vec<Witness>, WitnessNames), String> {
    let SExpr::List(items) = parse_smt(text)? else {
        return Err(format!("the witnesses {text:?} are not a list"));
    };
    let mut witnesses = Vec::new();
    let mut names = Vec::new();
    for item in items {
        let SExpr::List(parts) = item else {
            return Err("a witness is a list".into());
        };
        let [SExpr::Atom(name), SExpr::List(sorts), SExpr::Atom(result), dependencies] = &parts[..]
        else {
            return Err(format!("a witness has four parts in {text:?}"));
        };
        let symbol = name
            .strip_prefix("sk")
            .and_then(|number| number.parse::<u32>().ok())
            .ok_or_else(|| format!("bad witness name {name}"))?;
        let arguments = sorts
            .iter()
            .map(|sort| match sort {
                SExpr::Atom(sort) => fixture.sort_of(sort),
                SExpr::List(_) => Err("a sort is an atom".into()),
            })
            .collect::<Result<Box<[Sort]>, String>>()?;
        let result = fixture.sort_of(result)?;
        let SExpr::List(dependencies) = dependencies else {
            return Err("the dependencies are a list".into());
        };
        let dependencies = dependencies
            .iter()
            .map(|number| match number {
                SExpr::Atom(number) => number.parse::<u32>().map_err(|e| format!("{e}")),
                SExpr::List(_) => Err("a dependency is a number".into()),
            })
            .collect::<Result<Box<[u32]>, String>>()?;
        names.push((name.clone(), result));
        witnesses.push(Witness {
            symbol: FreshSymbol(symbol),
            dependencies,
            arguments,
            result,
        });
    }
    Ok((witnesses, names))
}

fn skolem_claim(
    fixture: &TableFixture,
    assertion_id: crate::session::AssertionId,
    root: OriginalRootId,
    path: &str,
    witnesses: &str,
    conclusion: &str,
) -> Result<SkolemClaim, String> {
    let (witnesses, names) = parse_witnesses(fixture, witnesses)?;
    let claimed = InstanceBuilder {
        fixture,
        stack: Vec::new(),
        witnesses: &names,
    }
    .build(&parse_smt(conclusion)?)?;
    Ok(SkolemClaim {
        assertion_id,
        block: OriginalBinderLocation {
            root,
            path: parse_numbers(path)?,
        },
        witnesses: witnesses.into_boxed_slice(),
        claimed,
    })
}

/// Both solvers decide the original and the Skolemized assertion alike and
/// refute the Skolemized assertion with the original negated.
fn check_equisatisfiable(row: &NamedRow) -> Result<(), String> {
    for solver in ["cvc5", "z3"] {
        let original = cell(row, &format!("{solver}_original"))?;
        let conclusion = cell(row, &format!("{solver}_conclusion"))?;
        let entails = cell(row, &format!("{solver}_entails"))?;
        if !matches!(original, "sat" | "unsat") || original != conclusion || entails != "unsat" {
            return Err(format!(
                "row {}: {solver} does not show the pair equisatisfiable",
                cell(row, "id")?
            ));
        }
    }
    Ok(())
}

fn run_skolem_row(fixture: &TableFixture, row: &NamedRow) -> Result<(), String> {
    let id = cell(row, "id")?;
    check_equisatisfiable(row)?;
    let assertion = parse_smt(cell(row, "assertion")?)?;
    let (snapshot, root_id) = fixture.capture(|b| {
        AssertionBuilder {
            fixture,
            stack: Vec::new(),
        }
        .build(b, &assertion)
        .unwrap()
    });
    let assertion_id = snapshot.assertions()[0].id;
    let control = crate::check_control::CheckControl::new(&CheckLimits::default());
    let step = |claim| {
        QuantifiedChecker::new(&snapshot).step(
            QuantifiedStep::SkolemWitness(claim),
            &InstanceBudget::default(),
            &control,
        )
    };
    let claim = skolem_claim(
        fixture,
        assertion_id,
        root_id,
        cell(row, "path")?,
        cell(row, "witnesses")?,
        cell(row, "conclusion")?,
    )?;
    if let Err(verdict) = step(claim) {
        return Err(format!("row {id}: expected accepted, got {verdict:?}"));
    }
    let wrong = skolem_claim(
        fixture,
        assertion_id,
        root_id,
        cell(row, "wrong_path")?,
        cell(row, "wrong_witnesses")?,
        cell(row, "wrong_conclusion")?,
    )?;
    let kind = cell(row, "wrong_kind")?;
    let verdict = step(wrong);
    let refused = matches!(
        (&verdict, kind),
        (
            Err(Verdict::Refused(Refusal::WrongDependencies { .. })),
            "constant_witness"
        ) | (Err(Verdict::Refused(Refusal::PolarityMismatch)), "reversed")
            | (
                Err(Verdict::Refused(Refusal::ConclusionDiffers { .. })),
                "wrong_occurrence"
            )
    );
    if !refused {
        return Err(format!(
            "row {id}: the {kind} step should be refused, got {verdict:?}"
        ));
    }
    Ok(())
}

#[test]
fn skolem_table_rows_are_checked() {
    let fixture = TableFixture::new();
    let (declared, rows) = read_named_table("tests/fixtures/quantified-skolem/pairs.tsv")
        .expect("the table is well formed");
    assert_eq!(rows.len(), declared, "the table's rows against its header");
    assert!(
        rows.len() >= MINIMUM_ROWS,
        "the table has {} rows, below {MINIMUM_ROWS}",
        rows.len()
    );
    for kind in ["constant_witness", "reversed", "wrong_occurrence"] {
        assert!(
            rows.iter()
                .any(|row| row.get("wrong_kind").map(String::as_str) == Some(kind)),
            "no {kind} row"
        );
    }
    for row in &rows {
        run_skolem_row(&fixture, row).unwrap_or_else(|e| panic!("{e}"));
    }
}
