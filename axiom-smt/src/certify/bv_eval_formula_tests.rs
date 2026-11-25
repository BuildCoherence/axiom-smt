//! The kernel, run over every row of the pinned formula table, using a reader for the formula
//! column written here. The reader parses each formula into the kernel's node table and then:
//! for every `sat` row, the table's witness evaluates to true; for every row, the number of
//! assignments (enumerated over all values of the variables) that the kernel calls true equals
//! the `count` column (0 for unsat rows). The solver reader is not used.

use super::super::*;
use super::control;
use std::collections::HashMap;

const FORMULAS: &str = include_str!("../../tests/fixtures/bv/formulas.tsv");

#[derive(Debug, PartialEq)]
enum Token {
    Open,
    Close,
    Atom(String),
}

fn tokenize(source: &str) -> Vec<Token> {
    let mut tokens: Vec<Token> = Vec::new();
    let mut chars = source.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c.is_whitespace() {
            chars.next();
            continue;
        }
        match c {
            '(' => {
                tokens.push(Token::Open);
                chars.next();
            }
            ')' => {
                tokens.push(Token::Close);
                chars.next();
            }
            _ => {
                let mut atom = String::new();
                while let Some(&d) = chars.peek() {
                    if d.is_whitespace() || d == '(' || d == ')' {
                        break;
                    }
                    atom.push(d);
                    chars.next();
                }
                tokens.push(Token::Atom(atom));
            }
        }
    }
    tokens
}

struct Parse<'a> {
    toks: &'a [Token],
    i: usize,
}

impl<'a> Parse<'a> {
    fn peek(&self) -> Option<&'a Token> {
        self.toks.get(self.i)
    }
    fn bump(&mut self) -> Option<&'a Token> {
        let token = self.toks.get(self.i);
        self.i += 1;
        token
    }
    fn expect_close(&mut self, source: &str) {
        match self.bump() {
            Some(Token::Close) => {}
            other => panic!("expected ')' in {source:?} but got {other:?}"),
        }
    }
    fn atom(&mut self, source: &str) -> String {
        match self.bump() {
            Some(Token::Atom(atom)) => atom.clone(),
            other => panic!("expected an atom in {source:?} but got {other:?}"),
        }
    }
}

/// A node table under construction, with the variable nodes at the front and the variable map.
struct Build {
    nodes: Vec<BvNode>,
    values: Vec<Option<Value>>,
    vars: Vec<(String, u32, u32)>,
    var_map: HashMap<String, u32>,
    root: u32,
    total_bits: u32,
}

impl Build {
    fn push_node(&mut self, node: BvNode) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(node);
        self.values.push(None);
        index
    }
}

fn width_of(sort: &BvSort) -> u32 {
    match sort {
        BvSort::BitVec { width } => *width,
        BvSort::Boolean => panic!("a Boolean carries no width"),
    }
}

fn build_op(op: &str, args: &[(u32, BvSort)], build: &mut Build) -> (u32, BvSort) {
    let arg_indices: Vec<u32> = args.iter().map(|arg| arg.0).collect();
    match op {
        "bvneg" => {
            let width = width_of(&args[0].1);
            let index = build.push_node(BvNode::op(
                BvKind::BvNeg,
                BvSort::BitVec { width },
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::BitVec { width })
        }
        "bvadd" | "bvsub" | "bvmul" => {
            let kind = match op {
                "bvadd" => BvKind::BvAdd,
                "bvsub" => BvKind::BvSub,
                _ => BvKind::BvMul,
            };
            let width = width_of(&args[0].1);
            let index = build.push_node(BvNode::op(
                kind,
                BvSort::BitVec { width },
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::BitVec { width })
        }
        "bvnego" | "bvuaddo" | "bvsaddo" | "bvusubo" | "bvssubo" | "bvumulo" | "bvsmulo"
        | "bvsdivo" | "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt"
        | "bvsge" => {
            let kind = match op {
                "bvnego" => BvKind::BvNegO,
                "bvuaddo" => BvKind::BvUAddO,
                "bvsaddo" => BvKind::BvSAddO,
                "bvusubo" => BvKind::BvUSubO,
                "bvssubo" => BvKind::BvSSubO,
                "bvumulo" => BvKind::BvUMulO,
                "bvsmulo" => BvKind::BvSMulO,
                "bvsdivo" => BvKind::BvSDivO,
                "bvult" => BvKind::BvUlt,
                "bvule" => BvKind::BvUle,
                "bvugt" => BvKind::BvUgt,
                "bvuge" => BvKind::BvUge,
                "bvslt" => BvKind::BvSlt,
                "bvsle" => BvKind::BvSle,
                "bvsgt" => BvKind::BvSgt,
                _ => BvKind::BvSge,
            };
            let index = build.push_node(BvNode::op(
                kind,
                BvSort::Boolean,
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::Boolean)
        }
        "=" | "distinct" => {
            let kind = if op == "=" {
                BvKind::Equal
            } else {
                BvKind::Distinct
            };
            let index = build.push_node(BvNode::op(
                kind,
                BvSort::Boolean,
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::Boolean)
        }
        "not" => {
            let index = build.push_node(BvNode::op(
                BvKind::Not,
                BvSort::Boolean,
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::Boolean)
        }
        "and" | "or" | "xor" => {
            let kind = match op {
                "and" => BvKind::And,
                "or" => BvKind::Or,
                _ => BvKind::Xor,
            };
            let index = build.push_node(BvNode::op(
                kind,
                BvSort::Boolean,
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::Boolean)
        }
        "=>" => {
            let index = build.push_node(BvNode::op(
                BvKind::Implies,
                BvSort::Boolean,
                &arg_indices,
                BvPayload::None,
            ));
            (index, BvSort::Boolean)
        }
        "ite" => {
            // cond (Boolean), then (sort S), else (sort S); the result is S.
            let result_sort = args[1].1;
            let index = build.push_node(BvNode::op(
                BvKind::Ite,
                result_sort,
                &arg_indices,
                BvPayload::None,
            ));
            (index, result_sort)
        }
        other => panic!("unknown operator {other:?} in the formula language"),
    }
}

fn parse_term(build: &mut Build, parse: &mut Parse, source: &str) -> (u32, BvSort) {
    match parse.peek() {
        Some(Token::Open) => {
            parse.bump();
            match parse.bump() {
                Some(Token::Atom(first)) => {
                    if first == "_" {
                        // A constant: (_ bv<V> <W>)
                        let value_str = parse.atom(source);
                        let value: u64 = value_str
                            .strip_prefix("bv")
                            .expect("a constant is (_ bv<V> <W>)")
                            .parse()
                            .expect("constant value");
                        let width: u32 = parse.atom(source).parse().expect("constant width");
                        parse.expect_close(source);
                        let index =
                            build.push_node(BvNode::constant(width, &Word::from_u64(width, value)));
                        return (index, BvSort::BitVec { width });
                    }
                    let operator = first.clone();
                    let mut args: Vec<(u32, BvSort)> = Vec::new();
                    loop {
                        if let Some(Token::Close) = parse.peek() {
                            parse.bump();
                            break;
                        }
                        args.push(parse_term(build, parse, source));
                    }
                    build_op(&operator, &args, build)
                }
                other => panic!("expected an atom or _ inside a list in {source:?}: {other:?}"),
            }
        }
        Some(Token::Atom(name)) => {
            parse.bump();
            let index = build
                .var_map
                .get(name)
                .copied()
                .expect("an unbound variable");
            let (_, _, width) = build
                .vars
                .iter()
                .find(|(n, _, _)| n == name)
                .expect("a bound variable");
            (index, BvSort::BitVec { width: *width })
        }
        other => panic!("expected a term in {source:?} but got {other:?}"),
    }
}

fn parse_formula(formula: &str, vars_spec: &str) -> Build {
    let mut build = Build {
        nodes: Vec::new(),
        values: Vec::new(),
        vars: Vec::new(),
        var_map: HashMap::new(),
        root: 0,
        total_bits: 0,
    };
    for spec in vars_spec.split_whitespace() {
        let (name, width_str) = spec.split_once(':').expect("a variable is name:width");
        let width: u32 = width_str.parse().expect("width");
        let index = build.push_node(BvNode::variable(BvSort::BitVec { width }));
        build.var_map.insert(name.to_string(), index);
        build.vars.push((name.to_string(), index, width));
        build.total_bits += width;
    }
    let tokens = tokenize(formula);
    let mut parse = Parse {
        toks: &tokens,
        i: 0,
    };
    let (root, _sort) = parse_term(&mut build, &mut parse, formula);
    assert_eq!(parse.i, tokens.len(), "trailing tokens in {formula:?}");
    build.root = root;
    build
}

/// The model values for a witness like `a=0 b=1` over the formula's variables.
fn witness_values(witness: &str, build: &Build) -> Vec<Option<Value>> {
    let mut values = build.values.clone();
    for pair in witness.split_whitespace() {
        let (name, value_str) = pair.split_once('=').expect("a witness is name=value");
        let value: u64 = value_str.parse().expect("witness value");
        let index = build.var_map[name];
        let (_, _, width) = build
            .vars
            .iter()
            .find(|(n, _, _)| n == name)
            .expect("a bound variable");
        values[index as usize] = Some(Value::Word(Word::from_u64(*width, value)));
    }
    values
}

/// The work the evaluator charges for a table: each node its node cost, and a distinct its
/// node cost per pair. A budget of exactly this never truncates the table.
fn table_work(nodes: &[BvNode]) -> usize {
    nodes
        .iter()
        .map(|node| {
            let cost = node_cost(node, nodes);
            if node.kind == BvKind::Distinct {
                let n = node.args.len();
                n * (n - 1) / 2 * cost
            } else {
                cost
            }
        })
        .sum()
}

#[test]
fn the_formula_witnesses_and_satisfying_counts_agree() {
    let mut rows = 0usize;
    let mut sat_rows = 0usize;
    let mut witness_true = 0usize;
    let mut counts_ok = 0usize;
    let mut failures: Vec<String> = Vec::new();
    for line in FORMULAS.lines() {
        if line.is_empty() || line.starts_with('#') || line.starts_with("id\t") {
            continue;
        }
        rows += 1;
        let fields: Vec<&str> = line.split('\t').collect();
        assert_eq!(fields.len(), 8, "a row has eight columns: {line:?}");
        let (id, vars_spec, formula, expected, witness) =
            (fields[0], fields[1], fields[2], fields[3], fields[4]);
        let count: u64 = fields[5].parse().expect("count");
        assert_eq!(fields[6], "ok", "cvc5 column must be ok: {line:?}");
        assert_eq!(fields[7], "ok", "z3 column must be ok: {line:?}");

        let build = parse_formula(formula, vars_spec);
        let nodes = build.nodes.clone();
        let budget = table_work(&nodes);

        if expected == "sat" {
            sat_rows += 1;
            let values = witness_values(witness, &build);
            let problem = BvProblem::new(
                nodes.clone(),
                values,
                vec![BvRoot::new(build.root, 0)],
                vec![],
            );
            if matches!(
                evaluate(&problem, &control(), budget),
                BvEvalResult::Satisfied
            ) {
                witness_true += 1;
            } else {
                failures.push(format!(
                    "row {id}: the sat witness does not evaluate to true"
                ));
            }
        }

        // Enumerate every assignment and count the ones the kernel calls true.
        let total_assignments = 1u64 << build.total_bits;
        let mut true_count = 0u64;
        for assignment in 0..total_assignments {
            let mut values = build.values.clone();
            let mut bit = 0;
            for (_name, index, width) in &build.vars {
                let mask = (1u64 << width) - 1;
                let value = (assignment >> bit) & mask;
                values[*index as usize] = Some(Value::Word(Word::from_u64(*width, value)));
                bit += width;
            }
            let problem = BvProblem::new(
                nodes.clone(),
                values,
                vec![BvRoot::new(build.root, 0)],
                vec![],
            );
            match evaluate(&problem, &control(), budget) {
                BvEvalResult::Satisfied => true_count += 1,
                BvEvalResult::False { .. } => {}
                other => {
                    failures.push(format!("row {id}: assignment {assignment} gave {other:?}"));
                    break;
                }
            }
        }
        if true_count == count {
            counts_ok += 1;
        } else {
            failures.push(format!(
                "row {id}: the kernel calls {true_count} assignments true, the table says {count}"
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} formula rows failed: {failures:?}",
        failures.len()
    );
    assert_eq!(rows, 490, "expected 490 formula rows, read {rows}");
    assert_eq!(
        witness_true, sat_rows,
        "every sat witness must evaluate to true"
    );
    assert_eq!(
        counts_ok, 490,
        "every row's satisfying count must match the table"
    );
}
