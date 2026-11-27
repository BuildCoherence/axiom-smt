//! A small test-only reader from the bounded formula fixture's term grammar to
//! the IR, and the vector tests that decide every pinned formula through the
//! composition. The reader walks one fully parenthesized prefix s-expression
//! and builds the problem through the IR's own constructors; it never evaluates
//! the formula itself.

use super::tests::{budget, control, evaluate, Value};
use super::*;
use crate::engine::ir::IrArena;
use crate::term::Context;

/// The declaration-order list of a fixture row's variables: name, width, and
/// the variable node's identity.
type VarList = Vec<(String, u32, IrId)>;

/// A parse or construct refusal; the variant names the refused construct.
#[derive(Clone, Debug, PartialEq, Eq)]
enum FormulaError {
    Unbalanced,
    Trailing,
    UnknownOperator(String),
    UnknownVariable(String),
    Arity { op: String, args: usize },
    Constant(String),
    WidthNotDeclared(u32),
}

impl std::fmt::Display for FormulaError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unbalanced => write!(f, "unbalanced formula"),
            Self::Trailing => write!(f, "tokens remain after the root"),
            Self::UnknownOperator(op) => write!(f, "operator {op} is outside the signature"),
            Self::UnknownVariable(name) => write!(f, "variable {name} is not declared"),
            Self::Arity { op, args } => {
                write!(f, "{op} takes the wrong number of arguments ({args})")
            }
            Self::Constant(text) => write!(f, "constant {text} is malformed"),
            Self::WidthNotDeclared(width) => {
                write!(f, "width {width} is not among the declared variables")
            }
        }
    }
}

/// The problem under construction: the declared variables, the bit-vector sorts
/// for each width, and the arena holding the interned nodes.
struct Builder {
    context: Context,
    arena: IrArena,
    sort_of: FxHashMap<u32, Sort>,
    vars: FxHashMap<String, (u32, IrId)>,
    var_list: VarList,
}

impl Builder {
    fn new(vars: &[(String, u32)]) -> Result<Self, FormulaError> {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let mut sort_of = FxHashMap::default();
        for (_, width) in vars {
            if !sort_of.contains_key(width) {
                sort_of.insert(*width, arena.intern_bv_sort(&mut context, *width).unwrap());
            }
        }
        let mut vars_map = FxHashMap::default();
        let mut var_list = Vec::new();
        for (name, width) in vars {
            let sort = sort_of[width];
            let declaration = context.declare(name, &[], sort).unwrap();
            let id = arena.intern_bv_variable(&context, declaration).unwrap();
            vars_map.insert(name.clone(), (*width, id));
            var_list.push((name.clone(), *width, id));
        }
        Ok(Self {
            context,
            arena,
            sort_of,
            vars: vars_map,
            var_list,
        })
    }

    fn constant(&mut self, value: u32, width: u32) -> Result<IrId, FormulaError> {
        let sort = *self
            .sort_of
            .get(&width)
            .ok_or(FormulaError::WidthNotDeclared(width))?;
        let bits = (0..width)
            .map(|i| (value >> i) & 1 == 1)
            .collect::<Vec<_>>();
        Ok(self.arena.intern_bv_constant(sort, &bits).unwrap())
    }

    fn expect_arity(
        &self,
        op: &str,
        args: &[IrId],
        min: usize,
        max: usize,
    ) -> Result<(), FormulaError> {
        (args.len() >= min && args.len() <= max)
            .then_some(())
            .ok_or_else(|| FormulaError::Arity {
                op: op.to_string(),
                args: args.len(),
            })
    }

    fn equal(&mut self, args: &[IrId]) -> Result<IrId, FormulaError> {
        self.expect_arity("=", args, 2, usize::MAX)?;
        let word = self.arena.bv_width(args[0]).is_ok();
        let mut conjunction: Option<IrId> = None;
        for pair in args.windows(2) {
            let equality = if word {
                self.arena.intern_bv_equal(pair[0], pair[1]).unwrap()
            } else {
                self.arena
                    .intern_ground(
                        Operator::Equal,
                        self.context.bool_sort(),
                        &[pair[0], pair[1]],
                    )
                    .unwrap()
            };
            conjunction = Some(match conjunction {
                None => equality,
                Some(left) => self
                    .arena
                    .intern_ground(Operator::And, self.context.bool_sort(), &[left, equality])
                    .unwrap(),
            });
        }
        Ok(conjunction.unwrap())
    }

    fn apply(&mut self, op: &str, args: &[IrId]) -> Result<IrId, FormulaError> {
        use BvComparison as C;
        use BvOverflow as O;
        let boolean = self.context.bool_sort();
        let binary = || self.expect_arity(op, args, 2, 2);
        Ok(match op {
            "bvneg" => {
                self.expect_arity(op, args, 1, 1)?;
                let width = self.arena.bv_width(args[0]).unwrap().get();
                let zero = self.constant(0, width)?;
                self.arena.intern_bv_subtract(zero, args[0]).unwrap()
            }
            "bvadd" => {
                binary()?;
                self.arena.intern_bv_add(args[0], args[1]).unwrap()
            }
            "bvsub" => {
                binary()?;
                self.arena.intern_bv_subtract(args[0], args[1]).unwrap()
            }
            "bvmul" => {
                binary()?;
                self.arena.intern_bv_multiply(args[0], args[1]).unwrap()
            }
            "bvult" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Ult, args[0], args[1])
                    .unwrap()
            }
            "bvule" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Ule, args[0], args[1])
                    .unwrap()
            }
            "bvugt" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Ugt, args[0], args[1])
                    .unwrap()
            }
            "bvuge" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Uge, args[0], args[1])
                    .unwrap()
            }
            "bvslt" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Slt, args[0], args[1])
                    .unwrap()
            }
            "bvsle" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Sle, args[0], args[1])
                    .unwrap()
            }
            "bvsgt" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Sgt, args[0], args[1])
                    .unwrap()
            }
            "bvsge" => {
                binary()?;
                self.arena
                    .intern_bv_compare(C::Sge, args[0], args[1])
                    .unwrap()
            }
            "bvnego" => {
                self.expect_arity(op, args, 1, 1)?;
                self.arena.intern_bv_overflow(O::Nego, args).unwrap()
            }
            "bvuaddo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Uaddo, args).unwrap()
            }
            "bvsaddo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Saddo, args).unwrap()
            }
            "bvusubo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Usubo, args).unwrap()
            }
            "bvssubo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Ssubo, args).unwrap()
            }
            "bvumulo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Umulo, args).unwrap()
            }
            "bvsmulo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Smulo, args).unwrap()
            }
            "bvsdivo" => {
                binary()?;
                self.arena.intern_bv_overflow(O::Sdivo, args).unwrap()
            }
            "=" => self.equal(args)?,
            "distinct" => {
                self.expect_arity(op, args, 2, 3)?;
                self.arena.intern_bv_distinct(args).unwrap()
            }
            "not" => {
                self.expect_arity(op, args, 1, 1)?;
                self.arena
                    .intern_ground(Operator::Not, boolean, args)
                    .unwrap()
            }
            "and" => {
                self.expect_arity(op, args, 2, usize::MAX)?;
                self.arena
                    .intern_ground(Operator::And, boolean, args)
                    .unwrap()
            }
            "or" => {
                self.expect_arity(op, args, 2, usize::MAX)?;
                self.arena
                    .intern_ground(Operator::Or, boolean, args)
                    .unwrap()
            }
            "xor" => {
                binary()?;
                self.arena
                    .intern_ground(Operator::Xor, boolean, args)
                    .unwrap()
            }
            "=>" => {
                binary()?;
                self.arena
                    .intern_ground(Operator::Implies, boolean, args)
                    .unwrap()
            }
            "ite" => {
                self.expect_arity(op, args, 3, 3)?;
                self.arena
                    .intern_ground(Operator::Ite, boolean, args)
                    .unwrap()
            }
            _ => return Err(FormulaError::UnknownOperator(op.to_string())),
        })
    }

    fn finish(&mut self, root: &IrId) -> BvProblem {
        self.arena.freeze_bv_problem(&[*root]).unwrap()
    }
}

/// Split a formula into tokens: a `(` or `)` is its own token, and everything
/// else up to the next delimiter is a word (operator, variable, or constant).
fn tokenize(formula: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut word = String::new();
    for c in formula.chars() {
        match c {
            '(' | ')' => {
                if !word.is_empty() {
                    tokens.push(std::mem::take(&mut word));
                }
                tokens.push(c.to_string());
            }
            ' ' | '\t' | '\n' | '\r' => {
                if !word.is_empty() {
                    tokens.push(std::mem::take(&mut word));
                }
            }
            _ => word.push(c),
        }
    }
    if !word.is_empty() {
        tokens.push(word);
    }
    tokens
}

/// The token position of the prefix s-expression being read.
struct Parser {
    tokens: Vec<String>,
    pos: usize,
}

impl Parser {
    fn new(formula: &str) -> Self {
        Self {
            tokens: tokenize(formula),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(String::as_str)
    }

    fn take(&mut self) -> Result<String, FormulaError> {
        if self.pos >= self.tokens.len() {
            return Err(FormulaError::Unbalanced);
        }
        let token = self.tokens[self.pos].clone();
        self.pos += 1;
        Ok(token)
    }

    fn expr(&mut self, builder: &mut Builder) -> Result<IrId, FormulaError> {
        if self.peek() == Some("(") {
            self.take()?;
            let head = self.take()?;
            if head == "_" {
                let value = self.take()?;
                let width = self.take()?;
                self.take()?;
                return builder.constant(decimal(&value[2..])?, decimal(&width)?);
            }
            let mut args = Vec::new();
            while self.peek() != Some(")") {
                args.push(self.expr(builder)?);
            }
            self.take()?;
            return builder.apply(&head, &args);
        }
        let name = self.take()?;
        builder
            .vars
            .get(&name)
            .map(|&(_, id)| id)
            .ok_or(FormulaError::UnknownVariable(name))
    }
}

fn decimal(text: &str) -> Result<u32, FormulaError> {
    text.parse::<u32>()
        .map_err(|_| FormulaError::Constant(text.to_string()))
}

/// Build the problem for one fixture row: the declared variables, the asserted
/// conjunction, and the declaration-order variable list for reading witnesses.
fn build(vars: &[(String, u32)], formula: &str) -> Result<(BvProblem, VarList), FormulaError> {
    let mut builder = Builder::new(vars)?;
    let mut parser = Parser::new(formula);
    let root = parser.expr(&mut builder)?;
    if parser.pos != parser.tokens.len() {
        return Err(FormulaError::Trailing);
    }
    let problem = builder.finish(&root);
    Ok((problem, builder.var_list))
}

fn parse_vars(text: &str) -> Vec<(String, u32)> {
    text.split_whitespace()
        .map(|pair| {
            let (name, width) = pair.split_once(':').unwrap();
            (name.to_string(), width.parse().unwrap())
        })
        .collect()
}

fn rows() -> impl Iterator<Item = Vec<&'static str>> {
    include_str!("../../../tests/fixtures/bv/formulas.tsv")
        .lines()
        .filter(|line| !line.starts_with('#') && !line.starts_with("id\t") && !line.is_empty())
        .map(|line| line.split('\t').collect())
}

fn row_by_id(id: &str) -> Vec<&'static str> {
    rows().find(|cols| cols[0] == id).unwrap()
}

fn inputs_from_candidate(problem: &BvProblem, candidate: &Candidate) -> FxHashMap<IrId, Value> {
    let mut inputs = FxHashMap::default();
    for node in problem.nodes() {
        if matches!(node.kind, IrKind::Ground(Operator::Apply(_))) {
            let decoded = candidate
                .nodes
                .iter()
                .find(|n| n.source == node.id)
                .expect("the candidate covers every problem node");
            inputs.insert(node.id, value_from_node(decoded));
        }
    }
    inputs
}

fn value_from_node(node: &DecodedNode) -> Value {
    if let Some(width) = node.width {
        let value = node
            .bits
            .iter()
            .enumerate()
            .fold(0u32, |acc, (i, &bit)| acc | (u32::from(bit) << i));
        Value::Word(value, width)
    } else {
        Value::Boolean(node.bits[0])
    }
}

fn inputs_from_witness(var_list: &VarList, witness: &str) -> FxHashMap<IrId, Value> {
    let mut inputs = FxHashMap::default();
    for token in witness.split_whitespace() {
        let (name, value) = token.split_once('=').unwrap();
        let (_, width, id) = var_list.iter().find(|(n, _, _)| n == name).unwrap();
        inputs.insert(*id, Value::Word(value.parse().unwrap(), *width));
    }
    inputs
}

/// Re-evaluate the whole problem against an assignment and check every root is
/// true. This is the explicit re-check the sat tests rely on, in addition to
/// the candidate the composition already re-evaluated before answering.
fn all_roots_true(problem: &BvProblem, inputs: &FxHashMap<IrId, Value>) -> bool {
    let evaluated = evaluate(problem, inputs).unwrap();
    problem.roots().iter().all(|root| {
        evaluated
            .iter()
            .any(|&(id, value)| id == root.node && value == Value::Boolean(true))
    })
}

#[test]
fn bv_formula_vectors_decide_and_agree() {
    let mut agreed = 0usize;
    let mut sat_total = 0usize;
    let mut sat_checked = 0usize;
    let mut disagreed: Vec<String> = Vec::new();
    let mut refused: Vec<String> = Vec::new();
    for cols in rows() {
        let (id, vars, formula, expected, witness) = (cols[0], cols[1], cols[2], cols[3], cols[4]);
        match build(&parse_vars(vars), formula) {
            Err(refusal) => refused.push(format!("{id}: {refusal}")),
            Ok((problem, var_list)) => match decide_bv(&problem, &budget(), &control()) {
                Ok(BvOutcome::Satisfiable(candidate)) if expected == "sat" => {
                    sat_total += 1;
                    assert!(
                        all_roots_true(&problem, &inputs_from_candidate(&problem, &candidate)),
                        "{id}"
                    );
                    if !witness.is_empty() {
                        assert!(
                            all_roots_true(&problem, &inputs_from_witness(&var_list, witness)),
                            "{id}"
                        );
                    }
                    sat_checked += 1;
                    agreed += 1;
                }
                Ok(BvOutcome::Unsatisfiable) if expected == "unsat" => agreed += 1,
                Ok(outcome) => disagreed.push(format!(
                    "{id}\t{formula}\texpected {expected}\tours {outcome:?}"
                )),
                Err(error) => disagreed.push(format!(
                    "{id}\t{formula}\texpected {expected}\tours Err {error:?}"
                )),
            },
        }
    }
    for line in &refused {
        eprintln!("REFUSED: {line}");
    }
    for line in &disagreed {
        eprintln!("DISAGREE: {line}");
    }
    assert!(refused.is_empty(), "refused: {refused:?}");
    assert!(disagreed.is_empty(), "disagreed: {disagreed:?}");
    assert_eq!(agreed, 490, "agreed of 490");
    assert_eq!(sat_checked, sat_total);
    assert!(sat_total > 0, "expected some sat rows");
}

#[test]
fn bv_formula_one_bit_overflow_and_comparison() {
    let cases = [
        ("named-nego-diff", "unsat"),
        ("named-nego-agree", "sat"),
        ("named-sdivo-w1", "sat"),
        ("named-uaddo-agree", "sat"),
        ("named-saddo-diff", "unsat"),
        ("named-usubo-agree", "sat"),
        ("named-ult-agree", "sat"),
        ("named-slt-diff", "unsat"),
    ];
    for (id, expected) in cases {
        let cols = row_by_id(id);
        let (problem, _) = build(&parse_vars(cols[1]), cols[2]).unwrap();
        let outcome = decide_bv(&problem, &budget(), &control()).unwrap();
        let sat = matches!(outcome, BvOutcome::Satisfiable(_));
        assert_eq!(sat, expected == "sat", "{id}: {outcome:?}");
    }
}

#[test]
fn bv_formula_three_distinct_values_at_width_one() {
    for id in ["named-distinct3-w1", "named-pwdist-w1"] {
        let cols = row_by_id(id);
        assert!(cols[4].is_empty(), "{id}: expected no witness");
        let (problem, _) = build(&parse_vars(cols[1]), cols[2]).unwrap();
        assert_eq!(
            decide_bv(&problem, &budget(), &control()).unwrap(),
            BvOutcome::Unsatisfiable,
            "{id}"
        );
    }
}
