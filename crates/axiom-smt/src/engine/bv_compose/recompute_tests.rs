use super::tests::{budget, control};
use super::*;
use crate::certify::bitblast_compare::DEFAULT_COMPARE_WORK;
use crate::certify::bitblast_ops::{BvOpKind, BvOperation};
use crate::engine::ir::IrArena;
use crate::query::CheckLimits;
use crate::term::Context;
use std::collections::BTreeMap;

const FORMULAS: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/bv/formulas.tsv"
));
const REFERENCE_ROWS: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/bv/reference-vectors.tsv"
));
const WIDE_WIDTHS: [u32; 8] = [8, 16, 32, 33, 64, 65, 100, 257];
const WORD_KINDS: [&str; 18] = [
    "bvneg",
    "bvnego",
    "bvadd",
    "bvsub",
    "bvuaddo",
    "bvsaddo",
    "bvusubo",
    "bvssubo",
    "bvult",
    "bvule",
    "bvugt",
    "bvuge",
    "bvslt",
    "bvsle",
    "bvsgt",
    "bvsge",
    "bvequal",
    "bvdistinct",
];

struct Fixture {
    context: Context,
    arena: IrArena,
    words: Vec<IrId>,
}

impl Fixture {
    fn new(width: u32, count: usize) -> Self {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let words = (0..count)
            .map(|i| {
                let declaration = context.declare(format!("x{i}"), &[], sort).unwrap();
                arena.intern_bv_variable(&context, declaration).unwrap()
            })
            .collect();
        Self {
            context,
            arena,
            words,
        }
    }

    fn variable(&mut self, name: &str, width: u32) -> IrId {
        let sort = self.arena.intern_bv_sort(&mut self.context, width).unwrap();
        let declaration = self.context.declare(name, &[], sort).unwrap();
        self.arena
            .intern_bv_variable(&self.context, declaration)
            .unwrap()
    }

    fn constant_bits(&mut self, bits: &[bool]) -> IrId {
        let width = u32::try_from(bits.len()).unwrap();
        let sort = self.arena.intern_bv_sort(&mut self.context, width).unwrap();
        self.arena.intern_bv_constant(sort, bits).unwrap()
    }

    fn small_constant(&mut self, value: u32, width: u32) -> IrId {
        assert!((1..=4).contains(&width));
        self.constant_bits(
            &(0..width)
                .map(|i| (value >> i) & 1 != 0)
                .collect::<Vec<_>>(),
        )
    }

    fn boolean(&mut self, operator: Operator, arguments: &[IrId]) -> IrId {
        self.arena
            .intern_ground(operator, self.context.bool_sort(), arguments)
            .unwrap()
    }

    fn operation(&mut self, name: &str, arguments: &[IrId], width: u32) -> IrId {
        use BvComparison as C;
        use BvOverflow as O;
        match name {
            "bvneg" => {
                let zero = self.constant_bits(&vec![false; usize::try_from(width).unwrap()]);
                self.arena.intern_bv_subtract(zero, arguments[0]).unwrap()
            }
            "bvadd" => self
                .arena
                .intern_bv_add(arguments[0], arguments[1])
                .unwrap(),
            "bvsub" => self
                .arena
                .intern_bv_subtract(arguments[0], arguments[1])
                .unwrap(),
            "bvmul" => self
                .arena
                .intern_bv_multiply(arguments[0], arguments[1])
                .unwrap(),
            "bvequal" => self
                .arena
                .intern_bv_equal(arguments[0], arguments[1])
                .unwrap(),
            "bvdistinct" => self.arena.intern_bv_distinct(arguments).unwrap(),
            "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge" => {
                let comparison = match name {
                    "bvult" => C::Ult,
                    "bvule" => C::Ule,
                    "bvugt" => C::Ugt,
                    "bvuge" => C::Uge,
                    "bvslt" => C::Slt,
                    "bvsle" => C::Sle,
                    "bvsgt" => C::Sgt,
                    _ => C::Sge,
                };
                self.arena
                    .intern_bv_compare(comparison, arguments[0], arguments[1])
                    .unwrap()
            }
            _ => {
                let overflow = match name {
                    "bvnego" => O::Nego,
                    "bvuaddo" => O::Uaddo,
                    "bvsaddo" => O::Saddo,
                    "bvusubo" => O::Usubo,
                    "bvssubo" => O::Ssubo,
                    "bvumulo" => O::Umulo,
                    "bvsmulo" => O::Smulo,
                    "bvsdivo" => O::Sdivo,
                    _ => panic!("unknown fixture operation {name}"),
                };
                self.arena.intern_bv_overflow(overflow, arguments).unwrap()
            }
        }
    }

    fn problem(&mut self, roots: &[IrId]) -> BvProblem {
        self.arena.freeze_bv_problem(roots).unwrap()
    }
}

fn fixture_expression(
    fixture: &mut Fixture,
    variables: &BTreeMap<String, IrId>,
    tokens: &[&str],
    position: &mut usize,
) -> IrId {
    let head = tokens[*position];
    *position += 1;
    if head != "(" {
        return variables[head];
    }
    let operator = tokens[*position];
    *position += 1;
    if operator == "_" {
        let value = tokens[*position]
            .strip_prefix("bv")
            .unwrap()
            .parse()
            .unwrap();
        let width = tokens[*position + 1].parse().unwrap();
        assert_eq!(tokens[*position + 2], ")");
        *position += 3;
        return fixture.small_constant(value, width);
    }
    let mut arguments = Vec::new();
    while tokens[*position] != ")" {
        arguments.push(fixture_expression(fixture, variables, tokens, position));
    }
    *position += 1;
    let width = fixture.arena.bv_width(arguments[0]).ok().map(|w| w.get());
    match operator {
        "=" => arguments
            .windows(2)
            .map(|pair| {
                if width.is_some() {
                    fixture.arena.intern_bv_equal(pair[0], pair[1]).unwrap()
                } else {
                    fixture.boolean(Operator::Equal, pair)
                }
            })
            .collect::<Vec<_>>()
            .into_iter()
            .reduce(|a, b| fixture.boolean(Operator::And, &[a, b]))
            .unwrap(),
        "distinct" if width.is_none() => fixture.boolean(Operator::Distinct, &arguments),
        "distinct" => fixture.operation("bvdistinct", &arguments, width.unwrap()),
        "not" => fixture.boolean(Operator::Not, &arguments),
        "and" => fixture.boolean(Operator::And, &arguments),
        "or" => fixture.boolean(Operator::Or, &arguments),
        "xor" => fixture.boolean(Operator::Xor, &arguments),
        "=>" => fixture.boolean(Operator::Implies, &arguments),
        "ite" => fixture.boolean(Operator::Ite, &arguments),
        name => fixture.operation(name, &arguments, width.unwrap()),
    }
}

fn formula_problem(fields: &[&str]) -> BvProblem {
    let mut fixture = Fixture::new(1, 0);
    let variables = fields[1]
        .split_whitespace()
        .map(|pair| {
            let (name, width) = pair.split_once(':').unwrap();
            (
                name.to_string(),
                fixture.variable(name, width.parse().unwrap()),
            )
        })
        .collect();
    let normalized = fields[2].replace('(', " ( ").replace(')', " ) ");
    let tokens = normalized.split_whitespace().collect::<Vec<_>>();
    let mut position = 0;
    let root = fixture_expression(&mut fixture, &variables, &tokens, &mut position);
    assert_eq!(position, tokens.len());
    fixture.problem(&[root])
}

fn row_problem(fields: &[&str], opposite: bool) -> BvProblem {
    let width = fields[1].parse().unwrap();
    let values = fields[2]
        .split(',')
        .map(|value| value.parse::<u32>().unwrap())
        .collect::<Vec<_>>();
    let mut fixture = Fixture::new(width, values.len());
    let words = fixture.words.clone();
    let output = fixture.operation(fields[0], &words, width);
    let mut roots = words
        .iter()
        .zip(&values)
        .map(|(&word, &value)| {
            let constant = fixture.small_constant(value, width);
            fixture.arena.intern_bv_equal(word, constant).unwrap()
        })
        .collect::<Vec<_>>();
    let root = if matches!(fields[0], "bvneg" | "bvadd" | "bvsub" | "bvmul") {
        let constant = fixture.small_constant(fields[3].parse().unwrap(), width);
        fixture.arena.intern_bv_equal(output, constant).unwrap()
    } else if fields[3] == "true" {
        output
    } else {
        assert_eq!(fields[3], "false");
        fixture.boolean(Operator::Not, &[output])
    };
    roots.push(if opposite {
        fixture.boolean(Operator::Not, &[root])
    } else {
        root
    });
    fixture.problem(&roots)
}

/// The product compare under its work budget alone. Its wall-clock limit is left out: the budget
/// already bounds the compare's cost, and a loaded machine must slow these tests, not refuse them.
fn compare_circuit<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    let control = CheckControl::new(&CheckLimits::default());
    check_bv_op_circuit_controlled(token, record, DEFAULT_COMPARE_WORK, &control)
}

#[derive(Default)]
struct Count {
    accepted: usize,
    unsupported: usize,
}

type Counts = BTreeMap<&'static str, Count>;

fn check_records(compiled: &CompiledBv, label: &str, counts: &mut Counts) {
    let payload = check_bit_blast(&compiled.payload).unwrap();
    for operation in &compiled.operations {
        let record = bv_record(operation, &control()).unwrap();
        let checked = compare_circuit(&payload, &record);
        let count = counts.entry(operation.operator).or_default();
        let token = checked.unwrap_or_else(|error| panic!("{label}: {operation:?}: {error:?}"));
        assert!(token.matches(&payload, &record), "{label}: token binding");
        count.accepted += 1;
    }
}

fn print_counts(label: &str, counts: &Counts) -> (usize, usize) {
    for (kind, count) in counts {
        println!(
            "circuit-records {label} {kind} accepted={} unsupported={}",
            count.accepted, count.unsupported
        );
    }
    let accepted = counts.values().map(|count| count.accepted).sum();
    let unsupported = counts.values().map(|count| count.unsupported).sum();
    println!("circuit-total {label} accepted={accepted} unsupported={unsupported}");
    (accepted, unsupported)
}

#[test]
fn recomputed_circuits_accept_every_reference_formula_record() {
    let mut counts = Counts::new();
    let mut formulas = 0;
    for line in FORMULAS
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#') && !line.starts_with("id\t"))
    {
        let fields = line.split('\t').collect::<Vec<_>>();
        let problem = formula_problem(&fields);
        let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
        check_records(&compiled, fields[0], &mut counts);
        formulas += 1;
    }
    assert_eq!(formulas, 490);
    let (accepted, unsupported) = print_counts("formulas", &counts);
    assert!(accepted > 0);
    assert_eq!(unsupported, 0);
}

#[test]
fn recomputed_circuits_accept_every_reference_row_record() {
    let mut counts = Counts::new();
    let mut rows = 0;
    for line in REFERENCE_ROWS
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#') && !line.starts_with("operator"))
    {
        let fields = line.split('\t').collect::<Vec<_>>();
        assert_eq!(fields[4..], ["ok", "ok"]);
        for opposite in [false, true] {
            let compiled =
                compile_bv(&row_problem(&fields, opposite), &budget(), &control()).unwrap();
            check_records(&compiled, line, &mut counts);
        }
        rows += 1;
    }
    assert_eq!(rows, 6860);
    let (accepted, unsupported) = print_counts("rows", &counts);
    assert!(accepted > 0);
    assert_eq!(unsupported, 0);
}

fn word_kind(name: &str) -> BvOp {
    match name {
        "bvneg" => BvOp::Neg,
        "bvnego" => BvOp::NegOv,
        "bvadd" => BvOp::Add,
        "bvsub" => BvOp::Sub,
        "bvuaddo" => BvOp::AddUOv,
        "bvsaddo" => BvOp::AddSOv,
        "bvusubo" => BvOp::SubUOv,
        "bvssubo" => BvOp::SubSOv,
        "bvult" => BvOp::Ult,
        "bvule" => BvOp::Ule,
        "bvugt" => BvOp::Ugt,
        "bvuge" => BvOp::Uge,
        "bvslt" => BvOp::Slt,
        "bvsle" => BvOp::Sle,
        "bvsgt" => BvOp::Sgt,
        "bvsge" => BvOp::Sge,
        "bvequal" => BvOp::Equal,
        "bvdistinct" => BvOp::Distinct,
        _ => panic!("unsupported wide fixture operation {name}"),
    }
}

fn word_bits(word: &Word) -> Vec<AigLit> {
    (0..usize::try_from(word.width()).unwrap())
        .map(|bit| word.bit(bit))
        .collect()
}

fn engine_result(aig: &mut Aig, kind: BvOp, operands: &[Word]) -> Vec<AigLit> {
    let a = &operands[0];
    match kind {
        BvOp::Neg => word_bits(&circuits::negate(aig, a).unwrap()),
        BvOp::Add => word_bits(&circuits::add(aig, a, &operands[1]).unwrap()),
        BvOp::Sub => word_bits(&circuits::sub(aig, a, &operands[1]).unwrap()),
        BvOp::Mul => word_bits(&circuits::multiply(aig, a, &operands[1]).unwrap()),
        BvOp::MulUOv => vec![circuits::mul_unsigned_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::MulSOv => vec![circuits::mul_signed_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::DivSOv => vec![circuits::div_signed_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::NegOv => vec![circuits::neg_overflow(aig, a)],
        BvOp::AddUOv => vec![circuits::add_unsigned_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::AddSOv => vec![circuits::add_signed_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::SubUOv => vec![circuits::sub_unsigned_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::SubSOv => vec![circuits::sub_signed_overflow(aig, a, &operands[1]).unwrap()],
        BvOp::Ult => vec![circuits::bvult(aig, a, &operands[1]).unwrap()],
        BvOp::Ule => vec![circuits::bvule(aig, a, &operands[1]).unwrap()],
        BvOp::Ugt => vec![circuits::bvugt(aig, a, &operands[1]).unwrap()],
        BvOp::Uge => vec![circuits::bvuge(aig, a, &operands[1]).unwrap()],
        BvOp::Slt => vec![circuits::bvslt(aig, a, &operands[1]).unwrap()],
        BvOp::Sle => vec![circuits::bvsle(aig, a, &operands[1]).unwrap()],
        BvOp::Sgt => vec![circuits::bvsgt(aig, a, &operands[1]).unwrap()],
        BvOp::Sge => vec![circuits::bvsge(aig, a, &operands[1]).unwrap()],
        BvOp::Equal => vec![circuits::equal(aig, a, &operands[1]).unwrap()],
        BvOp::Distinct => vec![circuits::distinct(aig, operands).unwrap()],
        _ => panic!("unsupported wide fixture kind {kind:?}"),
    }
}

fn operand_count(name: &str) -> usize {
    if matches!(name, "bvneg" | "bvnego") {
        1
    } else if name == "bvdistinct" {
        3
    } else {
        2
    }
}

fn check_engine_word_circuit(
    name: &'static str,
    width: u32,
    aig: &mut Aig,
    operands: &[Word],
    label: &str,
    counts: &mut Counts,
) {
    let kind = word_kind(name);
    let outputs = engine_result(aig, kind, operands);
    let mut roots = outputs.clone();
    roots.extend(operands.iter().flat_map(word_bits));
    let lowered = aig.lower(&roots, &budget(), &control()).unwrap();
    let payload = bridge(aig, &lowered);
    let token = check_bit_blast(&payload).unwrap();
    let results = outputs
        .into_iter()
        .map(|edge| wire_ref(edge, &payload).unwrap())
        .collect::<Vec<_>>();
    let result = if kind.word_result() {
        BvResult::Word(results)
    } else {
        assert_eq!(results.len(), 1);
        BvResult::Predicate(results[0])
    };
    let record = BvOpRecord {
        ident: 0u32,
        op: BvOperation {
            kind: BvOpKind::Bv(kind),
            bit_index: None,
        },
        width,
        operands: operands
            .iter()
            .map(|word| {
                word_bits(word)
                    .into_iter()
                    .map(|edge| wire_ref(edge, &payload).unwrap())
                    .collect()
            })
            .collect(),
        result,
    };
    let accepted =
        compare_circuit(&token, &record).unwrap_or_else(|error| panic!("{label}: {error:?}"));
    assert!(accepted.matches(&token, &record));
    counts.entry(name).or_default().accepted += 1;
}

#[test]
fn recomputed_circuits_accept_wide_engine_circuits_with_test_records() {
    let mut counts = Counts::new();
    for width in WIDE_WIDTHS {
        for name in WORD_KINDS {
            let mut aig = Aig::new();
            let operands = (0..operand_count(name))
                .map(|_| circuits::input_word(&mut aig, width).unwrap())
                .collect::<Vec<_>>();
            check_engine_word_circuit(
                name,
                width,
                &mut aig,
                &operands,
                &format!("{name} width {width}"),
                &mut counts,
            );
        }
    }
    let (accepted, unsupported) = print_counts("wide-engine-test-records", &counts);
    assert_eq!(accepted, WIDE_WIDTHS.len() * WORD_KINDS.len());
    assert_eq!(unsupported, 0);
}

#[test]
fn recomputed_negation_accepts_wide_engine_circuits() {
    for width in WIDE_WIDTHS {
        let mut aig = Aig::new();
        let operand = circuits::input_word(&mut aig, width).unwrap();
        let result = circuits::negate(&mut aig, &operand).unwrap();
        let roots = (0..usize::try_from(width).unwrap())
            .map(|bit| result.bit(bit))
            .collect::<Vec<_>>();
        let lowered = aig.lower(&roots, &budget(), &control()).unwrap();
        let payload = bridge(&aig, &lowered);
        let token = check_bit_blast(&payload).unwrap();
        let record = BvOpRecord {
            ident: 0u32,
            op: BvOperation {
                kind: BvOpKind::Bv(BvOp::Neg),
                bit_index: None,
            },
            width,
            operands: vec![(0..usize::try_from(width).unwrap())
                .map(|bit| wire_ref(operand.bit(bit), &payload).unwrap())
                .collect()],
            result: BvResult::Word(
                roots
                    .into_iter()
                    .map(|edge| wire_ref(edge, &payload).unwrap())
                    .collect(),
            ),
        };
        let accepted = compare_circuit(&token, &record)
            .unwrap_or_else(|error| panic!("Neg width {width}: {error:?}"));
        assert!(accepted.matches(&token, &record));
    }
    println!(
        "circuit-total wide-neg accepted={} unsupported=0",
        WIDE_WIDTHS.len()
    );
}

fn constant_word(bits: &[bool]) -> Word {
    Word::new(
        bits.iter()
            .map(|&bit| if bit { AigLit::TRUE } else { AigLit::FALSE })
            .collect(),
    )
    .unwrap()
}

fn wide_constant_operands(name: &str, width: u32, pattern: usize) -> Vec<Word> {
    let size = usize::try_from(width).unwrap();
    let zero = vec![false; size];
    let mut one = zero.clone();
    one[0] = true;
    let ones = vec![true; size];
    let mut minimum = zero.clone();
    minimum[size - 1] = true;
    let mut below_minimum = ones.clone();
    below_minimum[size - 1] = false;
    let mut above_minimum = minimum.clone();
    above_minimum[0] = true;
    let (a, b) = match pattern {
        0 => (&zero, &one),
        1 => (&ones, &one),
        2 => (&minimum, &ones),
        3 => (&below_minimum, &above_minimum),
        _ => panic!("unknown constant pattern"),
    };
    let mut operands = vec![constant_word(a)];
    if operand_count(name) > 1 {
        operands.push(constant_word(b));
    }
    if operand_count(name) == 3 {
        operands.push(constant_word(&zero));
    }
    operands
}

#[test]
fn recomputed_circuits_accept_wide_constant_operands() {
    let mut counts = Counts::new();
    for width in WIDE_WIDTHS {
        for name in WORD_KINDS {
            for pattern in 0..4 {
                let mut aig = Aig::new();
                let operands = wide_constant_operands(name, width, pattern);
                check_engine_word_circuit(
                    name,
                    width,
                    &mut aig,
                    &operands,
                    &format!("{name} width {width} constant pattern {pattern}"),
                    &mut counts,
                );
            }
        }
    }
    let (accepted, unsupported) = print_counts("wide-constant-engine-test-records", &counts);
    assert_eq!(accepted, WIDE_WIDTHS.len() * WORD_KINDS.len() * 4);
    assert_eq!(unsupported, 0);
}

#[path = "recompute_family_tests.rs"]
mod family_tests;
