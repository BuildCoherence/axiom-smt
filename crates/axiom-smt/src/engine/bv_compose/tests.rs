use super::*;
use crate::engine::ir::IrArena;
use crate::query::{CancellationToken, CheckLimits};
use crate::term::Context;

pub(super) fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}
pub(super) fn budget() -> AigBudget {
    AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    }
}

pub(super) fn checked_with_limits(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    let compiled = compile_bv_with_limits(problem, budget, limits, control)?;
    let outcome = check_compiled(&compiled, control)?;
    let metrics = *compiled.metrics.borrow();
    Ok((outcome, metrics))
}

fn root_value(root: BitRoot, values: &[bool]) -> Option<bool> {
    match root {
        BitRoot::True => Some(true),
        BitRoot::False => Some(false),
        BitRoot::Wire(lit) => values.get(lit.wire as usize).map(|&v| v != lit.negated),
    }
}

fn plain_operation(record: &OperationRecord, operands: &[u32]) -> Option<Vec<bool>> {
    let width = record.width;
    if !(1..=4).contains(&width) {
        return None;
    }
    let modulus = 1i64 << width;
    let a = i64::from(*operands.first().unwrap_or(&0));
    let b = i64::from(*operands.get(1).unwrap_or(&0));
    let signed = |v: i64| if v >= modulus / 2 { v - modulus } else { v };
    let sa = signed(a);
    let sb = signed(b);
    let overflow = |v: i64| v < -modulus / 2 || v > modulus / 2 - 1;
    let bit = |v: bool| Some(vec![v]);
    let word = |v: i64| {
        Some(
            (0..width)
                .map(|i| (v.rem_euclid(modulus) >> i) & 1 == 1)
                .collect(),
        )
    };
    match record.operator {
        "bvadd" => word(a + b),
        "bvsub" => word(a - b),
        "bvnego" => bit(overflow(-sa)),
        "bvuaddo" => bit(a + b > modulus - 1),
        "bvsaddo" => bit(overflow(sa + sb)),
        "bvusubo" => bit(a - b < 0),
        "bvssubo" => bit(overflow(sa - sb)),
        "bvult" => bit(a < b),
        "bvule" => bit(a <= b),
        "bvugt" => bit(a > b),
        "bvuge" => bit(a >= b),
        "bvslt" => bit(sa < sb),
        "bvsle" => bit(sa <= sb),
        "bvsgt" => bit(sa > sb),
        "bvsge" => bit(sa >= sb),
        "equal" => bit(operands.windows(2).all(|p| p[0] == p[1])),
        "distinct" => bit((0..operands.len()).all(|i| (0..i).all(|j| operands[i] != operands[j]))),
        "bit" => bit((a >> record.bit_index?) & 1 == 1),
        "not" => bit(a == 0),
        "and" => bit(operands.iter().all(|&v| v == 1)),
        "or" => bit(operands.contains(&1)),
        "xor" => bit(operands.iter().sum::<u32>() % 2 == 1),
        "implies" => bit(operands[..operands.len() - 1].contains(&0) || *operands.last()? == 1),
        "ite" => bit(if a != 0 {
            b != 0
        } else {
            *operands.get(2)? != 0
        }),
        _ => None,
    }
}

pub(super) fn check_operation_record(
    record: &OperationRecord,
    payload: &BitBlast<u32>,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    let reject = || ComposeError::OperationRejected(record.source);
    let arity = match record.operator {
        "bvnego" | "not" | "bit" => record.operands.len() == 1,
        "and" | "or" | "distinct" => record.operands.len() >= 2,
        "ite" => record.operands.len() == 3,
        _ => record.operands.len() == 2,
    };
    if !arity
        || (record.operator == "bit" && record.bit_index.is_none_or(|i| i >= record.width))
        || (record.operator != "bit" && record.bit_index.is_some())
    {
        return Err(reject());
    }
    if !(1..=4).contains(&record.width)
        || record
            .operands
            .iter()
            .any(|v| v.len() != record.width as usize)
    {
        return Err(reject());
    }
    let width = if matches!(record.operator, "bvadd" | "bvsub") {
        record.width as usize
    } else {
        1
    };
    if record.result.len() != width {
        return Err(reject());
    }
    let mut needed = vec![false; payload.wires.len()];
    let mut pending = record
        .operands
        .iter()
        .flatten()
        .chain(&record.result)
        .filter_map(|root| {
            if let BitRoot::Wire(lit) = root {
                Some(lit.wire as usize)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    while let Some(wire) = pending.pop() {
        let Some(seen) = needed.get_mut(wire) else {
            return Err(reject());
        };
        if *seen {
            continue;
        }
        *seen = true;
        if let BitWire::And(a, b) = payload.wires[wire] {
            pending.extend([a.wire as usize, b.wire as usize]);
        }
    }
    let inputs = payload
        .wires
        .iter()
        .enumerate()
        .filter_map(|(i, wire)| (needed[i] && *wire == BitWire::Input).then_some(i))
        .collect::<Vec<_>>();
    let cases = 1usize.checked_shl(inputs.len() as u32).ok_or_else(reject)?;
    for assignment in 0..cases {
        control.poll().map_err(ComposeError::Stopped)?;
        let mut values = vec![false; payload.wires.len()];
        for (bit, &wire) in inputs.iter().enumerate() {
            values[wire] = (assignment >> bit) & 1 == 1;
        }
        for (wire, kind) in payload.wires.iter().enumerate() {
            if !needed[wire] {
                continue;
            }
            if let BitWire::And(a, b) = kind {
                if a.wire as usize >= wire || b.wire as usize >= wire {
                    return Err(reject());
                }
                values[wire] = (values[a.wire as usize] != a.negated)
                    && (values[b.wire as usize] != b.negated);
            }
        }
        let operands = record
            .operands
            .iter()
            .map(|bits| {
                bits.iter().enumerate().try_fold(0u32, |v, (i, &r)| {
                    Some(v | (u32::from(root_value(r, &values)?) << i))
                })
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(reject)?;
        let expected = plain_operation(record, &operands).ok_or_else(reject)?;
        let actual = record
            .result
            .iter()
            .map(|&r| root_value(r, &values))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(reject)?;
        if actual != expected {
            return Err(reject());
        }
    }
    Ok(())
}

struct Fixture {
    context: Context,
    arena: IrArena,
    sort: Sort,
    words: Vec<IrId>,
}
impl Fixture {
    fn new(width: u32, count: usize) -> Self {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let words = (0..count)
            .map(|i| {
                let d = context.declare(format!("x{i}"), &[], sort).unwrap();
                arena.intern_bv_variable(&context, d).unwrap()
            })
            .collect();
        Self {
            context,
            arena,
            sort,
            words,
        }
    }
    fn constant(&mut self, value: u32, width: u32) -> IrId {
        self.arena
            .intern_bv_constant(
                self.sort,
                &(0..width)
                    .map(|i| (value >> i) & 1 == 1)
                    .collect::<Vec<_>>(),
            )
            .unwrap()
    }
    fn boolean(&mut self, op: Operator, args: &[IrId]) -> IrId {
        self.arena
            .intern_ground(op, self.context.bool_sort(), args)
            .unwrap()
    }
    fn operation(&mut self, name: &str, args: &[IrId], width: u32) -> IrId {
        use BvComparison as C;
        use BvOverflow as O;
        match name {
            "bvneg" => {
                let zero = self.constant(0, width);
                self.arena.intern_bv_subtract(zero, args[0]).unwrap()
            }
            "bvadd" => self.arena.intern_bv_add(args[0], args[1]).unwrap(),
            "bvsub" => self.arena.intern_bv_subtract(args[0], args[1]).unwrap(),
            "bvmul" => self.arena.intern_bv_multiply(args[0], args[1]).unwrap(),
            "bvequal" => self.arena.intern_bv_equal(args[0], args[1]).unwrap(),
            "bvdistinct" => self.arena.intern_bv_distinct(args).unwrap(),
            "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge" => {
                let op = match name {
                    "bvult" => C::Ult,
                    "bvule" => C::Ule,
                    "bvugt" => C::Ugt,
                    "bvuge" => C::Uge,
                    "bvslt" => C::Slt,
                    "bvsle" => C::Sle,
                    "bvsgt" => C::Sgt,
                    _ => C::Sge,
                };
                self.arena.intern_bv_compare(op, args[0], args[1]).unwrap()
            }
            _ => {
                let op = match name {
                    "bvnego" => O::Nego,
                    "bvuaddo" => O::Uaddo,
                    "bvsaddo" => O::Saddo,
                    "bvusubo" => O::Usubo,
                    "bvssubo" => O::Ssubo,
                    "bvumulo" => O::Umulo,
                    "bvsmulo" => O::Smulo,
                    "bvsdivo" => O::Sdivo,
                    _ => panic!("unknown fixture operator"),
                };
                self.arena.intern_bv_overflow(op, args).unwrap()
            }
        }
    }
    fn problem(&mut self, roots: &[IrId]) -> BvProblem {
        self.arena.freeze_bv_problem(roots).unwrap()
    }
}
fn solve(problem: &BvProblem) -> Result<BvOutcome, ComposeError> {
    decide_bv(problem, &budget(), &control())
}
fn sat(problem: &BvProblem) -> Candidate {
    match solve(problem).unwrap() {
        BvOutcome::Satisfiable(c) => c,
        answer => panic!("expected satisfiable, got {answer:?}"),
    }
}
fn decoded(candidate: &Candidate, id: IrId) -> u32 {
    let node = candidate
        .nodes
        .iter()
        .find(|node| node.source == id)
        .unwrap();
    match candidate_value(node).unwrap() {
        Value::Word(v, _) => v,
        Value::Boolean(v) => u32::from(v),
    }
}
fn row_problem(
    name: &str,
    width: u32,
    values: &[u32],
    expected: &str,
    opposite: bool,
) -> (BvProblem, Vec<IrId>) {
    let mut f = Fixture::new(width, values.len());
    let words = f.words.clone();
    let output = f.operation(name, &words, width);
    let mut roots = Vec::new();
    for (&word, &value) in words.iter().zip(values) {
        let constant = f.constant(value, width);
        roots.push(f.arena.intern_bv_equal(word, constant).unwrap());
    }
    let root = if matches!(name, "bvneg" | "bvadd" | "bvsub" | "bvmul") {
        let c = f.constant(expected.parse().unwrap(), width);
        f.arena.intern_bv_equal(output, c).unwrap()
    } else if expected == "true" {
        output
    } else {
        f.boolean(Operator::Not, &[output])
    };
    roots.push(if opposite {
        f.boolean(Operator::Not, &[root])
    } else {
        root
    });
    (f.problem(&roots), words)
}

#[test]
fn bounded_bv_all_operands() {
    let mut decided = 0;
    let refused = 0;
    let mut operators = std::collections::BTreeSet::new();
    for row in include_str!("../../../tests/fixtures/bv/reference-vectors.tsv")
        .lines()
        .filter(|line| !line.starts_with('#') && !line.starts_with("operator") && !line.is_empty())
    {
        let cols = row.split('\t').collect::<Vec<_>>();
        let name = cols[0];
        let width = cols[1].parse().unwrap();
        let values = cols[2]
            .split(',')
            .map(|v| v.parse().unwrap())
            .collect::<Vec<u32>>();
        assert_eq!(&cols[4..], &["ok", "ok"]);
        let (problem, words) = row_problem(name, width, &values, cols[3], false);
        let candidate = sat(&problem);
        for (&word, &value) in words.iter().zip(&values) {
            assert_eq!(decoded(&candidate, word), value, "{row}");
        }
        let (opposite, _) = row_problem(name, width, &values, cols[3], true);
        assert_eq!(solve(&opposite), Ok(BvOutcome::Unsatisfiable), "{row}");
        operators.insert(name);
        decided += 1;
    }
    assert_eq!(operators.len(), 22);
    assert_eq!((decided, refused, decided + refused), (6860, 0, 6860));
}

#[test]
fn bv_first_layer_width_bound_is_four() {
    use crate::certify::bitblast_ops::BV_WIDTH_BOUND;
    assert_eq!(BV_WIDTH_BOUND, 4);
    let (problem, _) = row_problem("bvadd", 4, &[1, 2], "3", false);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let index = compiled
        .operations
        .iter()
        .position(|op| op.operator == "bvadd")
        .unwrap();
    let op_source = compiled.operations[index].source;
    assert!(check_bv_op(
        &accepted,
        &bv_record(&compiled.operations[index], &control()).unwrap()
    )
    .is_ok());
    let mut mutated = compiled;
    mutated.operations[index].width = 5;
    mutated.sealed_operations = mutated.operations.clone();
    assert!(
        matches!(check_operation_records(&mutated, &accepted, &control()),
        Err(ComposeError::Compare(source, CompareError::Shape(BvOpError::OperandLength { expected: 5, got: 4, .. }))) if source == op_source)
    );
    assert!(matches!(
        check_bv_op(
            &accepted,
            &bv_record(&mutated.operations[index], &control()).unwrap()
        ),
        Err(BvOpError::WidthTooLarge { width: 5 })
    ));
}

#[test]
fn bv1_overflow_and_comparison() {
    for a in 0..2 {
        for b in 0..2 {
            for (name, value) in [
                ("bvult", a == 0 && b == 1),
                ("bvslt", a == 1 && b == 0),
                ("bvule", a == 0 || b == 1),
                ("bvsle", a == 1 || b == 0),
                ("bvuaddo", a == 1 && b == 1),
                ("bvsaddo", a == 1 && b == 1),
                ("bvusubo", a == 0 && b == 1),
                ("bvssubo", a == 0 && b == 1),
            ] {
                let expected = if value { "true" } else { "false" };
                let (p, _) = row_problem(name, 1, &[a, b], expected, false);
                sat(&p);
                let (p, _) = row_problem(name, 1, &[a, b], expected, true);
                assert_eq!(solve(&p), Ok(BvOutcome::Unsatisfiable));
            }
            let (p, _) = row_problem("bvadd", 1, &[a, b], &(a ^ b).to_string(), false);
            sat(&p);
            let (p, _) = row_problem(
                "bvnego",
                1,
                &[a],
                if a == 1 { "true" } else { "false" },
                false,
            );
            sat(&p);
            for name in ["bvumulo", "bvsmulo", "bvsdivo"] {
                let expected = if name == "bvumulo" {
                    "false"
                } else if a == 1 && b == 1 {
                    "true"
                } else {
                    "false"
                };
                let (p, _) = row_problem(name, 1, &[a, b], expected, false);
                sat(&p);
                let (p, _) = row_problem(name, 1, &[a, b], expected, true);
                assert_eq!(solve(&p), Ok(BvOutcome::Unsatisfiable));
            }
        }
    }
}

#[test]
fn three_distinct_bv1_is_unsat() {
    for (width, count, expected_sat) in [(1, 3, false), (1, 2, true), (2, 3, true)] {
        let mut f = Fixture::new(width, count);
        let words = f.words.clone();
        let root = f.arena.intern_bv_distinct(&words).unwrap();
        let p = f.problem(&[root]);
        if expected_sat {
            let c = sat(&p);
            for i in 0..count {
                for j in 0..i {
                    assert_ne!(decoded(&c, words[i]), decoded(&c, words[j]));
                }
            }
        } else {
            assert_eq!(solve(&p), Ok(BvOutcome::Unsatisfiable));
        }
    }
}

#[test]
fn bounded_bv_signed_boundaries() {
    for width in 2..=4 {
        let min = 1 << (width - 1);
        let max = min - 1;
        let minus_one = (1 << width) - 1;
        for (name, values, expected) in [
            ("bvsaddo", vec![max, 1], "true"),
            ("bvsaddo", vec![min, minus_one], "true"),
            ("bvsaddo", vec![minus_one, 1], "false"),
            ("bvuaddo", vec![minus_one, 1], "true"),
            ("bvusubo", vec![0, 1], "true"),
            ("bvssubo", vec![min, 1], "true"),
            ("bvssubo", vec![max, minus_one], "true"),
            ("bvssubo", vec![minus_one, 1], "false"),
            ("bvnego", vec![min], "true"),
            ("bvnego", vec![max], "false"),
        ] {
            let (p, _) = row_problem(name, width, &values, expected, false);
            sat(&p);
            let (p, _) = row_problem(name, width, &values, expected, true);
            assert_eq!(solve(&p), Ok(BvOutcome::Unsatisfiable));
        }
    }
}
fn shared_problem() -> (BvProblem, IrId) {
    let mut f = Fixture::new(2, 2);
    let a = f.words[0];
    let b = f.words[1];
    let root = f.arena.intern_bv_compare(BvComparison::Ult, a, b).unwrap();
    let alias = f
        .arena
        .intern_bv_overflow(BvOverflow::Usubo, &[a, b])
        .unwrap();
    (f.problem(&[root, alias, root]), a)
}

#[test]
fn bv_shared_cones_keep_every_origin() {
    let (p, _) = shared_problem();
    let c = compile_bv(&p, &budget(), &control()).unwrap();
    assert_eq!(c.manifest.nodes.len(), p.nodes().len());
    assert_eq!(c.manifest.roots.len(), 3);
    assert_eq!(
        c.manifest.roots.iter().map(|r| r.0).collect::<Vec<_>>(),
        vec![0, 1, 2]
    );
    assert_eq!(c.manifest.roots[0].2, c.manifest.roots[1].2);
    assert_eq!(c.manifest.roots[0].2, c.manifest.roots[2].2);
    assert_eq!(c.manifest.atoms.len(), 2);
    assert_ne!(c.manifest.atoms[0].0, c.manifest.atoms[1].0);
    assert_eq!(c.manifest.atoms[0].1, c.manifest.atoms[1].1);
    for (source, node) in p.nodes().iter().zip(&c.manifest.nodes) {
        assert_eq!(source.id, node.source);
        assert_eq!(source.width.map(|w| w.get()), node.width);
        assert_eq!(node.edges.len(), node.width.unwrap_or(1) as usize);
    }
    validate_candidate(&p, &sat(&p)).unwrap();
}

#[test]
fn bv_checked_templates_are_deterministic() {
    let (p, _) = shared_problem();
    let a = compile_bv(&p, &budget(), &control()).unwrap();
    let b = compile_bv(&p, &budget(), &control()).unwrap();
    assert_eq!(a.manifest, b.manifest);
    assert!(a.payload == b.payload);
    assert_eq!(a.operations, b.operations);
    assert_eq!(a.payload.clauses, b.payload.clauses);
    assert_eq!(a.manifest.epoch, p.epoch());
    assert_eq!(a.manifest.template_version, 1);
    assert_eq!(
        a.manifest.widths,
        p.widths()
            .iter()
            .map(|&(s, w)| (s, w.get()))
            .collect::<Vec<_>>()
    );
}
fn model_for(c: &CompiledBv) -> Vec<LBool> {
    let token = check_bit_blast(&c.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    insert_accepted(c, &token, &mut solver, &control()).unwrap();
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    (0..solver.num_vars())
        .map(|i| solver.model_value(Var(i).pos()))
        .collect()
}

#[test]
fn bv_decode_checks_original_words() {
    let (p, a) = row_problem("bvadd", 2, &[1, 2], "3", false);
    let c = compile_bv(&p, &budget(), &control()).unwrap();
    let model = model_for(&c);
    let candidate = decode(&c, &c.manifest, &model).unwrap();
    let mut flipped = candidate.clone();
    flipped
        .nodes
        .iter_mut()
        .find(|n| n.source == a[0])
        .unwrap()
        .bits[0] ^= true;
    assert!(matches!(
        validate_candidate(&p, &flipped),
        Err(ComposeError::RootFalse(_))
    ));
    let mut missing = c.manifest.clone();
    missing
        .nodes
        .iter_mut()
        .find(|n| n.source == a[0])
        .unwrap()
        .edges
        .pop();
    assert_eq!(
        decode(&c, &missing, &model),
        Err(ComposeError::MissingBit(a[0]))
    );
    let mut swapped = c.manifest.clone();
    swapped
        .nodes
        .iter_mut()
        .find(|n| n.source == a[0])
        .unwrap()
        .edges
        .swap(0, 1);
    assert_eq!(
        decode(&c, &swapped, &model),
        Err(ComposeError::ManifestChanged)
    );
    let mut negated = c.manifest.clone();
    let n = negated.nodes.iter_mut().find(|n| n.source == a[0]).unwrap();
    n.edges[0] = n.edges[0].negate();
    assert_eq!(
        decode(&c, &negated, &model),
        Err(ComposeError::ManifestChanged)
    );
    let mut width = c.manifest.clone();
    width.nodes[0].width = Some(3);
    assert!(matches!(
        decode(&c, &width, &model),
        Err(ComposeError::WidthMismatch(_))
    ));
    assert!(matches!(
        decode(&c, &c.manifest, &[]),
        Err(ComposeError::MissingVariable(_))
    ));
    let mut undefined = model.clone();
    undefined.fill(LBool::Undef);
    assert!(matches!(
        decode(&c, &c.manifest, &undefined),
        Err(ComposeError::UndefinedBit(_))
    ));
    let mut wrong = candidate.clone();
    let output = p
        .nodes()
        .iter()
        .find(|n| n.kind == IrKind::BitVector(BvKind::Add))
        .unwrap()
        .id;
    wrong
        .nodes
        .iter_mut()
        .find(|n| n.source == output)
        .unwrap()
        .bits[0] ^= true;
    assert_eq!(
        validate_candidate(&p, &wrong),
        Err(ComposeError::ValueMismatch(output))
    );
}

#[test]
fn bv_payload_altered_after_acceptance_inserts_nothing() {
    let (p, _) = shared_problem();
    let mut c = compile_bv(&p, &budget(), &control()).unwrap();
    let token = check_bit_blast(&c.payload).unwrap();
    c.payload.clauses[0][0].positive ^= true;
    let mut solver = Solver::new(NoTheory);
    assert_eq!(
        insert_accepted(&c, &token, &mut solver, &control()),
        Err(ComposeError::PayloadChanged)
    );
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
}

#[test]
fn bv_operation_records_reject_before_insertion() {
    let (p, _) = row_problem("bvsub", 2, &[1, 2], "3", false);
    for mutation in 0..3 {
        let mut c = compile_bv(&p, &budget(), &control()).unwrap();
        let record = c
            .operations
            .iter_mut()
            .find(|r| r.operator == "bvsub")
            .unwrap();
        match mutation {
            0 => record.operator = "bvadd",
            1 => record.result.reverse(),
            _ => record.width = 1,
        }
        assert!(matches!(
            check_operation_record(record, &c.payload, &control()),
            Err(ComposeError::OperationRejected(_))
        ));
        let token = check_bit_blast(&c.payload).unwrap();
        let mut solver = Solver::new(NoTheory);
        assert!(matches!(
            insert_accepted(&c, &token, &mut solver, &control()),
            Err(ComposeError::OperationBindingChanged)
        ));
        assert_eq!(solver.num_vars(), 0);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    }
}

#[test]
fn bv_internal_owned_sat_only() {
    let mut f = Fixture::new(1, 0);
    let root = f.boolean(Operator::BoolConst(false), &[]);
    let p = f.problem(&[root]);
    let c = compile_bv(&p, &budget(), &control()).unwrap();
    let token = check_bit_blast(&c.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    insert_accepted(&c, &token, &mut solver, &control()).unwrap();
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
    assert_eq!(solver.stats().decisions, 0);
    assert_eq!(solve(&p), Ok(BvOutcome::Unsatisfiable));
    let (p, _) = shared_problem();
    let c = compile_bv(&p, &budget(), &control()).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert_eq!(
        check_compiled(&c, &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    assert_eq!(
        decide_bv(&p, &budget(), &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    let accepted = check_bit_blast(&c.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    insert_accepted(&c, &accepted, &mut solver, &control()).unwrap();
    assert_eq!(solver.num_vars(), c.payload.num_vars);
    for edge in c.manifest.nodes.iter().flat_map(|node| &node.edges) {
        if let BitRoot::Wire(lit) = wire_ref(*edge, &c.payload).unwrap() {
            assert!(solver.is_frozen(Var(c.payload.var_of[lit.wire as usize])));
        }
    }
    assert_eq!(
        decide_owned(&c, &mut solver, &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    assert!(solver.stats().decisions > 0);
    let timed = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        || std::time::Duration::from_secs(1),
    );
    assert_eq!(
        check_compiled(&c, &timed),
        Ok(BvOutcome::Unknown(StopReason::TimedOut))
    );
    let exhausted = control();
    assert_eq!(
        exhausted.exhaust(crate::check_control::ResourceKind::Memory),
        Err(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        ))
    );
    assert_eq!(
        check_compiled(&c, &exhausted),
        Ok(BvOutcome::Unknown(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        )))
    );
    sat(&p);
}

fn symbolic_formula(width: u32, variant: usize) -> BvProblem {
    let mut f = Fixture::new(width, 3);
    let a = f.words[0];
    let b = f.words[1];
    let c = f.words[2];
    let sum = f.arena.intern_bv_add(a, b).unwrap();
    let diff = f.arena.intern_bv_subtract(sum, c).unwrap();
    let arithmetic = f.arena.intern_bv_equal(diff, a).unwrap();
    let less = f.arena.intern_bv_compare(BvComparison::Slt, b, c).unwrap();
    let overflow = f
        .arena
        .intern_bv_overflow(BvOverflow::Saddo, &[a, b])
        .unwrap();
    let unsigned = f
        .arena
        .intern_bv_compare(BvComparison::Ule, sum, c)
        .unwrap();
    let borrow = f
        .arena
        .intern_bv_overflow(BvOverflow::Usubo, &[sum, c])
        .unwrap();
    let root = match variant {
        0 => f.boolean(Operator::And, &[arithmetic, less, overflow]),
        1 => {
            let n = f.boolean(Operator::Not, &[less]);
            f.boolean(Operator::And, &[arithmetic, n, overflow])
        }
        2 => f.boolean(Operator::Or, &[arithmetic, less, overflow]),
        3 => {
            let pair = f.boolean(Operator::Xor, &[arithmetic, less]);
            f.boolean(Operator::Xor, &[pair, overflow])
        }
        4 => {
            let consequent = f.boolean(Operator::Implies, &[less, overflow]);
            f.boolean(Operator::Implies, &[arithmetic, consequent])
        }
        5 => f.boolean(Operator::Ite, &[overflow, arithmetic, less]),
        6 => {
            let n = f.boolean(Operator::Not, &[borrow]);
            f.boolean(Operator::And, &[unsigned, n, arithmetic, overflow])
        }
        7 => {
            let n = f.boolean(Operator::Not, &[arithmetic]);
            f.boolean(Operator::And, &[arithmetic, n, less, overflow])
        }
        8 => {
            let bit = f.arena.intern_bv_bit_select(sum, width - 1).unwrap();
            f.boolean(Operator::And, &[bit, less, overflow])
        }
        _ => {
            let ne = f.arena.intern_bv_distinct(&[a, b, c]).unwrap();
            f.boolean(Operator::And, &[ne, less, overflow])
        }
    };
    f.problem(&[root])
}

#[test]
fn bv_symbolic_formulas_agree_with_exhaustive_enumeration() {
    let mut agreed = 0;
    let mut sat_count = 0;
    let mut unsat_count = 0;
    for width in 1..=4 {
        for variant in 0..10 {
            let p = symbolic_formula(width, variant);
            let inputs = p
                .nodes()
                .iter()
                .filter(|n| matches!(n.kind, IrKind::Ground(Operator::Apply(_))))
                .map(|n| n.id)
                .collect::<Vec<_>>();
            let limit = 1u32 << width;
            let mut solutions = Vec::new();
            for assignment in 0..limit.pow(inputs.len() as u32) {
                let mut n = assignment;
                let values = inputs
                    .iter()
                    .map(|&id| {
                        let v = n % limit;
                        n /= limit;
                        (id, Value::Word(v, width))
                    })
                    .collect::<FxHashMap<_, _>>();
                let evaluated = evaluate(&p, &values).unwrap();
                if p.roots().iter().all(|root| {
                    evaluated
                        .iter()
                        .any(|&(id, v)| id == root.node && v == Value::Boolean(true))
                }) {
                    solutions.push(
                        inputs
                            .iter()
                            .map(|id| match values[id] {
                                Value::Word(v, _) => v,
                                _ => unreachable!(),
                            })
                            .collect::<Vec<_>>(),
                    );
                }
            }
            match solve(&p).unwrap() {
                BvOutcome::Satisfiable(candidate) => {
                    let values = inputs
                        .iter()
                        .map(|&id| decoded(&candidate, id))
                        .collect::<Vec<_>>();
                    assert!(
                        solutions.contains(&values),
                        "width={width} variant={variant}"
                    );
                    sat_count += 1;
                }
                BvOutcome::Unsatisfiable => {
                    assert!(solutions.is_empty(), "width={width} variant={variant}");
                    unsat_count += 1;
                }
                answer => panic!("unexpected {answer:?}"),
            }
            agreed += 1;
        }
    }
    assert_eq!(agreed, 40);
    assert!(sat_count > 0 && unsat_count > 0);
}

#[test]
fn bv_reconstruction_retains_bits_outside_assertion_cone() {
    let mut f = Fixture::new(4, 1);
    let word = f.words[0];
    let sum = f.arena.intern_bv_add(word, word).unwrap();
    let root = f.arena.intern_bv_equal(sum, sum).unwrap();
    let p = f.problem(&[root]);
    let c = compile_bv(&p, &budget(), &control()).unwrap();
    assert_eq!(c.manifest.roots[0].2, AigLit::TRUE);
    assert_eq!(c.payload.roots, vec![BitRoot::True]);
    assert!(c.payload.num_vars >= 4);
    let candidate = sat(&p);
    validate_candidate(&p, &candidate).unwrap();
    assert_eq!(
        decoded(&candidate, sum),
        (2 * decoded(&candidate, word)) % 16
    );
}

/// `x = 5` and `y = x + 3`, with the sum node, under the eliminating terminal.
fn eliminated_sum() -> (BvProblem, IrId, IrId, Candidate, census::Counters) {
    let mut f = Fixture::new(4, 2);
    let (x, y) = (f.words[0], f.words[1]);
    let five = f.constant(5, 4);
    let three = f.constant(3, 4);
    let sum = f.arena.intern_bv_add(x, three).unwrap();
    let fixed = f.arena.intern_bv_equal(x, five).unwrap();
    let defined = f.arena.intern_bv_equal(y, sum).unwrap();
    let problem = f.problem(&[fixed, defined]);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    census::start();
    let (outcome, _) =
        decide_checked_with_remains(&compiled, &accepted, Elimination::Run, true, &control())
            .unwrap();
    let counters = census::take();
    let BvOutcome::Satisfiable(candidate) = outcome else {
        panic!("expected satisfiable, got {outcome:?}")
    };
    (problem, y, sum, candidate, counters)
}

#[test]
fn elimination_reads_eliminated_edges_back_from_the_reconstructed_model() {
    let (problem, y, sum, candidate, counters) = eliminated_sum();
    assert!(counters.bve_prefix_checked);
    assert!(counters.bve_edge_pivots > 0);
    validate_candidate(&problem, &candidate).unwrap();
    assert_eq!(decoded(&candidate, sum), 8);
    assert_eq!(decoded(&candidate, y), 8);
}

#[test]
fn elimination_keeps_root_literals_frozen() {
    let (_, _, _, _, counters) = eliminated_sum();
    assert!(counters.bve_prefix_checked);
    assert!(counters.bve_variables > 0);
    assert_eq!(counters.bve_root_pivots, 0);
}

#[test]
fn elimination_refutes_through_eliminated_edges_with_a_validating_receipt() {
    let mut f = Fixture::new(4, 2);
    let (x, y) = (f.words[0], f.words[1]);
    let five = f.constant(5, 4);
    let three = f.constant(3, 4);
    let nine = f.constant(9, 4);
    let sum = f.arena.intern_bv_add(x, three).unwrap();
    let fixed = f.arena.intern_bv_equal(x, five).unwrap();
    let defined = f.arena.intern_bv_equal(y, sum).unwrap();
    let wrong = f.arena.intern_bv_equal(y, nine).unwrap();
    let problem = f.problem(&[fixed, defined, wrong]);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    census::start();
    let (outcome, _) =
        decide_certified(&compiled, &accepted, Elimination::Run, true, &control()).unwrap();
    let counters = census::take();
    assert!(counters.bve_prefix_checked);
    assert!(counters.bve_edge_pivots > 0);
    let CertifiedBvOutcome::Unsatisfiable(receipt) = outcome else {
        panic!("expected a refutation receipt")
    };
    assert!(receipt.matches(&problem));
}

#[test]
fn refinement_limits_keep_manifest_edges_frozen() {
    let mut f = Fixture::new(4, 2);
    let (x, y) = (f.words[0], f.words[1]);
    let five = f.constant(5, 4);
    let three = f.constant(3, 4);
    let sum = f.arena.intern_bv_add(x, three).unwrap();
    let fixed = f.arena.intern_bv_equal(x, five).unwrap();
    let defined = f.arena.intern_bv_equal(y, sum).unwrap();
    let problem = f.problem(&[fixed, defined]);
    let refining = ComposeLimits::for_budget(&budget());
    let single = ComposeLimits {
        edge_pivots: true,
        ..refining
    };
    for (limits, eliminates_edges) in [(refining, false), (single, true)] {
        census::start();
        let (outcome, _) =
            decide_bv_certified_with_limits(&problem, &budget(), &limits, &control()).unwrap();
        let counters = census::take();
        assert!(matches!(outcome, CertifiedBvOutcome::Satisfiable(_)));
        assert!(counters.bve_prefix_checked);
        assert_eq!(counters.bve_edge_pivots > 0, eliminates_edges);
    }
}

#[test]
fn bv_empty_problem_and_true_root() {
    let mut f = Fixture::new(1, 0);
    let p = f.problem(&[]);
    assert!(sat(&p).nodes.is_empty());
    let root = f.boolean(Operator::BoolConst(true), &[]);
    let p = f.problem(&[root]);
    assert_eq!(sat(&p).nodes[0].bits, vec![true]);
}

#[test]
fn bv_boolean_sources_and_all_boolean_operations() {
    for a in [false, true] {
        for b in [false, true] {
            let mut f = Fixture::new(1, 0);
            let d = f.context.declare("p", &[], f.context.bool_sort()).unwrap();
            let p = f
                .arena
                .intern_application(d, &[], f.context.bool_sort(), &[])
                .unwrap();
            let d = f.context.declare("q", &[], f.context.bool_sort()).unwrap();
            let q = f
                .arena
                .intern_application(d, &[], f.context.bool_sort(), &[])
                .unwrap();
            let pin_p = if a { p } else { f.boolean(Operator::Not, &[p]) };
            let pin_q = if b { q } else { f.boolean(Operator::Not, &[q]) };
            let yes = f.boolean(Operator::BoolConst(true), &[]);
            let no = f.boolean(Operator::BoolConst(false), &[]);
            for (op, args, expected) in [
                (Operator::And, vec![p, q], a && b),
                (Operator::Or, vec![p, q], a || b),
                (Operator::Xor, vec![p, q], a ^ b),
                (Operator::Implies, vec![p, q], !a || b),
                (Operator::Ite, vec![p, yes, no], a),
                (Operator::Equal, vec![p, q], a == b),
                (Operator::Distinct, vec![p, q], a != b),
            ] {
                let output = f.boolean(op, &args);
                let root = if expected {
                    output
                } else {
                    f.boolean(Operator::Not, &[output])
                };
                sat(&f.problem(&[pin_p, pin_q, root]));
                let opposite = f.boolean(Operator::Not, &[root]);
                assert_eq!(
                    solve(&f.problem(&[pin_p, pin_q, opposite])),
                    Ok(BvOutcome::Unsatisfiable)
                );
            }
        }
    }
}

#[test]
fn bv_lowering_allowances_are_typed_and_recover() {
    let (p, _) = shared_problem();
    for allowance in 0..3 {
        let mut limits = budget();
        match allowance {
            0 => limits.max_vars = 0,
            1 => limits.max_clauses = 0,
            _ => limits.max_work = 0,
        };
        assert!(matches!(
            compile_bv(&p, &limits, &control()),
            Err(ComposeError::Lower(AigError::Exhausted { .. }) | ComposeError::NodeBudget { .. })
        ));
    }
    sat(&p);
}

#[test]
fn bv_projection_refusals_and_missing_origins() {
    let (problem, id) = shared_problem();
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    assert_eq!(word(&[], id), Err(ComposeError::MissingNode(id)));
    assert_eq!(
        boolean(&compiled.manifest.nodes, id),
        Err(ComposeError::WidthMismatch(id))
    );
    let original = compiled.manifest.nodes.clone();
    let bool_id = problem.roots()[0].node;
    assert_eq!(
        word(&original, bool_id),
        Err(ComposeError::WidthMismatch(bool_id))
    );
    let mut nodes = original.clone();
    nodes
        .iter_mut()
        .find(|n| n.source == id)
        .unwrap()
        .edges
        .pop();
    assert_eq!(word(&nodes, id), Err(ComposeError::WidthMismatch(id)));
    let mut nodes = original.clone();
    nodes
        .iter_mut()
        .find(|n| n.source == bool_id)
        .unwrap()
        .edges
        .clear();
    assert_eq!(
        boolean(&nodes, bool_id),
        Err(ComposeError::WidthMismatch(bool_id))
    );
    assert_eq!(
        operation_name(IrKind::Bound(0), id),
        Err(ComposeError::UnsupportedNode(id))
    );
    let mut aig = Aig::new();
    assert_eq!(
        compile_node(&mut aig, &[], IrKind::Bound(0), id, &[], None, None),
        Err(ComposeError::UnsupportedNode(id))
    );
    let kind = problem
        .nodes()
        .iter()
        .find(|n| matches!(n.kind, IrKind::Ground(Operator::Apply(_))))
        .unwrap()
        .kind;
    assert_eq!(
        compile_node(&mut aig, &[], kind, id, &[], Some(0), None),
        Err(ComposeError::Word(WordError::Empty))
    );
    assert_eq!(
        number(Value::Boolean(false), id),
        Err(ComposeError::WidthMismatch(id))
    );
    assert_eq!(
        truth(Value::Word(0, 1), id),
        Err(ComposeError::WidthMismatch(id))
    );
    let token = check_bit_blast(&compiled.payload).unwrap();
    compiled.manifest.nodes[0].edges.reverse();
    let mut solver = Solver::new(NoTheory);
    assert_eq!(
        insert_accepted(&compiled, &token, &mut solver, &control()),
        Err(ComposeError::ManifestChanged)
    );
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(
        check_compiled(&compiled, &control()),
        Err(ComposeError::ManifestChanged)
    );
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    compiled.operations.clear();
    let token = check_bit_blast(&compiled.payload).unwrap();
    assert_eq!(
        insert_accepted(&compiled, &token, &mut solver, &control()),
        Err(ComposeError::OperationBindingChanged)
    );
    assert_eq!(solver.num_vars(), 0);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    assert!(matches!(
        wire_ref(AigLit::of(u32::MAX, false), &compiled.payload),
        Err(ComposeError::MissingVariable(_))
    ));
}

#[test]
fn bv_candidate_shapes_and_false_root_reject() {
    let (problem, ids) = row_problem("bvadd", 2, &[1, 2], "3", false);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let model = model_for(&compiled);
    let original = decode(&compiled, &compiled.manifest, &model).unwrap();
    let mut candidate = original.clone();
    candidate.nodes.pop();
    assert_eq!(
        validate_candidate(&problem, &candidate),
        Err(ComposeError::ManifestChanged)
    );
    let mut candidate = original.clone();
    candidate.nodes[0].source = candidate.nodes[1].source;
    assert!(matches!(
        validate_candidate(&problem, &candidate),
        Err(ComposeError::MissingNode(_))
    ));
    let mut candidate = original.clone();
    candidate.nodes[0].width = Some(1);
    assert!(matches!(
        validate_candidate(&problem, &candidate),
        Err(ComposeError::WidthMismatch(_))
    ));
    let mut candidate = original.clone();
    candidate.nodes[0].bits.pop();
    assert!(matches!(
        validate_candidate(&problem, &candidate),
        Err(ComposeError::MissingBit(_))
    ));
    let mut manifest = compiled.manifest.clone();
    manifest.nodes.remove(0);
    assert!(matches!(
        decode(&compiled, &manifest, &model),
        Err(ComposeError::MissingNode(_))
    ));
    let mut inputs = FxHashMap::default();
    inputs.insert(ids[0], Value::Word(0, 2));
    assert!(matches!(
        evaluate(&problem, &inputs),
        Err(ComposeError::MissingNode(_))
    ));
    let mut bad_model = model.clone();
    let edge = projection(&compiled.manifest.nodes, ids[0]).unwrap().edges[0];
    let BitRoot::Wire(wire) = wire_ref(edge, &compiled.payload).unwrap() else {
        panic!("input is not constant")
    };
    let variable = compiled.payload.var_of[wire.wire as usize];
    bad_model[variable as usize] = LBool::from_bool(!model[variable as usize].is_true());
    assert!(matches!(
        decode(&compiled, &compiled.manifest, &bad_model),
        Err(ComposeError::RootFalse(_))
    ));
}

#[test]
fn bv_gate_and_record_shapes_reject_before_insertion() {
    let (problem, _) = shared_problem();
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    compiled.payload.clauses.pop();
    assert!(matches!(
        check_compiled(&compiled, &control()),
        Err(ComposeError::GateCheck(_))
    ));
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let original = &compiled.operations[0];
    for mutation in 0..7 {
        let mut record = original.clone();
        match mutation {
            0 => record.width = 0,
            1 => record.width = 5,
            2 => record.operands.clear(),
            3 => {
                record.result.clear();
            }
            4 => record.bit_index = Some(0),
            5 => {
                record.operands[0][0] = BitRoot::Wire(WireLit {
                    wire: u32::MAX,
                    negated: false,
                })
            }
            _ => record.operator = "unknown",
        }
        assert!(matches!(
            check_operation_record(&record, &compiled.payload, &control()),
            Err(ComposeError::OperationRejected(_))
        ));
    }
    let mut f = Fixture::new(2, 1);
    let input = f.words[0];
    let bit = f.arena.intern_bv_bit_select(input, 0).unwrap();
    let problem = f.problem(&[bit]);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let original = &compiled.operations[0];
    for index in [None, Some(2), Some(u32::MAX)] {
        let mut record = original.clone();
        record.bit_index = index;
        assert!(matches!(
            check_operation_record(&record, &compiled.payload, &control()),
            Err(ComposeError::OperationRejected(_))
        ));
    }
}

#[test]
fn bv_boolean_three_distinct_is_unsatisfiable() {
    let mut f = Fixture::new(1, 0);
    let mut inputs = Vec::new();
    for name in ["p", "q", "r"] {
        let d = f.context.declare(name, &[], f.context.bool_sort()).unwrap();
        inputs.push(
            f.arena
                .intern_application(d, &[], f.context.bool_sort(), &[])
                .unwrap(),
        );
    }
    let root = f.boolean(Operator::Distinct, &inputs);
    assert_eq!(solve(&f.problem(&[root])), Ok(BvOutcome::Unsatisfiable));
}

#[test]
fn bv_evaluator_agrees_with_all_reference_rows() {
    let mut count = 0;
    for row in include_str!("../../../tests/fixtures/bv/reference-vectors.tsv")
        .lines()
        .filter(|line| !line.starts_with('#') && !line.starts_with("operator") && !line.is_empty())
    {
        let cols = row.split('\t').collect::<Vec<_>>();
        let width = cols[1].parse().unwrap();
        let values = cols[2]
            .split(',')
            .map(|value| value.parse().unwrap())
            .collect::<Vec<u32>>();
        let (problem, words) = row_problem(cols[0], width, &values, cols[3], false);
        let inputs = words
            .iter()
            .zip(values)
            .map(|(&id, value)| (id, Value::Word(value, width)))
            .collect::<FxHashMap<_, _>>();
        let evaluated = evaluate(&problem, &inputs).unwrap();
        for root in problem.roots() {
            assert!(
                evaluated.contains(&(root.node, Value::Boolean(true))),
                "{row}"
            );
        }
        count += 1;
    }
    assert_eq!(count, 6860);
}

#[test]
fn bv_evaluator_false_root() {
    let mut f = Fixture::new(1, 0);
    let root = f.boolean(Operator::BoolConst(false), &[]);
    let problem = f.problem(&[root]);
    assert_eq!(
        evaluate(&problem, &FxHashMap::default()),
        Ok(vec![(root, Value::Boolean(false))])
    );
}

#[test]
fn bv_wrong_circuit_rejected_before_insertion() {
    let (problem, _) = row_problem("bvadd", 1, &[1, 1], "0", false);
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let record = compiled
        .operations
        .iter_mut()
        .find(|record| record.operator == "bvadd")
        .unwrap();
    let BitRoot::Wire(lit) = &mut record.result[0] else {
        panic!("symbolic sum")
    };
    lit.negated ^= true;
    compiled.sealed_operations = compiled.operations.clone();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    assert!(matches!(
        insert_accepted(&compiled, &accepted, &mut solver, &control()),
        Err(ComposeError::Compare(
            _,
            CompareError::ResultMismatch { bit: 0 }
        ))
    ));
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
}

#[test]
fn bv_last_operation_assignment_is_checked() {
    let mut f = Fixture::new(1, 1);
    let id = f.words[0];
    let mut aig = Aig::new();
    let a = aig.new_input();
    let b = aig.new_input();
    let output = aig.and(a.negate(), b.negate()).negate();
    let lowered = aig.lower(&[output], &budget(), &control()).unwrap();
    let payload = bridge(&aig, &lowered);
    check_bit_blast(&payload).unwrap();
    let record = OperationRecord {
        source: id,
        operator: "bvadd",
        width: 1,
        parameter: BvParameter::None,
        bit_index: None,
        operands: vec![
            vec![wire_ref(a, &payload).unwrap()],
            vec![wire_ref(b, &payload).unwrap()],
        ],
        result: vec![wire_ref(output, &payload).unwrap()],
    };
    assert_eq!(
        check_operation_record(&record, &payload, &control()),
        Err(ComposeError::OperationRejected(id))
    );
    let mut record = record;
    record.operands.clear();
    record.operator = "equal";
    record.result = vec![BitRoot::True];
    assert_eq!(
        check_operation_record(&record, &payload, &control()),
        Err(ComposeError::OperationRejected(id))
    );
    let root = f.arena.intern_bv_bit_select(id, 0).unwrap();
    sat(&f.problem(&[root]));
}

#[test]
fn bv_operation_records_cover_every_operation_node() {
    for width in 1..=4 {
        for variant in 0..10 {
            let problem = symbolic_formula(width, variant);
            let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
            let expected = problem
                .nodes()
                .iter()
                .filter(|node| !node.arguments.is_empty())
                .map(|node| node.id)
                .collect::<Vec<_>>();
            assert_eq!(
                compiled
                    .operations
                    .iter()
                    .map(|record| record.source)
                    .collect::<Vec<_>>(),
                expected
            );
            for record in &compiled.operations {
                let source = problem
                    .nodes()
                    .iter()
                    .find(|source| source.id == record.source)
                    .unwrap();
                let expected = source
                    .arguments
                    .iter()
                    .map(|&id| {
                        projection(&compiled.manifest.nodes, id)
                            .unwrap()
                            .edges
                            .iter()
                            .map(|&edge| wire_ref(edge, &compiled.payload).unwrap())
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                assert_eq!(record.operands, expected);
                assert_eq!(
                    record.result,
                    projection(&compiled.manifest.nodes, source.id)
                        .unwrap()
                        .edges
                        .iter()
                        .map(|&edge| wire_ref(edge, &compiled.payload).unwrap())
                        .collect::<Vec<_>>()
                );
                assert_eq!(
                    record.width,
                    projection(&compiled.manifest.nodes, source.arguments[0])
                        .unwrap()
                        .width
                        .unwrap_or(1)
                );
            }
        }
    }
}

#[test]
fn bv_empty_problem_stop_before_insertion() {
    let mut f = Fixture::new(1, 0);
    let root = f.boolean(Operator::BoolConst(false), &[]);
    let problem = f.problem(&[root]);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut solver = Solver::new(NoTheory);
    assert_eq!(
        insert_accepted(&compiled, &accepted, &mut solver, &stopped),
        Err(ComposeError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert_eq!(
        check_compiled(&compiled, &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    assert_eq!(solve(&problem), Ok(BvOutcome::Unsatisfiable));
}

#[test]
fn bv_atom_mappings_match_original_meanings() {
    let problems = [
        shared_problem().0,
        row_problem("bvadd", 2, &[1, 2], "3", false).0,
    ];
    for problem in problems {
        let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
        let model = model_for(&compiled);
        let candidate = decode(&compiled, &compiled.manifest, &model).unwrap();
        let values = candidate
            .nodes
            .iter()
            .map(|node| (node.source, candidate_value(node).unwrap()))
            .collect::<FxHashMap<_, _>>();
        let wires = compiled
            .payload
            .var_of
            .iter()
            .map(|&variable| match model[variable as usize] {
                LBool::True => true,
                LBool::False => false,
                LBool::Undef => panic!("unassigned wire"),
            })
            .collect::<Vec<_>>();
        assert_eq!(compiled.manifest.atoms.len(), problem.atoms().len());
        for &(id, kind) in problem.atoms() {
            let expected = match kind {
                AtomKind::Boolean(node) => truth(values[&node], node).unwrap(),
                AtomKind::Equality(left, right) => values[&left] == values[&right],
            };
            let matches = compiled
                .manifest
                .atoms
                .iter()
                .filter(|&&(atom, _)| atom == id)
                .collect::<Vec<_>>();
            assert_eq!(matches.len(), 1);
            let actual =
                root_value(wire_ref(matches[0].1, &compiled.payload).unwrap(), &wires).unwrap();
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn bv_payload_rebound_before_acceptance_inserts_nothing() {
    let mut fixture = Fixture::new(1, 0);
    let root = fixture.boolean(Operator::BoolConst(true), &[]);
    let problem = fixture.problem(&[root]);
    let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    compiled.payload.roots[0] = BitRoot::False;
    compiled.payload.clauses.push(Vec::new());
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    assert_eq!(
        insert_accepted(&compiled, &accepted, &mut solver, &control()),
        Err(ComposeError::PayloadChanged)
    );
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert_eq!(
        check_compiled(&compiled, &control()),
        Err(ComposeError::PayloadChanged)
    );
}

#[test]
fn bv_foreign_payload_token_inserts_nothing() {
    let mut fixture = Fixture::new(1, 0);
    let yes = fixture.boolean(Operator::BoolConst(true), &[]);
    let no = fixture.boolean(Operator::BoolConst(false), &[]);
    let compiled = compile_bv(&fixture.problem(&[yes]), &budget(), &control()).unwrap();
    let foreign = compile_bv(&fixture.problem(&[no]), &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&foreign.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    assert_eq!(
        insert_accepted(&compiled, &accepted, &mut solver, &control()),
        Err(ComposeError::PayloadChanged)
    );
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
}

#[test]
fn evaluate_checks_each_shift_kind_with_the_node_named() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, 2).unwrap();
    let x = context.declare("x", &[], sort).unwrap();
    let y = context.declare("y", &[], sort).unwrap();
    let x = arena.intern_bv_variable(&context, x).unwrap();
    let y = arena.intern_bv_variable(&context, y).unwrap();
    let shifts = [
        (arena.intern_bv_shl(x, y).unwrap(), "the logical left shift"),
        (
            arena.intern_bv_lshr(x, y).unwrap(),
            "the logical right shift",
        ),
        (
            arena.intern_bv_ashr(x, y).unwrap(),
            "the arithmetic right shift",
        ),
    ];
    for (node, name) in shifts {
        let root = arena.intern_bv_equal(node, node).unwrap();
        let problem = arena.freeze_bv_problem(&[root]).unwrap();
        let BvOutcome::Satisfiable(candidate) = decide_bv(&problem, &budget(), &control()).unwrap()
        else {
            panic!("{name} must be satisfiable")
        };
        assert!(
            wide::validate_candidate_controlled(
                &problem,
                &candidate,
                &control(),
                budget().max_work
            )
            .is_ok(),
            "{name} is independently checked"
        );
        assert!(candidate.nodes.iter().any(|value| value.source == node));
    }
}

#[test]
fn evaluate_checks_each_division_kind_with_the_node_named() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, 2).unwrap();
    let x = context.declare("x", &[], sort).unwrap();
    let y = context.declare("y", &[], sort).unwrap();
    let x = arena.intern_bv_variable(&context, x).unwrap();
    let y = arena.intern_bv_variable(&context, y).unwrap();
    let divisions = [
        (arena.intern_bv_udiv(x, y).unwrap(), "the unsigned division"),
        (
            arena.intern_bv_urem(x, y).unwrap(),
            "the unsigned remainder",
        ),
        (arena.intern_bv_sdiv(x, y).unwrap(), "the signed division"),
        (arena.intern_bv_srem(x, y).unwrap(), "the signed remainder"),
        (arena.intern_bv_smod(x, y).unwrap(), "the signed modulus"),
    ];
    for (node, name) in divisions {
        let root = arena.intern_bv_equal(node, node).unwrap();
        let problem = arena.freeze_bv_problem(&[root]).unwrap();
        let BvOutcome::Satisfiable(candidate) = decide_bv(&problem, &budget(), &control()).unwrap()
        else {
            panic!("{name} must be satisfiable")
        };
        assert!(
            wide::validate_candidate_controlled(
                &problem,
                &candidate,
                &control(),
                budget().max_work
            )
            .is_ok(),
            "{name} is independently checked"
        );
        assert!(candidate.nodes.iter().any(|value| value.source == node));
    }
}

mod operand_checks {
    use super::*;
    use std::collections::BTreeMap;

    type Counts = BTreeMap<&'static str, (usize, usize)>;

    fn record_counts(compiled: &CompiledBv) -> Counts {
        let accepted = check_bit_blast(&compiled.payload).unwrap();
        assert_eq!(
            check_operation_records(compiled, &accepted, &control()).unwrap(),
            compiled.operations.len()
        );
        let mut counts = Counts::new();
        let mut checker = CircuitChecker::new(&accepted);
        for record in &compiled.operations {
            let adapted = bv_record(record, &control()).unwrap();
            let dependent = match check_bv_op(&accepted, &adapted) {
                Ok(checked) => usize::from(!checked.dependent_wires.is_empty()),
                Err(BvOpError::WordMismatch { .. } | BvOpError::PredicateMismatch { .. }) => {
                    let receipt = checker
                        .check(&adapted, compiled.limits.compare_work, &control())
                        .unwrap_or_else(|error| panic!("{record:?}: {error:?}"));
                    assert!(receipt.matches(&accepted, &adapted));
                    0
                }
                Err(error) => panic!("{record:?}: {error:?}"),
            };
            let count = counts.entry(record.operator).or_default();
            count.0 += 1;
            count.1 += dependent;
        }
        counts
    }

    fn merge_counts(total: &mut Counts, counts: Counts) {
        for (kind, (records, dependent)) in counts {
            let entry = total.entry(kind).or_default();
            entry.0 += records;
            entry.1 += dependent;
        }
    }

    fn fixture_expr(
        f: &mut Fixture,
        vars: &BTreeMap<String, IrId>,
        tokens: &[&str],
        pos: &mut usize,
    ) -> IrId {
        let head = tokens[*pos];
        *pos += 1;
        if head != "(" {
            return vars[head];
        }
        let operator = tokens[*pos];
        *pos += 1;
        if operator == "_" {
            let value = tokens[*pos][2..].parse().unwrap();
            let width = tokens[*pos + 1].parse().unwrap();
            f.sort = f.arena.intern_bv_sort(&mut f.context, width).unwrap();
            *pos += 3;
            return f.constant(value, width);
        }
        let mut args = Vec::new();
        while tokens[*pos] != ")" {
            args.push(fixture_expr(f, vars, tokens, pos));
        }
        *pos += 1;
        let width = f.arena.bv_width(args[0]).ok().map(|w| w.get());
        if let Some(width) = width {
            f.sort = f.arena.intern_bv_sort(&mut f.context, width).unwrap();
        }
        match operator {
            "=" => {
                let equalities = args
                    .windows(2)
                    .map(|pair| {
                        if width.is_some() {
                            f.arena.intern_bv_equal(pair[0], pair[1]).unwrap()
                        } else {
                            f.boolean(Operator::Equal, pair)
                        }
                    })
                    .collect::<Vec<_>>();
                equalities
                    .into_iter()
                    .reduce(|a, b| f.boolean(Operator::And, &[a, b]))
                    .unwrap()
            }
            "distinct" if width.is_none() => f.boolean(Operator::Distinct, &args),
            "distinct" => f.operation("bvdistinct", &args, width.unwrap()),
            "not" => f.boolean(Operator::Not, &args),
            "and" => f.boolean(Operator::And, &args),
            "or" => f.boolean(Operator::Or, &args),
            "xor" => f.boolean(Operator::Xor, &args),
            "=>" => f.boolean(Operator::Implies, &args),
            "ite" => f.boolean(Operator::Ite, &args),
            name => f.operation(name, &args, width.unwrap()),
        }
    }

    #[test]
    fn every_fixture_operation_is_checked_without_skips() {
        let mut formulas = 0;
        let mut formula_counts = BTreeMap::new();
        for line in include_str!("../../../tests/fixtures/bv/formulas.tsv")
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#') && !l.starts_with("id\t"))
        {
            let fields = line.split('\t').collect::<Vec<_>>();
            let mut f = Fixture::new(1, 0);
            let mut vars = BTreeMap::new();
            for pair in fields[1].split_whitespace() {
                let (name, width) = pair.split_once(':').unwrap();
                let width = width.parse().unwrap();
                let sort = f.arena.intern_bv_sort(&mut f.context, width).unwrap();
                let d = f.context.declare(name, &[], sort).unwrap();
                vars.insert(
                    name.to_string(),
                    f.arena.intern_bv_variable(&f.context, d).unwrap(),
                );
            }
            let normalized = fields[2].replace('(', " ( ").replace(')', " ) ");
            let tokens = normalized.split_whitespace().collect::<Vec<_>>();
            let mut pos = 0;
            let root = fixture_expr(&mut f, &vars, &tokens, &mut pos);
            assert_eq!(pos, tokens.len());
            let problem = f.problem(&[root]);
            let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
            let accepted = check_bit_blast(&compiled.payload).unwrap();
            assert_eq!(
                check_operation_records(&compiled, &accepted, &control())
                    .unwrap_or_else(|e| panic!("{}: {}: {e:?}", fields[0], fields[2])),
                compiled.operations.len(),
                "{}",
                fields[0]
            );
            merge_counts(&mut formula_counts, record_counts(&compiled));
            formulas += 1;
        }
        assert_eq!(formulas, 490);
        let mut rows = 0;
        let mut row_counts = BTreeMap::new();
        for line in include_str!("../../../tests/fixtures/bv/reference-vectors.tsv")
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#') && !l.starts_with("operator"))
        {
            let fields = line.split('\t').collect::<Vec<_>>();
            let width = fields[1].parse().unwrap();
            let values = fields[2]
                .split(',')
                .map(|v| v.parse().unwrap())
                .collect::<Vec<_>>();
            for opposite in [false, true] {
                let (problem, _) = row_problem(fields[0], width, &values, fields[3], opposite);
                let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
                merge_counts(&mut row_counts, record_counts(&compiled));
            }
            rows += 1;
        }
        assert_eq!(rows, 6860);
        for name in [
            "bvneg", "bvnego", "bvadd", "bvsub", "bvmul", "bvuaddo", "bvsaddo", "bvusubo",
            "bvssubo", "bvumulo", "bvsmulo", "bvsdivo", "bvult", "bvule", "bvugt", "bvuge",
            "bvslt", "bvsle", "bvsgt", "bvsge", "equal", "distinct", "not", "and", "or", "xor",
            "implies", "ite", "bit",
        ] {
            let (formulas, formula_dependent) =
                formula_counts.get(name).copied().unwrap_or_default();
            let (rows, row_dependent) = row_counts.get(name).copied().unwrap_or_default();
            println!("operation-count {name} formulas={formulas} formula-dependent={formula_dependent} reference-rows={rows} reference-dependent={row_dependent}");
        }
        println!(
            "operation-total formulas={} formula-dependent={} reference-rows={} reference-dependent={}",
            formula_counts.values().map(|v| v.0).sum::<usize>(),
            formula_counts.values().map(|v| v.1).sum::<usize>(),
            row_counts.values().map(|v| v.0).sum::<usize>(),
            row_counts.values().map(|v| v.1).sum::<usize>()
        );
    }

    #[test]
    fn unknown_and_unrepresentable_records_are_refused() {
        let mut f = Fixture::new(1, 1);
        let source = f.words[0];
        let mut record = OperationRecord {
            source,
            operator: "unknown",
            width: 1,
            parameter: BvParameter::None,
            bit_index: None,
            operands: vec![vec![BitRoot::False]],
            result: vec![BitRoot::True],
        };
        assert!(
            matches!(bv_record(&record, &control()), Err(ComposeError::UnrepresentableOperation(id)) if id == source)
        );
        record.operator = "not";
        record.result.push(BitRoot::False);
        assert!(
            matches!(bv_record(&record, &control()), Err(ComposeError::UnrepresentableOperation(id)) if id == source)
        );
        let problem = f.problem(&[]);
        let mut compiled = compile_bv(&problem, &budget(), &control()).unwrap();
        compiled.operations = vec![record];
        compiled.sealed_operations = compiled.operations.clone();
        let token = check_bit_blast(&compiled.payload).unwrap();
        assert!(
            matches!(check_operation_records(&compiled, &token, &control()), Err(ComposeError::UnrepresentableOperation(id)) if id == source)
        );
    }

    #[test]
    fn adapter_maps_all_meanings_and_preserves_constant_bits() {
        let f = Fixture::new(1, 1);
        for name in [
            "bvneg", "bvnego", "bvadd", "bvsub", "bvmul", "bvuaddo", "bvsaddo", "bvusubo",
            "bvssubo", "bvumulo", "bvsmulo", "bvsdivo", "bvult", "bvule", "bvugt", "bvuge",
            "bvslt", "bvsle", "bvsgt", "bvsge", "equal", "distinct", "not", "and", "or", "xor",
            "implies", "ite", "bit",
        ] {
            let record = OperationRecord {
                source: f.words[0],
                operator: name,
                width: 1,
                parameter: BvParameter::None,
                bit_index: (name == "bit").then_some(0),
                operands: vec![vec![BitRoot::True], vec![BitRoot::False]],
                result: vec![BitRoot::False],
            };
            let adapted = bv_record(&record, &control()).unwrap();
            assert_eq!(adapted.operands, record.operands);
            let result = match adapted.result {
                BvResult::Word(bits) => bits,
                BvResult::Predicate(bit) => vec![bit],
            };
            assert_eq!(result, record.result);
        }
    }
    #[test]
    fn dependent_cut_definition_preserves_shared_result() {
        let expr = "(bvadd (bvneg a) (bvneg (bvmul (_ bv6 3) a)))";
        let mut f = Fixture::new(3, 1);
        let vars = BTreeMap::from([("a".to_string(), f.words[0])]);
        let normalized = expr.replace('(', " ( ").replace(')', " ) ");
        let tokens = normalized.split_whitespace().collect::<Vec<_>>();
        let word = fixture_expr(&mut f, &vars, &tokens, &mut 0);
        let root = f.arena.intern_bv_equal(word, word).unwrap();
        let problem = f.problem(&[root]);
        let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
        let token = check_bit_blast(&compiled.payload).unwrap();
        let record = compiled
            .operations
            .iter()
            .find(|record| record.operator == "bvadd")
            .unwrap();
        let adapted = bv_record(record, &control()).unwrap();
        assert_eq!(record.result[1], record.operands[1][2]);
        let accepted = check_bv_op(&token, &adapted).expect("shared gate keeps its definition");
        assert_eq!(accepted.independent_wires, vec![0, 5, 9]);
        assert_eq!(accepted.dependent_wires, vec![12]);
        assert_eq!(accepted.assignments, 8);
    }
    fn shared_result_fixture() -> (CompiledBv, usize) {
        let expr = "(bvadd (bvneg a) (bvneg (bvmul (_ bv6 3) a)))";
        let mut f = Fixture::new(3, 1);
        let vars = BTreeMap::from([("a".to_string(), f.words[0])]);
        let normalized = expr.replace('(', " ( ").replace(')', " ) ");
        let tokens = normalized.split_whitespace().collect::<Vec<_>>();
        let word = fixture_expr(&mut f, &vars, &tokens, &mut 0);
        let root = f.arena.intern_bv_equal(word, word).unwrap();
        let problem = f.problem(&[root]);
        let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
        let index = compiled
            .operations
            .iter()
            .position(|r| r.operator == "bvadd")
            .unwrap();
        (compiled, index)
    }

    #[test]
    fn shared_result_with_wrong_polarity_is_refused() {
        let (compiled, index) = shared_result_fixture();
        let token = check_bit_blast(&compiled.payload).unwrap();
        let mut record = bv_record(&compiled.operations[index], &control()).unwrap();
        let BvResult::Word(bits) = &mut record.result else {
            unreachable!()
        };
        let BitRoot::Wire(lit) = &mut bits[1] else {
            unreachable!()
        };
        lit.negated = false;
        assert!(matches!(
            check_bv_op(&token, &record),
            Err(BvOpError::WordMismatch { bit: 1, .. })
        ));
    }

    #[test]
    fn altered_dependent_definition_is_refused() {
        let (compiled, index) = shared_result_fixture();
        let mut payload = compiled.payload.clone();
        let payload = &mut *payload;
        payload.wires[12] = BitWire::And(
            WireLit {
                wire: 0,
                negated: false,
            },
            WireLit {
                wire: 5,
                negated: false,
            },
        );
        payload.clauses.clear();
        let sat = |lit: WireLit| SatLiteral {
            variable: payload.var_of[lit.wire as usize],
            positive: !lit.negated,
        };
        let flip = |mut lit: SatLiteral| {
            lit.positive ^= true;
            lit
        };
        for (wire, kind) in payload.wires.iter().enumerate() {
            if let BitWire::And(a, b) = kind {
                let out = SatLiteral {
                    variable: payload.var_of[wire],
                    positive: true,
                };
                payload.clauses.push(vec![flip(out), sat(*a)]);
                payload.clauses.push(vec![flip(out), sat(*b)]);
                payload
                    .clauses
                    .push(vec![out, flip(sat(*a)), flip(sat(*b))]);
            }
        }
        assert_eq!(payload.roots, vec![BitRoot::True]);
        let token = check_bit_blast(payload).expect("altered arena has its exact CNF");
        let record = bv_record(&compiled.operations[index], &control()).unwrap();
        assert!(
            matches!(check_bv_op(&token, &record), Err(BvOpError::WordMismatch { operands, bit: 1, .. }) if operands == vec![7, 6])
        );
    }
    #[test]
    fn adapter_preserves_word_conditionals_and_selected_indices() {
        let mut f = Fixture::new(1, 1);
        let source = f.words[0];
        let root = f.boolean(Operator::BoolConst(true), &[]);
        let problem = f.problem(&[root]);
        let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
        let payload = check_bit_blast(&compiled.payload).unwrap();
        let record = OperationRecord {
            source,
            operator: "ite",
            width: 1,
            parameter: BvParameter::None,
            bit_index: None,
            operands: vec![
                vec![BitRoot::True],
                vec![BitRoot::True, BitRoot::False, BitRoot::True, BitRoot::False],
                vec![BitRoot::False; 4],
            ],
            result: vec![BitRoot::True, BitRoot::False, BitRoot::True, BitRoot::False],
        };
        let adapted = bv_record(&record, &control()).unwrap();
        assert_eq!(adapted.width, 4);
        assert!(matches!(adapted.result, BvResult::Word(ref bits) if bits.len() == 4));
        assert_eq!(
            check_bv_op(&payload, &adapted)
                .expect("word conditional")
                .assignments,
            1
        );

        let record = OperationRecord {
            source,
            operator: "bit",
            width: 4,
            parameter: BvParameter::None,
            bit_index: Some(2),
            operands: vec![vec![
                BitRoot::False,
                BitRoot::False,
                BitRoot::True,
                BitRoot::False,
            ]],
            result: vec![BitRoot::True],
        };
        let adapted = bv_record(&record, &control()).unwrap();
        assert_eq!(adapted.op.parameter, BvParameter::Bit(2));
        assert_eq!(
            check_bv_op(&payload, &adapted)
                .expect("selected constant bit")
                .assignments,
            1
        );
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Value {
    Word(u32, u32),
    Boolean(bool),
}

fn signed(value: u32, width: u32) -> i64 {
    if value & (1 << (width - 1)) != 0 {
        i64::from(value) - (1i64 << width)
    } else {
        i64::from(value)
    }
}

fn number(value: Value, id: IrId) -> Result<(u32, u32), ComposeError> {
    match value {
        Value::Word(value, width) => Ok((value, width)),
        _ => Err(ComposeError::WidthMismatch(id)),
    }
}

fn truth(value: Value, id: IrId) -> Result<bool, ComposeError> {
    match value {
        Value::Boolean(value) => Ok(value),
        _ => Err(ComposeError::WidthMismatch(id)),
    }
}

pub(super) fn evaluate(
    problem: &BvProblem,
    inputs: &FxHashMap<IrId, Value>,
) -> Result<Vec<(IrId, Value)>, ComposeError> {
    let mut values = FxHashMap::default();
    let mut ordered = Vec::new();
    for node in problem.nodes() {
        let args = node
            .arguments
            .iter()
            .map(|id| {
                values
                    .get(id)
                    .copied()
                    .ok_or(ComposeError::MissingNode(*id))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let value = match node.kind {
            IrKind::Ground(Operator::Apply(_)) => *inputs
                .get(&node.id)
                .ok_or(ComposeError::MissingNode(node.id))?,
            IrKind::BitVector(BvKind::Constant(_)) => {
                let bits = node
                    .constant
                    .as_ref()
                    .ok_or(ComposeError::MissingBit(node.id))?;
                Value::Word(
                    bits.iter()
                        .enumerate()
                        .fold(0, |value, (i, &bit)| value | (u32::from(bit) << i)),
                    node.width.unwrap().get(),
                )
            }
            IrKind::BitVector(kind) => {
                let (a, width) = number(args[0], node.id)?;
                let sa = signed(a, width);
                let limit = 1u32 << width;
                let (b, _) = if args.len() == 2 {
                    number(args[1], node.id)?
                } else {
                    (0, width)
                };
                let sb = signed(b, width);
                let fits = |result: i64| {
                    result >= -(1i64 << (width - 1)) && result < (1i64 << (width - 1))
                };
                match kind {
                    BvKind::Add => Value::Word((a + b) % limit, width),
                    BvKind::Subtract => Value::Word((a + limit - b) % limit, width),
                    BvKind::Multiply => Value::Word((a * b) % limit, width),
                    BvKind::BitSelect(index) => Value::Boolean((a >> index) & 1 != 0),
                    BvKind::Compare(op) => Value::Boolean(match op {
                        BvComparison::Ult => a < b,
                        BvComparison::Ule => a <= b,
                        BvComparison::Ugt => a > b,
                        BvComparison::Uge => a >= b,
                        BvComparison::Slt => sa < sb,
                        BvComparison::Sle => sa <= sb,
                        BvComparison::Sgt => sa > sb,
                        BvComparison::Sge => sa >= sb,
                    }),
                    BvKind::Overflow(op) => Value::Boolean(match op {
                        BvOverflow::Nego => !fits(-sa),
                        BvOverflow::Uaddo => a + b >= limit,
                        BvOverflow::Saddo => !fits(sa + sb),
                        BvOverflow::Usubo => a < b,
                        BvOverflow::Ssubo => !fits(sa - sb),
                        BvOverflow::Umulo => a * b >= limit,
                        BvOverflow::Smulo => !fits(sa * sb),
                        BvOverflow::Sdivo => sb != 0 && !fits(sa / sb),
                    }),
                    BvKind::Negate
                    | BvKind::Udiv
                    | BvKind::Urem
                    | BvKind::Sdiv
                    | BvKind::Srem
                    | BvKind::Smod
                    | BvKind::Not
                    | BvKind::And
                    | BvKind::Or
                    | BvKind::Xor
                    | BvKind::Nand
                    | BvKind::Nor
                    | BvKind::Xnor
                    | BvKind::Comp
                    | BvKind::Concat
                    | BvKind::Extract(..)
                    | BvKind::Repeat(..)
                    | BvKind::ZeroExtend(..)
                    | BvKind::SignExtend(..)
                    | BvKind::RotateLeft(..)
                    | BvKind::RotateRight(..)
                    | BvKind::Shl
                    | BvKind::LShr
                    | BvKind::AShr => return Err(ComposeError::UnsupportedNode(node.id)),
                    BvKind::Constant(_) => unreachable!(),
                }
            }
            IrKind::Ground(op) => Value::Boolean(match op {
                Operator::BoolConst(true) => true,
                Operator::BoolConst(false) => false,
                Operator::Equal => args.windows(2).all(|pair| pair[0] == pair[1]),
                Operator::Distinct => {
                    (0..args.len()).all(|i| (i + 1..args.len()).all(|j| args[i] != args[j]))
                }
                Operator::Not => !truth(args[0], node.id)?,
                Operator::And => args.iter().all(|&v| v == Value::Boolean(true)),
                Operator::Or => args.contains(&Value::Boolean(true)),
                Operator::Xor => {
                    args.iter().filter(|&&v| v == Value::Boolean(true)).count() % 2 == 1
                }
                Operator::Implies => {
                    !args[..args.len() - 1]
                        .iter()
                        .all(|&v| v == Value::Boolean(true))
                        || truth(args[args.len() - 1], node.id)?
                }
                Operator::Ite => truth(
                    if truth(args[0], node.id)? {
                        args[1]
                    } else {
                        args[2]
                    },
                    node.id,
                )?,
                _ => return Err(ComposeError::UnsupportedNode(node.id)),
            }),
            _ => return Err(ComposeError::UnsupportedNode(node.id)),
        };
        values.insert(node.id, value);
        ordered.push((node.id, value));
    }
    Ok(ordered)
}

fn candidate_value(node: &DecodedNode) -> Result<Value, ComposeError> {
    if node.bits.len() != node.width.unwrap_or(1) as usize {
        return Err(ComposeError::MissingBit(node.source));
    }
    let value = node
        .bits
        .iter()
        .enumerate()
        .fold(0, |value, (i, &bit)| value | (u32::from(bit) << i));
    Ok(match node.width {
        Some(width) => Value::Word(value, width),
        None => Value::Boolean(value != 0),
    })
}

#[test]
fn selected_bit_has_checked_sat_and_unsat_cases_at_boundary_widths() {
    for width in [1, 4, 8, 64, 65] {
        let mut fixture = Fixture::new(width, 1);
        let selected = fixture
            .arena
            .intern_bv_bit_select(fixture.words[0], width - 1)
            .unwrap();
        let opposite = fixture.boolean(Operator::Not, &[selected]);
        for satisfiable in [true, false] {
            let roots = if satisfiable {
                vec![selected]
            } else {
                vec![selected, opposite]
            };
            let problem = fixture.problem(&roots);
            let (outcome, metrics) = checked_with_limits(
                &problem,
                &budget(),
                &ComposeLimits::for_budget(&budget()),
                &control(),
            )
            .unwrap();
            assert_eq!(metrics.operations_above_four, metrics.compare_accepted);
            if satisfiable {
                let BvOutcome::Satisfiable(candidate) = outcome else {
                    panic!("selected bit must be satisfiable")
                };
                wide::validate_candidate_controlled(
                    &problem,
                    &candidate,
                    &control(),
                    budget().max_work,
                )
                .unwrap();
                let variable = candidate
                    .nodes
                    .iter()
                    .find(|node| node.source == fixture.words[0])
                    .unwrap();
                assert!(variable.bits[usize::try_from(width - 1).unwrap()]);
            } else {
                assert_eq!(outcome, BvOutcome::Unsatisfiable);
            }
        }
    }
}
#[test]
fn allocation_bridge_returns_memory_stop() {
    let mut aig = Aig::new();
    let roots: Vec<_> = (0..4096).map(|_| aig.new_input()).collect();
    let lowered = aig.lower(&roots, &budget(), &control()).unwrap();
    let check_control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        bridge_with(&aig, &lowered, &check_control)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert!(matches!(result, Err(ComposeError::Stopped(actual)) if actual == reason));
    assert_eq!(check_control.poll(), Err(reason));
    assert!(bridge_with(&aig, &lowered, &control()).is_ok());
}

#[test]
fn bv_record_refuses_allocation_and_cancellation_with_typed_stop() {
    let (problem, _) = row_problem("bvadd", 4, &[1, 2], "3", false);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let index = compiled
        .operations
        .iter()
        .position(|operation| operation.operator == "bvadd")
        .unwrap();
    let record = &compiled.operations[index];
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    let check_control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || {
        bv_record(record, &check_control)
    });
    assert!(matches!(result, Err(ComposeError::Stopped(actual)) if actual == reason));
    assert_eq!(check_control.poll(), Err(reason));
    assert!(bv_record(record, &control()).is_ok());
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        bv_record(record, &stopped),
        Err(ComposeError::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn sealed_snapshot_copies_reserve_and_refuse_allocation() {
    use crate::certify::bitblast_work::WorkError;
    let (problem, _) = row_problem("bvadd", 4, &[1, 2], "3", false);
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let check_control = control();
    let mut work = Work::new(&check_control, usize::MAX).unwrap();
    let manifest = sealed_manifest(&mut work, &compiled.manifest).unwrap();
    assert_eq!(&manifest, &compiled.manifest);
    let mut work = Work::new(&check_control, usize::MAX).unwrap();
    let operations = sealed_operations(&mut work, &compiled.operations).unwrap();
    assert_eq!(&operations, &compiled.operations);
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    let check_control = control();
    let mut work = Work::new(&check_control, usize::MAX).unwrap();
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || {
        sealed_operations(&mut work, &compiled.operations)
    });
    assert!(matches!(result, Err(WorkError::Stopped(actual)) if actual == reason));
    assert_eq!(check_control.poll(), Err(reason));
    let check_control = control();
    let mut work = Work::new(&check_control, usize::MAX).unwrap();
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || {
        sealed_manifest(&mut work, &compiled.manifest)
    });
    assert!(matches!(result, Err(WorkError::Stopped(actual)) if actual == reason));
    assert_eq!(check_control.poll(), Err(reason));
}
