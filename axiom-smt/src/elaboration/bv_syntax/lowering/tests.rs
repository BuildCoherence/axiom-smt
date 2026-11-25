use super::*;
use crate::engine::ir::{BvKind, IrKind};
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn prepared(prefix: &str, text: &str) -> (Environment, Prepared) {
    let mut reader = FormReader::new("lower.smt2");
    reader.feed(prefix.as_bytes()).unwrap();
    reader.finish();
    let mut environment = Environment::default();
    let mut census = super::super::driver::Census::default();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        super::super::driver::command(form, &mut environment, &mut census, &control(), usize::MAX)
            .unwrap();
    }
    let mut reader = FormReader::new("term.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("term")
    };
    let graph = super::super::prepare(form, &environment, &control(), usize::MAX).unwrap();
    (environment, graph)
}

fn translated(prefix: &str, text: &str) -> (Context, IrArena, Lowered) {
    let (environment, graph) = prepared(prefix, text);
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        &[graph],
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    (context, arena, result)
}

fn expected(name: &str) -> IrKind {
    use BvComparison as C;
    use BvOverflow as O;
    let bv = match name {
        "bvneg" => BvKind::Negate,
        "bvudiv" => BvKind::Udiv,
        "bvurem" => BvKind::Urem,
        "bvsdiv" => BvKind::Sdiv,
        "bvsrem" => BvKind::Srem,
        "bvsmod" => BvKind::Smod,
        "bvcomp" => BvKind::Comp,
        "bvnot" => BvKind::Not,
        "bvand" => BvKind::And,
        "bvor" => BvKind::Or,
        "bvxor" => BvKind::Xor,
        "bvnand" => BvKind::Nand,
        "bvnor" => BvKind::Nor,
        "bvxnor" => BvKind::Xnor,
        "bvadd" => BvKind::Add,
        "bvsub" => BvKind::Subtract,
        "bvmul" => BvKind::Multiply,
        "bvshl" => BvKind::Shl,
        "bvlshr" => BvKind::LShr,
        "bvashr" => BvKind::AShr,
        "concat" => BvKind::Concat,
        "extract" => BvKind::Extract(0, 0),
        "repeat" => BvKind::Repeat(2),
        "zero_extend" => BvKind::ZeroExtend(2),
        "sign_extend" => BvKind::SignExtend(2),
        "rotate_left" => BvKind::RotateLeft(2),
        "rotate_right" => BvKind::RotateRight(2),
        "bvult" => BvKind::Compare(C::Ult),
        "bvule" => BvKind::Compare(C::Ule),
        "bvugt" => BvKind::Compare(C::Ugt),
        "bvuge" => BvKind::Compare(C::Uge),
        "bvslt" => BvKind::Compare(C::Slt),
        "bvsle" => BvKind::Compare(C::Sle),
        "bvsgt" => BvKind::Compare(C::Sgt),
        "bvsge" => BvKind::Compare(C::Sge),
        "bvnego" => BvKind::Overflow(O::Nego),
        "bvuaddo" => BvKind::Overflow(O::Uaddo),
        "bvsaddo" => BvKind::Overflow(O::Saddo),
        "bvusubo" => BvKind::Overflow(O::Usubo),
        "bvssubo" => BvKind::Overflow(O::Ssubo),
        "bvumulo" => BvKind::Overflow(O::Umulo),
        "bvsmulo" => BvKind::Overflow(O::Smulo),
        "bvsdivo" => BvKind::Overflow(O::Sdivo),
        name => {
            return IrKind::Ground(match name {
                "not" => Ground::Not,
                "and" => Ground::And,
                "or" => Ground::Or,
                "xor" => Ground::Xor,
                "=>" => Ground::Implies,
                "=" => Ground::Equal,
                "distinct" => Ground::Distinct,
                "ite" => Ground::Ite,
                _ => panic!("unexpected operator {name}"),
            })
        }
    };
    IrKind::BitVector(bv)
}

#[test]
fn all_operator_kinds_and_operand_order() {
    let fixture = include_str!("../../../../tests/fixtures/bv-text/hand.tsv");
    let mut count = 0;
    let mut table = String::new();
    for row in fixture.lines().take(51) {
        let fields: Vec<_> = row.split('\t').collect();
        let (environment, graph) = prepared(fields[0], fields[1]);
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let result = lower(
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            usize::MAX,
        );
        let Kind::Apply {
            operator,
            arguments,
        } = &graph.nodes[graph.root].kind
        else {
            panic!("apply")
        };
        let description = if let Some(reason) = refusal(*operator) {
            assert_eq!(
                result.unwrap_err(),
                Failure::Refused(reason.clone()),
                "{row}"
            );
            format!("refused\t{reason:?}")
        } else {
            let result = result.unwrap();
            let view = arena.view(result.roots[0]).unwrap();
            assert_eq!(view.kind, expected(fields[4]), "{row}");
            let args: Vec<_> = view.arguments().collect();
            assert_eq!(args.len(), arguments.len(), "{row}");
            for (&input, output) in arguments.iter().zip(args) {
                match &graph.nodes[input].kind {
                    Kind::Boolean(value) => assert_eq!(
                        arena.view(output).unwrap().kind,
                        IrKind::Ground(Ground::BoolConst(*value))
                    ),
                    Kind::Literal(value) => {
                        let bits = arena.bv_constant_bits(output).unwrap();
                        for (index, bit) in bits.iter().enumerate() {
                            assert_eq!(
                                *bit,
                                value.bit(u64::try_from(index).unwrap()),
                                "{row} bit {index}"
                            );
                        }
                    }
                    _ => panic!("fixture operands are leaves"),
                }
            }
            let category = if matches!(operator, Operator::Equal | Operator::Implies) {
                "expansion"
            } else {
                "one node"
            };
            format!("{category}\t{:?}", view.kind)
        };
        table.push_str(&format!("{}\t{description}\n", fields[4]));
        count += 1;
    }
    for (text, value) in [("true", true), ("false", false)] {
        let (_, arena, result) = translated("", text);
        assert_eq!(
            arena.view(result.roots[0]).unwrap().kind,
            IrKind::Ground(Ground::BoolConst(value))
        );
        table.push_str(&format!("{text}\tone node\tBoolConst({value})\n"));
        count += 1;
    }
    let (_, arena, result) = translated("", "(let ((x #b101)) (bvnot x))");
    assert_eq!(
        arena.view(result.roots[0]).unwrap().kind,
        IrKind::BitVector(BvKind::Not)
    );
    table.push_str("let\texpansion\treader alias; no engine node\n");
    count += 1;
    assert_eq!(count, 54);
    if let Ok(path) = std::env::var("BV_LOWER_TABLE_OUTPUT") {
        std::fs::write(path, table).unwrap();
    }
}

#[test]
fn extract_indices_and_concat_parts() {
    let (_, arena, result) = translated("", "((_ extract 3 1) (concat #b101 #b01))");
    let root = arena.view(result.roots[0]).unwrap();
    assert_eq!(root.kind, IrKind::BitVector(BvKind::Extract(3, 1)));
    let concat = arena.view(root.arguments().next().unwrap()).unwrap();
    assert_eq!(concat.kind, IrKind::BitVector(BvKind::Concat));
    let args: Vec<_> = concat.arguments().collect();
    assert_eq!(
        arena.bv_constant_bits(args[0]).unwrap(),
        [true, false, true]
    );
    assert_eq!(arena.bv_constant_bits(args[1]).unwrap(), [true, false]);
}

#[test]
fn adjacent_equalities_of_two_three_and_five() {
    let prefix = "(declare-const a (_ BitVec 3))(declare-const b (_ BitVec 3))(declare-const c (_ BitVec 3))(declare-const d (_ BitVec 3))(declare-const e (_ BitVec 3))";
    for count in [2, 3, 5] {
        let names = ["a", "b", "c", "d", "e"];
        let text = format!("(= {})", names[..count].join(" "));
        let (_, arena, result) = translated(prefix, &text);
        let vars: HashMap<_, _> = result
            .variables
            .iter()
            .map(|v| (v.name.as_str(), v.node))
            .collect();
        let mut pairs = Vec::new();
        let mut pending = vec![result.roots[0]];
        while let Some(id) = pending.pop() {
            let view = arena.view(id).unwrap();
            let args: Vec<_> = view.arguments().collect();
            match view.kind {
                IrKind::Ground(Ground::And) => pending.extend(args.into_iter().rev()),
                IrKind::Ground(Ground::Equal) => pairs.push(args),
                kind => panic!("{kind:?}"),
            }
        }
        assert_eq!(
            pairs,
            names[..count]
                .windows(2)
                .map(|pair| vec![vars[pair[0]], vars[pair[1]]])
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn implication_nests_right() {
    let (_, arena, result) = translated(
        "(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)",
        "(=> a b c)",
    );
    let nodes: Vec<_> = ["a", "b", "c"]
        .iter()
        .map(|name| {
            result
                .variables
                .iter()
                .find(|v| v.name == *name)
                .unwrap()
                .node
        })
        .collect();
    let root = arena.view(result.roots[0]).unwrap();
    assert_eq!(root.kind, IrKind::Ground(Ground::Implies));
    let args: Vec<_> = root.arguments().collect();
    assert_eq!(args[0], nodes[0]);
    let right = arena.view(args[1]).unwrap();
    assert_eq!(right.kind, IrKind::Ground(Ground::Implies));
    assert_eq!(right.arguments().collect::<Vec<_>>(), nodes[1..]);
}

#[test]
fn distinct_keeps_all_four_operands() {
    let (_, arena, result) = translated("(declare-const a (_ BitVec 3))(declare-const b (_ BitVec 3))(declare-const c (_ BitVec 3))(declare-const d (_ BitVec 3))", "(distinct a b c d)");
    let root = arena.view(result.roots[0]).unwrap();
    assert_eq!(root.kind, IrKind::Ground(Ground::Distinct));
    assert_eq!(
        root.arguments().collect::<Vec<_>>(),
        ["a", "b", "c", "d"]
            .iter()
            .map(|name| result
                .variables
                .iter()
                .find(|v| v.name == *name)
                .unwrap()
                .node)
            .collect::<Vec<_>>()
    );
}

#[test]
fn constant_two_hundred_bits_exact() {
    let bits: Vec<_> = (0..200)
        .map(|i| i % 7 == 0 || i == 199 || i == 65)
        .collect();
    let text: String = bits
        .iter()
        .rev()
        .map(|bit| if *bit { '1' } else { '0' })
        .collect();
    let (_, arena, result) = translated("", &format!("#b{text}"));
    assert_eq!(arena.bv_constant_bits(result.roots[0]).unwrap(), bits);
}

#[test]
fn thousand_uses_lowered_once() {
    let text = format!(
        "(let ((shared (bvsub #b101 #b011))) (= {}))",
        vec!["shared"; 1000].join(" ")
    );
    let (environment, graph) = prepared("", &text);
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let result = lower(
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    assert_eq!(result.prepared_nodes, graph.nodes.len());
    assert_eq!(graph.nodes.len(), 4);
}

#[test]
fn declarations_share_and_definitions_are_not_variables() {
    let (context, arena, result) = translated("(declare-const x (_ BitVec 3))(declare-const |unused name| Bool)(define-fun f ((p (_ BitVec 3))) (_ BitVec 3) (bvadd p p))(define-fun k () (_ BitVec 3) #b101)", "(= (f x) (bvadd x x) k)");
    let mut names: Vec<_> = result.variables.iter().map(|v| v.name.as_str()).collect();
    names.sort_unstable();
    assert_eq!(names, ["unused name", "x"]);
    assert_eq!(context.storage_stats().live_declarations, 2);
    let mut pending = vec![result.roots[0]];
    while let Some(id) = pending.pop() {
        let view = arena.view(id).unwrap();
        if let IrKind::Ground(Ground::Apply(_)) = view.kind {
            assert_eq!(
                id,
                result
                    .variables
                    .iter()
                    .find(|v| v.name == "x")
                    .unwrap()
                    .node
            );
        }
        pending.extend(view.arguments());
    }
}

#[test]
fn depth_two_hundred_thousand() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let text = format!(
                "{}#b1{}",
                "(bvadd #b0 ".repeat(200_000),
                ")".repeat(200_000)
            );
            let (_, arena, result) = translated("", &text);
            assert_eq!(arena.bv_width(result.roots[0]).unwrap().get(), 1);
            assert_eq!(result.prepared_nodes, 400_001);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn stop_and_budget_return_no_roots() {
    let (environment, graph) = prepared("", "(= #b0 #b1 #b0)");
    for budget in 0..5 {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        assert!(
            matches!(lower(std::slice::from_ref(&graph), &environment, &mut context, &mut arena, &control(), budget), Err(Failure::Incomplete { bound }) if bound == budget)
        );
    }
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &[graph],
            &environment,
            &mut context,
            &mut arena,
            &control,
            usize::MAX
        )
        .unwrap_err(),
        Failure::Stopped(StopReason::Cancelled)
    );
    assert_eq!(arena.len(), 0);
}

#[test]
fn stop_inside_lowering_is_polled() {
    use std::cell::Cell;
    use std::time::Duration;
    let (environment, graph) = prepared(
        "",
        &format!("{}#b1{}", "(bvadd #b0 ".repeat(2000), ")".repeat(2000)),
    );
    let polls = std::rc::Rc::new(Cell::new(0));
    let observed = std::rc::Rc::clone(&polls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(2)),
            ..CheckLimits::default()
        },
        move || {
            let n = observed.get();
            observed.set(n + 1);
            Duration::from_secs(n)
        },
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        lower(
            &[graph],
            &environment,
            &mut context,
            &mut arena,
            &control,
            usize::MAX
        )
        .unwrap_err(),
        Failure::Stopped(StopReason::TimedOut)
    );
    assert_eq!(polls.get(), 3);
}

#[test]
fn literal_width_is_refused_before_allocating_bits() {
    for literal in ["(_ bv0 4294967295)", "#b00000000000000000000", "#x00000"] {
        let (environment, graph) = prepared("", literal);
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        assert!(matches!(
            lower(
                &[graph],
                &environment,
                &mut context,
                &mut arena,
                &control(),
                16
            ),
            Err(Failure::Incomplete { bound: 16 })
        ));
    }
}

#[test]
fn literal_width_budget_is_cumulative_and_exact() {
    let (environment, graph) = prepared("", "(= #b0000 #b0001)");
    for (bound, succeeds) in [(10, false), (11, true)] {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let result = lower(
            std::slice::from_ref(&graph),
            &environment,
            &mut context,
            &mut arena,
            &control(),
            bound,
        );
        assert_eq!(result.is_ok(), succeeds, "bound{bound}: {result:?}");
    }
}
