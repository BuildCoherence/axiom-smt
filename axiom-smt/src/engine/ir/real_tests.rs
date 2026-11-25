//! Tests for the real node kinds: construction at their sorts, the typed
//! source check, the linear product and division, exact constants, node
//! sharing, and a deep chain frozen without recursion.

use super::*;

fn fixture() -> (Context, IrArena, Sort, IrId, IrId) {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_real_sort(&mut context).unwrap();
    let x = context.declare("x", &[], sort).unwrap();
    let y = context.declare("y", &[], sort).unwrap();
    let x = arena.intern_real_variable(&context, x).unwrap();
    let y = arena.intern_real_variable(&context, y).unwrap();
    (context, arena, sort, x, y)
}

fn bool_node(arena: &mut IrArena) -> IrId {
    arena
        .intern_ground(Operator::BoolConst(true), arena.boolean, &[])
        .unwrap()
}

fn real_constant_r(arena: &mut IrArena, sort: Sort, value: i64) -> IrId {
    arena
        .intern_real_constant(sort, ExactRational::from_integer(ExactInteger::from(value)))
        .unwrap()
}

fn frozen_sort(problem: &RealProblem, node: IrId) -> Sort {
    problem
        .nodes()
        .iter()
        .find(|frozen| frozen.id == node)
        .unwrap()
        .sort
}

fn refuse(arena: &mut IrArena, node: IrId, expected: RealError) {
    assert_eq!(arena.freeze_real_problem(&[node]).unwrap_err(), expected);
}

/// (a) Every real kind is built through its intern function and freezes at
/// its own sort: seven carry the real sort, six carry the Boolean sort.
#[test]
fn every_kind_freezes_at_its_sort() {
    let (mut context, mut arena, sort, x, y) = fixture();
    let const_node = real_constant_r(&mut arena, sort, 5);
    let add = arena.intern_real_add(&[x, y]).unwrap();
    let sub = arena.intern_real_subtract(x, y).unwrap();
    let neg = arena.intern_real_negate(x).unwrap();
    let scale = arena
        .intern_real_scale(x, ExactRational::from_integer(ExactInteger::from(3)))
        .unwrap();
    let le = arena.intern_real_compare(RealComparison::Le, x, y).unwrap();
    let lt = arena.intern_real_compare(RealComparison::Lt, x, y).unwrap();
    let ge = arena.intern_real_compare(RealComparison::Ge, x, y).unwrap();
    let gt = arena.intern_real_compare(RealComparison::Gt, x, y).unwrap();
    let eq = arena.intern_real_equal(x, y).unwrap();
    let distinct = arena.intern_real_distinct(&[x, y]).unwrap();
    let ite = arena.intern_real_ite(lt, x, y).unwrap();
    // Negate is its own kind, not a Scale.
    assert!(matches!(
        arena.view(neg).unwrap().kind,
        IrKind::Real(RealKind::Negate)
    ));

    let real_sorted = [const_node, x, add, sub, neg, scale, ite];
    let bool_sorted = [le, lt, ge, gt, eq, distinct];
    for node in real_sorted {
        let frozen = arena.freeze_real_problem(&[node]).unwrap();
        assert_eq!(frozen_sort(&frozen, node), sort);
    }
    for node in bool_sorted {
        let frozen = arena.freeze_real_problem(&[node]).unwrap();
        assert_eq!(frozen_sort(&frozen, node), arena.boolean);
    }
    // A comparison and an equality each freeze as a Boolean atom.
    let le_frozen = arena.freeze_real_problem(&[le]).unwrap();
    assert_eq!(le_frozen.nodes().len(), 3);
    assert_eq!(le_frozen.atoms().len(), 1);
    assert_eq!(le_frozen.atoms()[0].1, AtomKind::Boolean(le));
    let eq_frozen = arena.freeze_real_problem(&[eq]).unwrap();
    assert_eq!(eq_frozen.atoms().len(), 1);
    assert_eq!(eq_frozen.atoms()[0].1, AtomKind::Equality(x, y));
    assert_eq!(real_sorted.len(), 7);
    assert_eq!(bool_sorted.len(), 6);
    // Boolean forms admitted by the source check: a declared Boolean
    // constant, a Boolean equality, a Boolean distinct and a Boolean ite.
    // Each freezes at the Boolean sort as a Boolean gate atom; none is an
    // arithmetic Equality atom.
    let boolean = arena.boolean;
    let b1 = context.declare("b1", &[], boolean).unwrap();
    let b2 = context.declare("b2", &[], boolean).unwrap();
    let b1 = arena.intern_application(b1, &[], boolean, &[]).unwrap();
    let b2 = arena.intern_application(b2, &[], boolean, &[]).unwrap();
    let frozen_b1 = arena.freeze_real_problem(&[b1]).unwrap();
    assert_eq!(frozen_sort(&frozen_b1, b1), boolean);
    assert_eq!(frozen_b1.atoms().len(), 1);
    assert_eq!(frozen_b1.atoms()[0].1, AtomKind::Boolean(b1));
    let bool_eq = arena
        .intern_ground(Operator::Equal, boolean, &[b1, b2])
        .unwrap();
    let frozen_bool_eq = arena.freeze_real_problem(&[bool_eq]).unwrap();
    assert_eq!(frozen_sort(&frozen_bool_eq, bool_eq), boolean);
    assert_eq!(frozen_bool_eq.atoms().len(), 1);
    assert_eq!(frozen_bool_eq.atoms()[0].1, AtomKind::Boolean(bool_eq));
    let bool_distinct = arena
        .intern_ground(Operator::Distinct, boolean, &[b1, b2])
        .unwrap();
    let frozen_distinct = arena.freeze_real_problem(&[bool_distinct]).unwrap();
    assert_eq!(
        frozen_distinct.atoms()[0].1,
        AtomKind::Boolean(bool_distinct)
    );
    let bool_ite = arena
        .intern_ground(Operator::Ite, boolean, &[b1, b2, b1])
        .unwrap();
    let frozen_ite = arena.freeze_real_problem(&[bool_ite]).unwrap();
    assert_eq!(frozen_ite.atoms()[0].1, AtomKind::Boolean(bool_ite));
}

/// (b) Every malformed use of the source check is refused with its typed
/// error. Twenty-two cases: Constant (3), Add (3), Subtract (3), Negate (3),
/// Scale (3), a Compare (3), a declared Boolean function (1), and equality,
/// distinct and ite over a declared sort (3). The old declared-Boolean-
/// constant refusal is admitted by the source check and is asserted in (a).
#[test]
fn malformed_uses_are_typed_refusals() {
    let (mut context, mut arena, sort, x, y) = fixture();
    let boolean = arena.boolean;
    let b = bool_node(&mut arena);

    let mut n = 0;
    // Constant: a Boolean result, one argument, and a missing value.
    let c_bool_result = arena
        .intern(
            IrKind::Real(RealKind::Constant(RealValueId(0))),
            boolean,
            &[],
            &[],
        )
        .unwrap();
    refuse(&mut arena, c_bool_result, RealError::NotReal(boolean));
    n += 1;
    let c_one_arg = arena
        .intern(
            IrKind::Real(RealKind::Constant(RealValueId(0))),
            sort,
            &[x],
            &[],
        )
        .unwrap();
    refuse(
        &mut arena,
        c_one_arg,
        RealError::Ir(IrError::Arity {
            expected: Arity::Exact(0),
            actual: 1,
        }),
    );
    n += 1;
    let c_missing = arena
        .intern(
            IrKind::Real(RealKind::Constant(RealValueId(999))),
            sort,
            &[],
            &[],
        )
        .unwrap();
    refuse(&mut arena, c_missing, RealError::MissingValue);
    n += 1;
    // Add: a Boolean operand, a Boolean result, and one operand.
    let add_bool_op = arena
        .intern(IrKind::Real(RealKind::Add), sort, &[x, b], &[])
        .unwrap();
    refuse(&mut arena, add_bool_op, RealError::NotReal(boolean));
    n += 1;
    let add_bool_result = arena
        .intern(IrKind::Real(RealKind::Add), boolean, &[x, y], &[])
        .unwrap();
    refuse(
        &mut arena,
        add_bool_result,
        RealError::ResultNotReal(boolean),
    );
    n += 1;
    let add_one_arg = arena
        .intern(IrKind::Real(RealKind::Add), sort, &[x], &[])
        .unwrap();
    refuse(
        &mut arena,
        add_one_arg,
        RealError::Ir(IrError::Arity {
            expected: Arity::AtLeast(2),
            actual: 1,
        }),
    );
    n += 1;
    // Subtract: a Boolean operand, a Boolean result, and one operand.
    let sub_bool_op = arena
        .intern(IrKind::Real(RealKind::Subtract), sort, &[x, b], &[])
        .unwrap();
    refuse(&mut arena, sub_bool_op, RealError::NotReal(boolean));
    n += 1;
    let sub_bool_result = arena
        .intern(IrKind::Real(RealKind::Subtract), boolean, &[x, y], &[])
        .unwrap();
    refuse(
        &mut arena,
        sub_bool_result,
        RealError::ResultNotReal(boolean),
    );
    n += 1;
    let sub_one_arg = arena
        .intern(IrKind::Real(RealKind::Subtract), sort, &[x], &[])
        .unwrap();
    refuse(
        &mut arena,
        sub_one_arg,
        RealError::Ir(IrError::Arity {
            expected: Arity::Exact(2),
            actual: 1,
        }),
    );
    n += 1;
    // Negate: a Boolean operand, a Boolean result, and two operands.
    let neg_bool_op = arena
        .intern(IrKind::Real(RealKind::Negate), sort, &[b], &[])
        .unwrap();
    refuse(&mut arena, neg_bool_op, RealError::NotReal(boolean));
    n += 1;
    let neg_bool_result = arena
        .intern(IrKind::Real(RealKind::Negate), boolean, &[x], &[])
        .unwrap();
    refuse(
        &mut arena,
        neg_bool_result,
        RealError::ResultNotReal(boolean),
    );
    n += 1;
    let neg_two_args = arena
        .intern(IrKind::Real(RealKind::Negate), sort, &[x, y], &[])
        .unwrap();
    refuse(
        &mut arena,
        neg_two_args,
        RealError::Ir(IrError::Arity {
            expected: Arity::Exact(1),
            actual: 2,
        }),
    );
    n += 1;
    // Scale: a Boolean operand, a Boolean result, and a missing factor.
    let scale_bool_op = arena
        .intern(
            IrKind::Real(RealKind::Scale(RealValueId(0))),
            sort,
            &[b],
            &[],
        )
        .unwrap();
    refuse(&mut arena, scale_bool_op, RealError::NotReal(boolean));
    n += 1;
    let scale_bool_result = arena
        .intern(
            IrKind::Real(RealKind::Scale(RealValueId(0))),
            boolean,
            &[x],
            &[],
        )
        .unwrap();
    refuse(
        &mut arena,
        scale_bool_result,
        RealError::ResultNotReal(boolean),
    );
    n += 1;
    let scale_missing_factor = arena
        .intern(
            IrKind::Real(RealKind::Scale(RealValueId(999))),
            sort,
            &[x],
            &[],
        )
        .unwrap();
    refuse(&mut arena, scale_missing_factor, RealError::MissingValue);
    n += 1;
    // A comparison: a Boolean operand, a Real result, and one operand.
    let le_bool_op = arena
        .intern(
            IrKind::Real(RealKind::Compare(RealComparison::Le)),
            boolean,
            &[x, b],
            &[],
        )
        .unwrap();
    refuse(&mut arena, le_bool_op, RealError::NotReal(boolean));
    n += 1;
    let le_real_result = arena
        .intern(
            IrKind::Real(RealKind::Compare(RealComparison::Le)),
            sort,
            &[x, y],
            &[],
        )
        .unwrap();
    refuse(
        &mut arena,
        le_real_result,
        RealError::ResultNotBoolean(sort),
    );
    n += 1;
    let le_one_arg = arena
        .intern(
            IrKind::Real(RealKind::Compare(RealComparison::Le)),
            boolean,
            &[x],
            &[],
        )
        .unwrap();
    refuse(
        &mut arena,
        le_one_arg,
        RealError::Ir(IrError::Arity {
            expected: Arity::Exact(2),
            actual: 1,
        }),
    );
    n += 1;
    // A declared Boolean function with one argument: declared Boolean
    // constants are admitted, declared functions are not.
    let fbool = context.declare("fbool", &[boolean], boolean).unwrap();
    let fbool_node = arena
        .intern_application(fbool, &[boolean], boolean, &[b])
        .unwrap();
    refuse(
        &mut arena,
        fbool_node,
        RealError::Ir(IrError::Arity {
            expected: Arity::Exact(0),
            actual: 1,
        }),
    );
    n += 1;
    // Equality, distinct and ite over a declared (arity-0) sort: neither
    // Real nor Boolean, so the source check refuses them.
    let s1 = context.fresh_sort("S1").unwrap();
    let u1 = context.declare("u1", &[], s1).unwrap();
    let u2 = context.declare("u2", &[], s1).unwrap();
    let u1 = arena.intern_application(u1, &[], s1, &[]).unwrap();
    let u2 = arena.intern_application(u2, &[], s1, &[]).unwrap();
    let eq_declared = arena
        .intern_ground(Operator::Equal, boolean, &[u1, u2])
        .unwrap();
    refuse(&mut arena, eq_declared, RealError::NotReal(s1));
    n += 1;
    let distinct_declared = arena
        .intern_ground(Operator::Distinct, boolean, &[u1, u2])
        .unwrap();
    refuse(&mut arena, distinct_declared, RealError::NotReal(s1));
    n += 1;
    let ite_declared = arena
        .intern_ground(Operator::Ite, s1, &[b, u1, u2])
        .unwrap();
    refuse(&mut arena, ite_declared, RealError::NotReal(s1));
    n += 1;
    assert_eq!(n, 22);
}

/// (c) The linear product and division: a constant times a term on either
/// side scales it; two constants multiply to a constant; a term times a term
/// and a division by a term are refused NonLinear; a division by a constant
/// scales by the reciprocal; a division by the constant zero is refused
/// DivisionByZero. Seven cases.
#[test]
fn product_and_division_are_linear_or_refused() {
    let (_context, mut arena, sort, x, y) = fixture();
    let c2 = real_constant_r(&mut arena, sort, 2);
    let c3 = real_constant_r(&mut arena, sort, 3);
    // constant times term, on either side -> Scale
    let s_left = arena.intern_real_mul(c2, x).unwrap();
    let s_right = arena.intern_real_mul(x, c2).unwrap();
    assert!(matches!(
        arena.view(s_left).unwrap().kind,
        IrKind::Real(RealKind::Scale(_))
    ));
    assert!(matches!(
        arena.view(s_right).unwrap().kind,
        IrKind::Real(RealKind::Scale(_))
    ));
    // constant times constant -> the constant's product
    let product = arena.intern_real_mul(c2, c3).unwrap();
    assert_eq!(
        arena.real_constant(product).unwrap(),
        ExactRational::from_integer(ExactInteger::from(6))
    );
    // term times term -> NonLinear
    assert_eq!(arena.intern_real_mul(x, y), Err(RealError::NonLinear));
    // division by a constant -> Scale by the reciprocal
    let quotient = arena.intern_real_div(x, c2).unwrap();
    assert!(matches!(
        arena.view(quotient).unwrap().kind,
        IrKind::Real(RealKind::Scale(_))
    ));
    let frozen = arena.freeze_real_problem(&[quotient]).unwrap();
    assert_eq!(
        frozen
            .nodes()
            .iter()
            .find(|node| node.id == quotient)
            .unwrap()
            .factor,
        Some(ExactRational::parse("1/2").unwrap())
    );
    // division by the constant zero -> DivisionByZero
    let c0 = real_constant_r(&mut arena, sort, 0);
    assert_eq!(arena.intern_real_div(x, c0), Err(RealError::DivisionByZero));
    // division by a term -> NonLinear
    assert_eq!(arena.intern_real_div(x, y), Err(RealError::NonLinear));
}

/// (d) Exact constants are kept exactly: a 400-bit numerator stays 400-bit,
/// 1/3 stays 1/3, -0 equals 0 and is the same node, and two builds of the
/// same constant give the same node. Four sub-cases.
#[test]
fn exact_constants_are_kept_and_shared() {
    let (_context, mut arena, sort, _, _) = fixture();
    // A 400-bit numerator is kept exactly.
    let big = ExactRational::from_integer(ExactInteger::from(2)).pow(399);
    assert_eq!(big.significant_bits(), 400);
    let big_node = arena.intern_real_constant(sort, big.clone()).unwrap();
    assert_eq!(arena.real_constant(big_node).unwrap(), big);
    // 1/3 is kept as 1/3, not truncated.
    let third = ExactRational::parse("1/3").unwrap();
    let third_node = arena.intern_real_constant(sort, third.clone()).unwrap();
    assert_eq!(arena.real_constant(third_node).unwrap(), third);
    assert_eq!(
        arena.real_constant(third_node).unwrap().numerator(),
        ExactInteger::from(1)
    );
    assert_eq!(
        arena.real_constant(third_node).unwrap().denominator(),
        ExactInteger::from(3)
    );
    // -0 equals 0 and freezes to the same node.
    let neg_zero = ExactRational::new(ExactInteger::from(0), ExactInteger::from(-1)).unwrap();
    let zero = ExactRational::from_integer(ExactInteger::from(0));
    assert_eq!(neg_zero, zero);
    let neg_zero_node = arena.intern_real_constant(sort, neg_zero.clone()).unwrap();
    let zero_node = arena.intern_real_constant(sort, zero.clone()).unwrap();
    assert_eq!(neg_zero_node, zero_node);
    assert_eq!(arena.real_constant(neg_zero_node).unwrap(), zero);
    // Two builds of the same constant give the same node.
    let a = arena
        .intern_real_constant(sort, ExactRational::from_integer(ExactInteger::from(7)))
        .unwrap();
    let b = arena
        .intern_real_constant(sort, ExactRational::from_integer(ExactInteger::from(7)))
        .unwrap();
    assert_eq!(a, b);
}

/// (e) Sharing: the same Add built twice is one node, and Subtract keeps its
/// operand order, so Subtract(a, b) is not Subtract(b, a). Two sub-cases.
#[test]
fn sharing_dedups_and_keeps_operand_order() {
    let (_context, mut arena, _sort, x, y) = fixture();
    let a1 = arena.intern_real_add(&[x, y]).unwrap();
    let a2 = arena.intern_real_add(&[x, y]).unwrap();
    assert_eq!(a1, a2);
    let s_ab = arena.intern_real_subtract(x, y).unwrap();
    let s_ba = arena.intern_real_subtract(y, x).unwrap();
    assert_ne!(s_ab, s_ba);
    // The operands stay in order.
    let frozen = arena.freeze_real_problem(&[s_ab]).unwrap();
    let snode = frozen.nodes().iter().find(|node| node.id == s_ab).unwrap();
    assert_eq!(&snode.arguments[..], &[x, y][..]);
}

/// (f) A deep right-nested chain of 200,000 Adds freezes on a small stack: the
/// source check walks iteratively, so the call depth stays bounded while the
/// pending stack (heap) grows.
#[test]
fn deep_add_chain_freezes_on_a_small_stack() {
    let (_context, mut arena, sort, _, _) = fixture();
    let depth = 200_000;
    let one = ExactRational::from_integer(ExactInteger::from(1));
    let mut bottom = arena
        .intern_real_constant(sort, ExactRational::from_integer(ExactInteger::from(0)))
        .unwrap();
    for _ in 0..depth {
        let operand = arena.intern_real_constant(sort, one.clone()).unwrap();
        bottom = arena.intern_real_add(&[operand, bottom]).unwrap();
    }
    let frozen = arena.freeze_real_problem(&[bottom]).unwrap();
    // depth Adds, plus the shared 0 and 1 constants.
    assert_eq!(frozen.nodes().len(), depth + 2);
}

/// The real sort is acquired by the bit-vector sort's means and is idempotent;
/// a foreign sort is refused at registration.
#[test]
fn real_sort_is_lazy_and_idempotent() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_real_sort(&mut context).unwrap();
    assert!(matches!(
        context.sort_descriptor(sort),
        Ok(SortDescriptor::Real)
    ));
    assert_eq!(arena.intern_real_sort(&mut context), Ok(sort));
    let foreign = arena.boolean;
    assert_eq!(
        arena.register_real_sort(&context, foreign),
        Err(RealError::NotReal(foreign))
    );
}
