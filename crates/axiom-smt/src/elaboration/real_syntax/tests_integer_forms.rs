use super::*;

#[test]
fn integer_literals_and_domains() {
    let e = env(RealSyntaxLogic::QfLia);
    for n in ["0", "1", "42"] {
        let g = ok(&e, n);
        assert_eq!(g.nodes[g.root].sort(), RealSyntaxSort::Integer);
        value(&e, n, n);
    }
    let e = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    assert_eq!(ok(&e, "42").nodes[0].sort(), RealSyntaxSort::Real);
}
#[test]
fn integer_wide_integers() {
    let e = env(RealSyntaxLogic::QfLia);
    for n in [
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551616",
        "340282366920938463463374607431768211456",
    ] {
        value(&e, n, n);
    }
    let n = "9".repeat(10000);
    value(&e, &n, &n);
}
#[test]
fn integer_excluded_literals() {
    let e = env(RealSyntaxLogic::QfLia);
    refused(&e, "1.0", "OutsideLogic");
    refused(&e, "-1", "UnknownSymbol");
    for s in ["#b01", "#xff", "\"hello\""] {
        refused(&e, s, "OutsideLogic");
    }
    let mut r = FormReader::new("bad.smt2");
    r.feed(b"01").unwrap();
    r.finish();
    assert!(r.advance().is_err());
}
#[test]
fn integer_boolean_constants() {
    let e = env(RealSyntaxLogic::QfLia);
    assert_eq!(ok(&e, "true").nodes[0].sort(), RealSyntaxSort::Boolean);
    assert_eq!(ok(&e, "false").nodes[0].sort(), RealSyntaxSort::Boolean);
    refused(&e, "(true)", "Arity");
    refused(&e, "(false x)", "Arity");
}
#[test]
fn integer_negation() {
    let e = env(RealSyntaxLogic::QfLia);
    retained(&e, "(not b)", RealSyntaxOperator::Not, 1);
    for s in ["(not)", "(not b c)"] {
        refused(&e, s, "Arity");
    }
    refused(&e, "(not x)", "SortMismatch");
}
#[test]
fn integer_boolean_nary() {
    let e = env(RealSyntaxLogic::QfLia);
    for (s, op) in [
        ("and", RealSyntaxOperator::And),
        ("or", RealSyntaxOperator::Or),
        ("xor", RealSyntaxOperator::Xor),
    ] {
        retained(&e, &format!("({s} b c d)"), op, 3);
        refused(&e, &format!("({s} b)"), "Arity");
        refused(&e, &format!("({s})"), "Arity");
    }
}
#[test]
fn integer_right_associative_implication_both_domains() {
    for logic in [RealSyntaxLogic::QfLia, RealSyntaxLogic::QfLra] {
        let e = env(logic);
        retained(&e, "(=> false true false)", RealSyntaxOperator::Implies, 3);
        refused(&e, "(=> b)", "Arity");
    }
}
#[test]
fn integer_equality_chains() {
    let e = env(RealSyntaxLogic::QfLia);
    retained(&e, "(= x y z)", RealSyntaxOperator::Equal, 3);
    retained(&e, "(= b c d)", RealSyntaxOperator::Equal, 3);
    refused(&e, "(= x b)", "SortMismatch");
}
#[test]
fn integer_order_chains() {
    let e = env(RealSyntaxLogic::QfLia);
    for (op, s) in [
        (RealSyntaxOperator::Lt, "<"),
        (RealSyntaxOperator::Leq, "<="),
        (RealSyntaxOperator::Gt, ">"),
        (RealSyntaxOperator::Geq, ">="),
    ] {
        retained(&e, &format!("({s} 1 2 3 0)"), op, 4);
    }
}
#[test]
fn integer_distinct_all_pairs() {
    retained(
        &env(RealSyntaxLogic::QfLia),
        "(distinct 0 1 0)",
        RealSyntaxOperator::Distinct,
        3,
    );
}
#[test]
fn integer_unary_minus() {
    let e = env(RealSyntaxLogic::QfLia);
    for (s, v) in [
        ("(- 7)", "-7"),
        ("(- 0)", "0"),
        ("(- 18446744073709551616)", "-18446744073709551616"),
    ] {
        value(&e, s, v);
        retained(&e, s, RealSyntaxOperator::Sub, 1);
    }
}
#[test]
fn integer_ordered_subtraction() {
    let e = env(RealSyntaxLogic::QfLia);
    value(&e, "(- 10 3)", "7");
    value(&e, "(- 10 3 2)", "5");
}
#[test]
fn integer_sums() {
    let e = env(RealSyntaxLogic::QfLia);
    retained(&e, "(+ x y 3)", RealSyntaxOperator::Add, 3);
    value(&e, "(+ 1 2 3 4)", "10");
}
#[test]
fn integer_linear_products() {
    let e = env(RealSyntaxLogic::QfLia);
    for s in ["(* 2 3 x)", "(* (+ 1 2) x)", "(* (- 2) x)"] {
        ok(&e, s);
    }
    value(&e, "(* 2 3 4)", "24");
}
#[test]
fn integer_nonlinear_refusal() {
    let e = env(RealSyntaxLogic::QfLia);
    for s in [
        "(* x y)",
        "(* x y 2)",
        "(* 0 x y)",
        "(let ((a x) (q y)) (* a q))",
    ] {
        refused(&e, s, "NotLinearProduct");
    }
}
#[test]
fn integer_euclidean_division_signs() {
    let e = env(RealSyntaxLogic::QfLia);
    for (s, v) in [
        ("(div 7 3)", "2"),
        ("(div (- 7) 3)", "-3"),
        ("(div 7 (- 3))", "-2"),
        ("(div (- 7) (- 3))", "3"),
    ] {
        value(&e, s, v);
        retained(&e, s, RealSyntaxOperator::IntegerDiv, 2);
    }
}
#[test]
fn integer_left_associative_division() {
    let e = env(RealSyntaxLogic::QfLia);
    value(&e, "(div 20 2 3)", "3");
    ok(&e, "(div x (+ 1 2))");
    value(&e, "(div 18446744073709551616 2)", "9223372036854775808");
    refused(&e, "(div x 2 y)", "NotLinearDivisor");
}
#[test]
fn integer_euclidean_modulus() {
    let e = env(RealSyntaxLogic::QfLia);
    for (s, v) in [
        ("(mod 7 3)", "1"),
        ("(mod (- 7) 3)", "2"),
        ("(mod 7 (- 3))", "1"),
        ("(mod (- 7) (- 3))", "2"),
        ("(mod 0 3)", "0"),
    ] {
        value(&e, s, v);
    }
    refused(&e, "(mod 7 3 2)", "Arity");
}
#[test]
fn integer_divisor_guards() {
    let e = env(RealSyntaxLogic::QfLia);
    for op in ["div", "mod"] {
        refused(&e, &format!("({op} x y)"), "NotLinearDivisor");
        for zero in ["0", "(- 2 2)"] {
            refused(&e, &format!("({op} x {zero})"), "ZeroDivisor");
        }
    }
}
#[test]
fn integer_absolute_value() {
    let e = env(RealSyntaxLogic::QfLia);
    for (s, v) in [
        ("(abs 7)", "7"),
        ("(abs (- 7))", "7"),
        ("(abs 0)", "0"),
        ("(abs (- 9223372036854775808))", "9223372036854775808"),
    ] {
        value(&e, s, v);
        retained(&e, s, RealSyntaxOperator::Abs, 1);
    }
}
#[test]
fn integer_exact_divisibility_index() {
    let e = env(RealSyntaxLogic::QfLia);
    for n in ["1", "3", "18446744073709551617"] {
        let g = ok(&e, &format!("((_ divisible {n}) x)"));
        let PreparedRealSyntaxNode::IndexedApplication {
            index,
            sort,
            children,
            ..
        } = &g.nodes[g.root]
        else {
            panic!("indexed")
        };
        assert_eq!(index, &ExactInteger::parse(n).unwrap());
        assert_eq!(*sort, RealSyntaxSort::Boolean);
        assert_eq!(children.len(), 1);
    }
}
#[test]
fn integer_bad_indices_and_arity() {
    let e = env(RealSyntaxLogic::QfLia);
    for n in ["0", "(- 3)", "x", "3 4"] {
        refused(&e, &format!("((_ divisible {n}) x)"), "InvalidIndex");
    }
    refused(&e, "((_ divisible 3))", "Arity");
    refused(&e, "((_ divisible 3) x y)", "Arity");
}
