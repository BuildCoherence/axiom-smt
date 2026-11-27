use super::*;

struct Case {
    name: &'static str,
    expression: String,
    result: String,
    left: String,
    right: String,
}

fn literal(width: u32, set: &[u32]) -> String {
    let bits: String = (0..width)
        .rev()
        .map(|index| if set.contains(&index) { '1' } else { '0' })
        .collect();
    format!("#b{bits}")
}

fn cases(width: u32) -> Vec<Case> {
    let zero = literal(width, &[]);
    let one = literal(width, &[0]);
    let ones = literal(width, &(0..width).collect::<Vec<_>>());
    let inverse_one = literal(width, &(1..width).collect::<Vec<_>>());
    let mut cases = Vec::new();
    let mut add = |name, expression: String, result: String| {
        cases.push(Case {
            name,
            expression,
            result,
            left: zero.clone(),
            right: one.clone(),
        });
    };
    for (name, result) in [
        ("bvnot", ones.clone()),
        ("bvand", zero.clone()),
        ("bvor", one.clone()),
        ("bvxor", one.clone()),
        ("bvnand", ones.clone()),
        ("bvnor", inverse_one.clone()),
        ("bvxnor", inverse_one),
    ] {
        let args = if name == "bvnot" { "x" } else { "x y" };
        add(name, format!("({name} {args})"), result);
    }
    add("concat", "(concat x y)".into(), literal(width * 2, &[0]));
    add(
        "extract",
        format!("((_ extract {} 0) y)", width - 1),
        one.clone(),
    );
    add(
        "repeat",
        "((_ repeat 2) y)".into(),
        literal(width * 2, &[0, width]),
    );
    add(
        "zero_extend",
        "((_ zero_extend 1) y)".into(),
        literal(width + 1, &[0]),
    );
    add(
        "sign_extend",
        "((_ sign_extend 1) y)".into(),
        literal(width + 1, if width == 1 { &[0, 1] } else { &[0] }),
    );
    add(
        "rotate_left",
        "((_ rotate_left 1) y)".into(),
        literal(width, &[if width == 1 { 0 } else { 1 }]),
    );
    add(
        "rotate_right",
        "((_ rotate_right 1) y)".into(),
        literal(width, &[width - 1]),
    );
    add("bvcomp", "(bvcomp x y)".into(), "#b0".into());
    add("bvneg", "(bvneg y)".into(), ones.clone());
    for name in ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"] {
        let result = if matches!(name, "bvudiv" | "bvsdiv") {
            one.clone()
        } else {
            zero.clone()
        };
        add(name, format!("({name} y y)"), result);
    }
    add("bvadd", "(bvadd x y)".into(), one.clone());
    add("bvsub", "(bvsub x y)".into(), ones.clone());
    add("bvmul", "(bvmul y y)".into(), one.clone());
    for (name, expected) in [
        ("bvult", true),
        ("bvule", true),
        ("bvugt", false),
        ("bvuge", false),
        ("bvslt", width > 1),
        ("bvsle", width > 1),
        ("bvsgt", width == 1),
        ("bvsge", width == 1),
    ] {
        add(name, format!("({name} x y)"), expected.to_string());
    }
    for (name, args, expected) in [
        ("bvnego", "y", width == 1),
        ("bvuaddo", "x y", false),
        ("bvsaddo", "y y", width == 1),
        ("bvusubo", "x y", true),
        ("bvssubo", "x y", width == 1),
        ("bvumulo", "y y", false),
        ("bvsmulo", "y y", width == 1),
    ] {
        add(name, format!("({name} {args})"), expected.to_string());
    }
    for (name, args, expected) in [
        ("not", "flag", false),
        ("and", "flag false", false),
        ("or", "flag false", true),
        ("xor", "flag false", true),
        ("=>", "flag false", false),
        ("=", "x y", false),
        ("distinct", "x y", true),
        ("ite", "flag true false", true),
    ] {
        add(name, format!("({name} {args})"), expected.to_string());
    }
    add("ite", "(ite flag y x)".into(), one.clone());
    add(
        "bvshl",
        "(bvshl y y)".into(),
        literal(width, if width == 1 { &[] } else { &[1] }),
    );
    add("bvlshr", "(bvlshr y y)".into(), zero.clone());
    add(
        "bvashr",
        "(bvashr y y)".into(),
        if width == 1 {
            "#b1".into()
        } else {
            zero.clone()
        },
    );
    cases.push(Case {
        name: "bvsdivo",
        expression: "(bvsdivo x y)".into(),
        result: "true".into(),
        left: literal(width, &[width - 1]),
        right: ones,
    });
    assert_eq!(cases.len(), 52);
    cases
}

#[test]
fn every_remaining_signature_has_checked_sat_and_unsat_cases_at_boundary_widths() {
    let mut evidence = String::from(
        "signature\tresult_sort\twidth\tstatus\toperations_above_four\tcompare_accepted\tscript\tmodel\n",
    );
    let budget = AigBudget {
        max_vars: 4_000_000,
        max_clauses: 16_000_000,
        max_work: 100_000_000,
    };
    let mut limits = ComposeLimits::for_budget(&budget);
    limits.compare_work = 100_000_000;
    let mut count = 0;
    for width in [1, 4, 8, 64, 65, 100] {
        for case in cases(width) {
            if width == 100 && case.name != "bvsdivo" {
                continue;
            }
            for satisfiable in [true, false] {
                let relation = if satisfiable { "=" } else { "distinct" };
                let script = format!(
                    "(set-logic QF_BV)(declare-const x (_ BitVec {width}))(declare-const y (_ BitVec {width}))(declare-const flag Bool)(assert (= x {}))(assert (= y {}))(assert flag)(assert ({relation} {} {}))(check-sat)",
                    case.left, case.right, case.expression, case.result,
                );
                let control = CheckControl::new(&CheckLimits::default());
                let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
                assert!(
                    reachable_causes(&input, &control).unwrap().is_empty(),
                    "{} width {width}",
                    case.name
                );
                let (_, _, problem) = source_problem(&input, &control, usize::MAX).unwrap();
                let compiled = compile_bv(&problem, &budget, &control).unwrap();
                let tag = match case.name {
                    "=>" => "implies",
                    "=" => "equal",
                    name => name,
                };
                assert!(
                    compiled
                        .operations
                        .iter()
                        .any(|operation| operation.operator == tag),
                    "{} width {width}",
                    case.name
                );
                let (status, model, metrics) =
                    answer_with_limits(&input, &control, usize::MAX, &budget, &limits)
                        .unwrap_or_else(|error| {
                            panic!(
                                "{} width {width}, satisfiable {satisfiable}: {error:?}",
                                case.name
                            )
                        });
                assert_eq!(
                    status,
                    if satisfiable { "sat" } else { "unsat" },
                    "{} width {width}",
                    case.name
                );
                #[cfg(feature = "certify")]
                {
                    assert_eq!(metrics.operations_above_four, metrics.compare_accepted);
                    if width > 4 {
                        assert!(metrics.compare_accepted > 0);
                    }
                }
                #[cfg(not(feature = "certify"))]
                {
                    assert_eq!(metrics.compare_accepted, 0);
                    assert_eq!(metrics.compare_ns, 0);
                }
                if satisfiable {
                    assert!(
                        model.contains(&format!("(assert (= |x| {}))", case.left)),
                        "{model}"
                    );
                    assert!(
                        model.contains(&format!("(assert (= |y| {}))", case.right)),
                        "{model}"
                    );
                    assert!(metrics.model_ns > 0);
                } else {
                    assert!(model.is_empty());
                }
                evidence.push_str(&format!(
                    "{}\t{}\t{width}\t{status}\t{}\t{}\t{script}\t{model}\n",
                    case.name,
                    if case.result.starts_with("#b") {
                        "word"
                    } else {
                        "Boolean"
                    },
                    metrics.operations_above_four,
                    metrics.compare_accepted
                ));
                count += 1;
            }
        }
    }
    assert_eq!(count, 522);
    if let Ok(path) = std::env::var("BV_SIGNATURE_HAND_OUTPUT") {
        std::fs::write(path, evidence).unwrap();
    }
}
