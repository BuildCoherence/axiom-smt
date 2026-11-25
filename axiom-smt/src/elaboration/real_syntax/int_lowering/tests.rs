use std::rc::Rc;

use super::super::model::RealSyntaxLogic;
use super::*;
use crate::certify::real_eval::{evaluate_originals, RealEvaluation, RealLimits, RealRoots};
use crate::query::{CancellationToken, CheckLimits};

pub(super) fn script(body: &str) -> String {
    format!("(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-const b Bool)(declare-const c Bool)(declare-const d Bool){body}(check-sat)")
}

pub(super) fn prepare(body: &str) -> pipe::Prepared {
    let source = script(body);
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: 20_000_000,
        bits: 1_048_576,
    };
    match pipe::prepare(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfLia,
        &mut meter,
    ) {
        Ok(prepared) => prepared,
        Err((outcome, _, _)) => panic!("{outcome:?}"),
    }
}

pub(super) fn decide(body: &str) -> Outcome {
    let source = script(body);
    run(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfLia,
        Rc::new(CheckControl::new(&CheckLimits::default())),
        Limits::corpus(),
    )
    .outcome
}

#[test]
fn lowering_unary_minus_and_cached_constants_keep_the_source_value() {
    let prepared = prepare("(assert (= (+ (- 1) 2) 1))");
    let lowered = &prepared.lowered;
    let roots = &prepared.originals.roots;
    assert_eq!(roots.len(), 1);
    assert!(lowered
        .input
        .atoms
        .iter()
        .any(|(left, relation, right)| *relation == Relation::Equal
            && left.constant == q(1)
            && right.constant == q(1)));
}

#[test]
fn lowering_subtraction_is_left_associative() {
    let prepared = prepare("(assert (= (- x y z) 0))");
    let atom = prepared.lowered.input.atoms.last().unwrap();
    assert_eq!(
        atom.0
            .terms
            .iter()
            .map(|(_, c)| c.clone())
            .collect::<Vec<_>>(),
        vec![q(1), q(-1), q(-1)]
    );
}

#[test]
fn lowering_constant_scale_and_exact_wide_literal() {
    let prepared = prepare("(assert (= (* 123456789012345678901234567890 x) 0))");
    assert_eq!(
        prepared.lowered.input.atoms[0].0.terms[0].1.to_string(),
        "123456789012345678901234567890"
    );
}

#[test]
fn lowering_comparison_chains_keep_all_pairs() {
    let prepared = prepare("(assert (< x y z))");
    assert_eq!(prepared.lowered.input.atoms.len(), 2);
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .all(|(_, r, _)| *r == Relation::Less));
}

#[test]
fn lowering_distinct_keeps_nonadjacent_pairs() {
    let prepared = prepare("(assert (distinct x y z))");
    assert_eq!(prepared.lowered.input.atoms.len(), 3);
    assert_eq!(prepared.lowered.input.atoms[1].0.terms[0].0, 0);
    assert_eq!(prepared.lowered.input.atoms[1].2.terms[0].0, 2);
}

#[test]
fn lowering_nary_implication_is_right_associative() {
    let prepared = prepare("(assert (=> b c d))");
    let root = prepared.lowered.original_roots[0];
    let Boolean::Implies(a, rest) = prepared.lowered.input.nodes[root] else {
        panic!("root")
    };
    assert!(matches!(
        prepared.lowered.input.nodes[a],
        Boolean::Variable(0)
    ));
    assert!(matches!(
        prepared.lowered.input.nodes[rest],
        Boolean::Implies(_, _)
    ));
}

#[test]
fn lowering_integer_ite_uses_both_guarded_equalities() {
    let prepared = prepare("(assert (= (ite b x y) z))");
    assert_eq!(prepared.lowered.input.assertions.len(), 3);
    assert_eq!(prepared.lowered.input.integer_variables, 4);
    assert_eq!(prepared.lowered.input.boolean_variables, 1);
}

#[test]
fn lowering_abs_has_nonnegative_guard_and_negative_branch() {
    let prepared = prepare("(assert (= (abs x) y))");
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .any(|(_, r, _)| *r == Relation::GreaterEqual));
    assert!(
        prepared
            .lowered
            .input
            .atoms
            .iter()
            .any(|(_, r, right)| *r == Relation::Equal
                && right.terms.iter().any(|(_, c)| *c == q(-1)))
    );
}

#[test]
fn lowering_div_mod_use_integer_quotient_remainder_constraints() {
    let prepared = prepare("(assert (= (div x (- 3)) (mod x (- 3))))");
    assert_eq!(prepared.lowered.input.integer_variables, 5);
    assert_eq!(prepared.lowered.input.assertions.len(), 7);
    assert_eq!(
        prepared
            .lowered
            .input
            .atoms
            .iter()
            .filter(|(_, r, _)| *r == Relation::LessEqual)
            .count(),
        2
    );
    assert!(
        prepared
            .lowered
            .input
            .atoms
            .iter()
            .any(|(_, r, right)| *r == Relation::Equal
                && right.terms.iter().any(|(_, c)| *c == q(-3)))
    );
}

#[test]
fn lowering_nary_division_retains_two_stages() {
    let prepared = prepare("(assert (= (div x 3 (- 2)) y))");
    assert_eq!(prepared.lowered.input.integer_variables, 6);
    assert_eq!(prepared.lowered.input.assertions.len(), 7);
}

#[test]
fn lowering_divisible_is_negatable_exact_mod_equality() {
    let prepared = prepare("(assert (not ((_ divisible 123456789012345678901234567890) x)))");
    assert_eq!(prepared.lowered.input.integer_variables, 3);
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .any(|(_, r, right)| *r == Relation::LessEqual
            && right.constant.to_string() == "123456789012345678901234567889"));
}

#[test]
fn lowering_boolean_backend_proxy_has_both_bounds() {
    let prepared = prepare("(assert (xor b c))");
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let problem = backend::problem(&prepared.lowered, &mut meter).unwrap();
    assert_eq!(problem.variables, 2);
    assert_eq!(problem.assertions.len(), 5);
    assert_eq!(
        problem
            .atoms
            .iter()
            .filter(|a| a.relation == Relation::GreaterEqual)
            .count(),
        2
    );
    assert_eq!(
        problem
            .atoms
            .iter()
            .filter(|a| a.relation == Relation::LessEqual)
            .count(),
        2
    );
}

#[test]
fn lowering_define_fun_specializes_actual_arguments() {
    let prepared =
        prepare("(define-fun f ((p Int) (v Int)) Int (* p v))(assert (= (f 3 x) (f 4 y)))");
    let atom = &prepared.lowered.input.atoms[0];
    assert_eq!(atom.0.terms[0].1, q(3));
    assert_eq!(atom.2.terms[0].1, q(4));
}

#[test]
fn lowering_parallel_let_shadowing_and_names() {
    let prepared = prepare("(assert (let ((x y) (y x)) (= x y)))");
    assert_ne!(
        prepared.lowered.input.atoms[0].0.terms[0].0,
        prepared.lowered.input.atoms[0].2.terms[0].0
    );
}

#[test]
fn lowering_annotation_preserves_duplicate_root_occurrences() {
    let prepared = prepare("(assert (! (= x 1) :named a))(assert a)");
    assert_eq!(prepared.originals.roots.len(), 2);
    assert_eq!(prepared.lowered.original_roots.len(), 2);
}

#[test]
fn lowering_unused_uf_metadata_does_not_refuse_pure_terms() {
    let source =
        "(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun f (U) Int)(assert true)(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(pipe::prepare(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfUflia,
        &mut meter
    )
    .is_ok());
}

#[test]
fn lowering_uf_result_signatures_are_typed_refusals() {
    for (sort, body) in [("Int", "(= (f x) 0)"), ("Bool", "(f x)")] {
        let source=format!("(set-logic QF_UFLIA)(declare-const x Int)(declare-fun f (Int) {sort})(assert {body})(check-sat)");
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        let Err((
            Outcome::Refused(Refusal::UninterpretedFunction {
                name, arguments, ..
            }),
            _,
            _,
        )) = pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfUflia,
            &mut meter,
        )
        else {
            panic!("refusal")
        };
        assert_eq!(name, "f");
        assert_eq!(arguments.len(), 1);
    }
}

#[test]
fn lowering_declared_sort_equality_is_refused() {
    let source="(set-logic QF_UFLIA)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(matches!(
        pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfUflia,
            &mut meter
        ),
        Err((Outcome::Refused(Refusal::DeclaredSort { .. }), _, _))
    ));
}

#[test]
fn lowering_zero_work_budget_is_incomplete() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let source = script("(assert true)");
    let mut limits = Limits::corpus();
    limits.work = 0;
    assert!(matches!(
        run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            control,
            limits
        )
        .outcome,
        Outcome::Incomplete { .. }
    ));
}

#[test]
fn lowering_cancellation_returns_no_partial_decision() {
    let token = CancellationToken::new();
    token.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    }));
    let source = script("(assert (= x 0))");
    assert_eq!(
        run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            control,
            Limits::corpus()
        )
        .outcome,
        Outcome::Stopped(StopReason::Cancelled)
    );
}

#[test]
fn original_model_bridge_uses_source_integer_operations() {
    let prepared = prepare("(assert (= (mod x (- 3)) 1))(assert (= (div x (- 3)) 2))");
    let mut values = vec![q(0); usize::try_from(prepared.lowered.input.integer_variables).unwrap()];
    values[usize::try_from(prepared.lowered.integer_symbols[&0]).unwrap()] = q(-5);
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let model = pipe::candidate(
        &prepared.originals,
        &prepared.lowered,
        &values,
        &[],
        &mut meter,
    )
    .unwrap();
    let roots = RealRoots {
        assertions: prepared.originals.roots.into(),
        assumptions: Box::new([]),
    };
    let RealEvaluation::Decided(verdict) = evaluate_originals(
        &prepared.originals.nodes,
        &roots,
        &model,
        &RealLimits::unbounded(),
        &control,
    ) else {
        panic!("verdict")
    };
    assert!(verdict.assertions.iter().all(|v| *v));
}

#[test]
fn original_model_bridge_rejects_fractional_integer() {
    let prepared = prepare("(assert (= x x))");
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(matches!(
        pipe::candidate(
            &prepared.originals,
            &prepared.lowered,
            &[ExactRational::parse("1/2").unwrap()],
            &[],
            &mut meter
        ),
        Err(Failure::Defect(_))
    ));
}

#[test]
fn checked_integer_gate_original_sat_model() {
    assert_eq!(
        decide("(assert (= x (- 5)))(assert (= (mod x (- 3)) 1))(assert (= (div x (- 3)) 2))"),
        Outcome::CheckedSat
    );
}

#[test]
fn checked_integer_gate_all_signed_division_combinations() {
    for (n, d, qv, rv) in [(5, 3, 1, 2), (-5, 3, -2, 1), (5, -3, -1, 2), (-5, -3, 2, 1)] {
        let form = |v: i64| {
            if v < 0 {
                format!("(- {})", -v)
            } else {
                v.to_string()
            }
        };
        assert_eq!(
            decide(&format!(
                "(assert (= x {}))(assert (= (div x {}) {}))(assert (= (mod x {}) {}))",
                form(n),
                form(d),
                form(qv),
                form(d),
                form(rv)
            )),
            Outcome::CheckedSat
        );
    }
}

#[test]
fn checked_boolean_gate_xor_is_not_disjunction() {
    assert_eq!(
        decide("(assert b)(assert c)(assert (xor b c))"),
        Outcome::Unsat,
    );
}

#[test]
fn checked_boolean_gate_ite_keeps_both_guards() {
    for body in [
        "(assert b)(assert (not c))(assert d)(assert (ite b c d))",
        "(assert (not b))(assert c)(assert (not d))(assert (ite b c d))",
    ] {
        assert_eq!(decide(body), Outcome::Unsat);
    }
}

/// The product files of the arithmetic path, the code that ships once the path
/// leaves the test build: test modules and items gated by a column-zero
/// `#[cfg(test)]` are not part of it.
const PRODUCT_FILES: [&str; 16] = [
    "engine/theory/lra.rs",
    "engine/theory/lra/checked.rs",
    "engine/theory/lra/checked_integer.rs",
    "engine/theory/lra/graph.rs",
    "engine/theory/lra/integer.rs",
    "engine/theory/lra/integer_join.rs",
    "engine/theory/lra/integer_join_default.rs",
    "engine/theory/lra/original.rs",
    "engine/theory/lra/pipeline.rs",
    "engine/theory/lra/pipeline_definitions.rs",
    "engine/theory/lra/problem.rs",
    "engine/theory/lra/runtime.rs",
    "elaboration/real_syntax/int_lowering.rs",
    "elaboration/real_syntax/int_lowering/arithmetic.rs",
    "elaboration/real_syntax/int_lowering/backend.rs",
    "elaboration/real_syntax/int_lowering/pipe.rs",
];

/// The text of a source file without its column-zero `#[cfg(test)]` items: a
/// gated declaration ending in `;` or a gated block up to its column-zero `}`.
fn product_text(text: &str) -> String {
    let mut product = String::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        if line != "#[cfg(test)]" {
            product.push_str(line);
            product.push('\n');
            continue;
        }
        for gated in lines.by_ref() {
            if gated.starts_with("#[") {
                continue;
            }
            let mut end = gated;
            while !end.ends_with('{') && !end.ends_with(';') {
                match lines.next() {
                    Some(next) => end = next,
                    None => break,
                }
            }
            if end.ends_with('{') {
                for inner in lines.by_ref() {
                    if inner == "}" {
                        break;
                    }
                }
            }
            break;
        }
    }
    product
}

/// The arithmetic path's product code names no test module, so it can be
/// compiled outside the test build without importing test fixtures, oracles or
/// test-only plugin identities.
#[test]
fn the_arithmetic_path_names_no_test_module() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    for file in PRODUCT_FILES {
        let text = std::fs::read_to_string(root.join(file))
            .unwrap_or_else(|error| panic!("{file}: {error}"));
        let product = product_text(&text);
        for name in ["tests::", "loop_tests"] {
            assert!(
                !product.contains(name),
                "{file} names a test module through `{name}`"
            );
        }
    }
}

/// The Real lane's product files: the join, the lowering and the driver from
/// script text to a decision.
const REAL_LANE_FILES: [&str; 5] = [
    "engine/theory/lra/join.rs",
    "engine/theory/lra/join_forms.rs",
    "elaboration/real_syntax/lowering.rs",
    "elaboration/real_syntax/lowering/driver.rs",
    "elaboration/real_syntax/lowering/pipe.rs",
];

/// The Real lane's entry ships with the path: the join and the driver are
/// declared outside test items, the join's test-only variants and the
/// lowering's test modules inside them, and no product file names a test
/// module.
#[test]
fn the_real_lane_entry_is_product() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let product = |file: &str| {
        product_text(
            &std::fs::read_to_string(root.join(file))
                .unwrap_or_else(|error| panic!("{file}: {error}")),
        )
    };
    let pipeline = product("engine/theory/lra/pipeline.rs");
    assert!(
        !pipeline.contains("#![cfg(test)]"),
        "pipeline.rs is test-only"
    );
    assert!(
        product("engine/theory/lra.rs").contains("\npub(crate) mod join;\n"),
        "the join is a test item"
    );
    let join = product("engine/theory/lra/join.rs");
    assert!(join.contains("\npub(crate) fn check_lowered(\n"));
    for variant in [
        "check_lowered_all_integer",
        "check_lowered_columns_reversed",
    ] {
        assert!(!join.contains(variant), "{variant} ships");
    }
    let lowering = product("elaboration/real_syntax/lowering.rs");
    assert!(lowering.contains("\nmod driver;\n"));
    assert!(lowering.contains("\npub(crate) use driver::{decide, decide_for_core, NODE_BUDGET};\n"));
    for module in [
        "join_driver",
        "printer",
        "tests",
        "tests_controls",
        "tests_meaning",
    ] {
        assert!(
            !lowering.contains(&format!("\nmod {module};\n")),
            "{module} ships"
        );
    }
    assert!(
        product("elaboration/real_syntax/lowering/driver.rs").contains("\npub(crate) fn decide(\n")
    );
    for file in REAL_LANE_FILES {
        let text = product(file);
        for name in ["tests::", "loop_tests", "join_driver", "join_plants"] {
            assert!(
                !text.contains(name),
                "{file} names a test module through `{name}`"
            );
        }
    }
}

/// A gated item whose signature spans lines is dropped up to its block's end.
#[test]
fn product_text_drops_a_gated_multi_line_signature() {
    let text = "#[cfg(test)]\npub(crate) fn f(\n    a: u8,\n) -> u8 {\n    a\n}\nfn g() {}\n";
    assert_eq!(product_text(text), "fn g() {}\n");
}

/// The cut keeps product lines and drops gated declarations and blocks.
#[test]
fn product_text_drops_only_column_zero_test_items() {
    let text = "use a;\n#[cfg(test)]\nmod tests;\nfn b() {\n    #[cfg(test)]\n    c();\n}\n#[cfg(test)]\n#[path = \"x.rs\"]\nmod x;\n#[cfg(test)]\nmod inline {\n    fn d() {}\n}\nfn e() {}\n";
    assert_eq!(
        product_text(text),
        "use a;\nfn b() {\n    #[cfg(test)]\n    c();\n}\nfn e() {}\n"
    );
}

/// The text of a source file the default build compiles outside its tests:
/// every item, field, arm or statement gated by `#[cfg(test)]` or
/// `#[cfg(feature = "certify")]`, at any indentation, is dropped up to its
/// end: `;` or `,` closing its last line, or the brace at its indentation
/// closing the block its head opens.
fn default_text(text: &str) -> String {
    let mut kept = String::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let gate = line.trim_start();
        if gate != "#[cfg(test)]" && gate != "#[cfg(feature = \"certify\")]" {
            kept.push_str(line);
            kept.push('\n');
            continue;
        }
        let indent = &line[..line.len() - gate.len()];
        let mut end = None;
        // Attributes after the gate, one that spans lines up to its closing `]`.
        let mut attribute = false;
        for gated in lines.by_ref() {
            let trimmed = gated.trim_start();
            if attribute || trimmed.starts_with("#[") {
                attribute = !trimmed.ends_with(']');
                continue;
            }
            end = Some(gated);
            break;
        }
        // Open parentheses and brackets of a head that spans lines.
        let mut depth = 0i32;
        while let Some(last) = end {
            for character in last.chars() {
                match character {
                    '(' | '[' => depth += 1,
                    ')' | ']' => depth -= 1,
                    _ => {}
                }
            }
            if depth == 0 && last.ends_with('{') {
                // A closing line that opens another block (`} else {`)
                // continues the item.
                for inner in lines.by_ref() {
                    if inner.starts_with(indent)
                        && inner[indent.len()..].starts_with('}')
                        && !inner.ends_with('{')
                    {
                        break;
                    }
                }
                break;
            }
            if depth == 0 && (last.ends_with(';') || last.ends_with(',')) {
                break;
            }
            end = lines.next();
        }
    }
    kept
}

#[test]
fn the_ordinary_integer_route_keeps_its_build_policy() {
    let input =
        "(set-logic QF_LIA)(declare-const x Int)(assert (> x 0))(assert (< x 0))(check-sat)";
    let control = std::rc::Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
    let (row, checked, _) = pipe::run_for_core(
        &mut input.as_bytes(),
        "test",
        super::super::RealSyntaxLogic::QfLia,
        control,
        pipe::Limits::corpus(),
        false,
    );
    assert_eq!(row.outcome, pipe::Outcome::Unsat);
    assert_eq!(checked, cfg!(feature = "certify"));
}

/// An attribute spanning lines after the gate belongs to the gated item.
#[test]
fn default_text_skips_a_multi_line_attribute_after_the_gate() {
    let text = "#[cfg(feature = \"certify\")]\n#[allow(\n    unused_imports,\n    reason = \"r\"\n)]\npub(crate) use a::b;\nuse c;\n";
    assert_eq!(default_text(text), "use c;\n");
}

/// The default cut drops gated items, fields, arms and statements at any
/// indentation, with multi-line heads, and keeps the rest.
#[test]
fn default_text_drops_gated_items_at_any_indentation() {
    let text = "use a;\n#[cfg(feature = \"certify\")]\nuse b;\n#[cfg(feature = \"certify\")]\nlet n = if o {\n    p\n} else {\n    q\n};\nstruct S {\n    x: u8,\n    #[cfg(feature = \"certify\")]\n    y: u8,\n}\nfn f() {\n    #[cfg(feature = \"certify\")]\n    if let Some(c) = d.take() {\n        e(c);\n    }\n    #[cfg(test)]\n    let g = h\n        .i();\n    j();\n}\n#[cfg(feature = \"certify\")]\npub(crate) fn k(\n    l: u8,\n) -> u8 {\n    l\n}\nfn m() {}\n";
    assert_eq!(
        default_text(text),
        "use a;\nstruct S {\n    x: u8,\n}\nfn f() {\n    j();\n}\nfn m() {}\n"
    );
}

/// The files the route split adds ship with the path: none names a test
/// module outside its test items.
#[test]
fn the_split_routes_name_no_test_module() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    for file in [
        "engine/theory/lra/integer_join_checked.rs",
        "engine/theory/lra/join_checked.rs",
        "engine/theory/lra/join_default.rs",
    ] {
        let product = product_text(
            &std::fs::read_to_string(root.join(file))
                .unwrap_or_else(|error| panic!("{file}: {error}")),
        );
        for name in ["tests::", "loop_tests", "join_driver", "join_plants"] {
            assert!(
                !product.contains(name),
                "{file} names a test module through `{name}`"
            );
        }
    }
}

/// The arithmetic chain compiles into both product builds: the reader's lanes, their file reader
/// and the script driver are declared outside test items, as the theory hub declares the
/// arithmetic plugin.
#[test]
fn the_arithmetic_chain_is_declared_for_product_builds() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let product = |file: &str| {
        product_text(
            &std::fs::read_to_string(root.join(file))
                .unwrap_or_else(|error| panic!("{file}: {error}")),
        )
    };
    let reader = product("elaboration/real_syntax.rs");
    for declaration in [
        "pub(crate) mod lowering;",
        "pub(crate) mod file_driver;",
        "pub(crate) mod int_lowering;",
        "pub(crate) mod script;",
        "pub(crate) use model::*;",
        "pub(crate) use prepare::*;",
    ] {
        assert!(
            reader.contains(&format!("\n{declaration}\n")),
            "real_syntax.rs: `{declaration}` is a test item"
        );
    }
    assert!(product("engine/theory.rs").contains("\npub(crate) mod lra;\n"));
    assert!(product("engine/theory/lra.rs").contains("\npub(crate) mod join;\n"));
}

#[test]
fn the_corpus_limits_refute_a_script_past_a_thousand_branches() {
    // A tight rhombus without an integer point: branch and bound refutes it after about 1,900
    // branches, so only the check's stop control may end the search.
    assert_eq!(
        decide(
            "(assert (and (<= 0 (- (* 273000 x) (* 245001 y))) (<= (- (* 273000 x) (* 245001 y)) 999) (<= 1 (- (* 273001 x) (* 245000 y))) (<= (- (* 273001 x) (* 245000 y)) 1000)))"
        ),
        Outcome::Unsat
    );
}

#[test]
fn a_point_next_to_the_relaxation_is_the_published_model() {
    // 3x + 2y >= 1 has no integral vertex; the integer lane's point is the model the originals
    // are evaluated on.
    assert_eq!(
        decide("(assert (>= (+ (* 3 x) (* 2 y)) 1))"),
        Outcome::CheckedSat
    );
}

#[test]
fn a_script_without_variables_is_decided_by_evaluation() {
    for (body, expected) in [
        ("", Outcome::CheckedSat),
        ("(assert true)", Outcome::CheckedSat),
        ("(assert (<= 1 2))", Outcome::CheckedSat),
        ("(assert false)", Outcome::Unsat),
        ("(assert (not (= true true)))", Outcome::Unsat),
        ("(assert (and (< 3 2) true))", Outcome::Unsat),
    ] {
        let source = format!("(set-logic QF_LIA){body}(check-sat)");
        let row = run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
        );
        assert_eq!(row.outcome, expected, "{body}");
    }
}

#[test]
fn an_equality_whose_sides_the_arena_reorders_is_decided() {
    for (body, expected) in [
        ("(assert (= 1 0))(assert (not false))", Outcome::Unsat),
        ("(assert (< 1 2))(assert (= 2 1))", Outcome::Unsat),
        (
            "(assert (< 1 2))(assert (not (= 2 1)))",
            Outcome::CheckedSat,
        ),
        ("(assert (= 0 1))(assert (= 1 0))", Outcome::Unsat),
    ] {
        let source = format!("(set-logic QF_LIA){body}(check-sat)");
        let row = run(
            &mut source.as_bytes(),
            "input.smt2",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
        );
        assert_eq!(row.outcome, expected, "{body}");
    }
}
