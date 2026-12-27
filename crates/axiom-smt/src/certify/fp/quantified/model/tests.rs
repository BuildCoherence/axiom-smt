use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::query::{CancellationToken, CheckLimits};
use crate::term::floating_point::Format;

fn accepts(source: &str, printed: &str) -> bool {
    let commands = parse(source).unwrap();
    judge(
        &commands.iter().collect::<Vec<_>>(),
        printed,
        &CheckControl::new(&CheckLimits {
            timeout: Some(std::time::Duration::from_secs(10)),
            cancellation: None,
        }),
    )
    .is_ok()
}

#[test]
fn strict_float_bounds_and_universal_rounding_require_the_same_model() {
    for (bound, threshold, y) in [
        ("fp.gt", "((_ to_fp 8 24) m 4)", "y"),
        ("fp.lt", "(fp.neg ((_ to_fp 8 24) m 4))", "(fp.neg y)"),
    ] {
        let source = format!(
            "(declare-const m RoundingMode)
            (declare-const y Float32)
            (assert ({bound} y {threshold}))
            (assert (forall ((a Float32))
                (let ((unit ((_ to_fp 8 24) m 1)))
                    (or (not (fp.leq a unit)) (not (fp.geq a (fp.neg unit)))
                        (fp.lt (fp.add m {y} a) ((_ to_fp 8 24) m 6))))))"
        );
        let query = parse(&source).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let (printed, _) = check_model(&query.iter().collect::<Vec<_>>(), &control)
            .unwrap()
            .unwrap();
        assert!(accepts(&source, &printed));
        assert!(!accepts(&source.replace("m 6", "m 5"), &printed));
    }
}

#[test]
fn quantified_quotients_keep_the_word_guard_and_the_operand_constraints() {
    let source = "(declare-const a Float32)
        (declare-const b Float32)
        (declare-const q Float32)
        (declare-const m RoundingMode)
        (assert (= q (fp.div m a (fp.add m a b))))
        (assert (exists ((word (_ BitVec 32)))
          (and (= q ((_ to_fp 8 24) word))
               (bvult #x3e800000 word)
               (bvult word #x3ee00000))))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let (model, _) = check_model(&refs, &control).unwrap().unwrap();
    assert!(accepts(source, &model));
    assert!(!accepts(&format!("{source}(assert (= a b))"), &model));
    assert!(!accepts(
        &source.replace("#x3ee00000", "#x3e800000"),
        &model
    ));
}

#[test]
fn a_projected_rounding_mode_must_also_satisfy_universal_comparisons() {
    let source = "(declare-const m RoundingMode)
        (assert (forall ((x Float32) (y Float32))
          (or (not (fp.eq (fp.add m x y) ((_ to_fp 8 24) #x3f800001)))
              (fp.eq (fp.add RNE y x) ((_ to_fp 8 24) #x3f800001)))))";
    let toward_zero = "((define-fun m () RoundingMode RTZ))";
    let control = CheckControl::new(&CheckLimits::default());
    let trial = |script: &str| {
        let query = parse(script).unwrap();
        let originals = query.iter().collect::<Vec<_>>();
        let projection = prepare(&originals, &control).unwrap();
        let ground = projection.iter().collect::<Vec<_>>();
        judge_candidate(&originals, &ground, toward_zero, &control).unwrap()
    };
    let (model, _) = trial(source).unwrap();
    assert!(accepts(source, &model));
    assert!(!accepts(&format!("{source}(assert (= m RTZ))"), &model));
    assert!(trial(&format!("{source}(assert (= m RTZ))")).is_none());
}

#[test]
fn mixed_word_and_float_models_vary_the_leading_witness() {
    let source = "(declare-const flag (_ BitVec 8))
        (declare-const y Float32)
        (declare-const z Float32)
        (declare-const lo Float32)
        (declare-const hi Float32)
        (assert (= flag #x01))
        (assert (= y ((_ to_fp 8 24) RNE 1)))
        (assert (= z (_ +zero 8 24)))
        (assert (exists ((a Float32) (b Float32) (c Float32))
          (and (= a y) (= b z) (= c y) (= (fp.add RNE a b) c))))
        (assert (forall ((a Float32)) (or (not (fp.leq a z)) (fp.lt a y))))";
    let query = parse(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let (printed, _) = check_model(&query.iter().collect::<Vec<_>>(), &control)
        .unwrap()
        .unwrap();
    assert!(accepts(source, &printed));
    assert!(!accepts(&source.replace("#x01", "#x02"), &printed));
    assert!(!accepts(&source.replace("(= c y)", "(= c z)"), &printed));
    assert!(!accepts(
        &source.replace("(fp.lt a y)", "(fp.lt a z)"),
        &printed
    ));
}

#[test]
fn free_float_search_checks_unsampled_inputs_and_ground_constraints() {
    let source = "(declare-const mode RoundingMode)
        (declare-const y Float32)
        (assert (fp.gt y (_ +zero 8 24)))
        (assert (not (forall ((x Float32)) (fp.leq (fp.add mode y y) x))))
        (assert (forall ((x Float32))
            (or (not (fp.leq x y)) (fp.leq x ((_ to_fp 8 24) mode 1)))))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let (printed, _) = check_model(&refs, &control).unwrap().unwrap();
    assert!(accepts(source, &printed));
    for conflict in [
        "(assert (fp.isZero y))",
        "(assert (forall ((x Float32)) (not (= x ((_ to_fp 8 24) #x3f123456)))))",
    ] {
        let query = format!("{source}{conflict}");
        assert!(!accepts(&query, &printed));
        let commands = parse(&query).unwrap();
        assert!(check_model(&commands.iter().collect::<Vec<_>>(), &control)
            .unwrap()
            .is_none());
    }
}

#[test]
fn rounded_doubling_skips_odd_subnormals_but_preserves_adjacent_outputs() {
    for (sort, e, p, width) in [("Float32", 8, 24, 8), ("Float64", 11, 53, 16)] {
        let formula = format!(
            "(declare-const y {sort})
             (assert (not (exists ((x {sort}))
               (and (fp.leq (fp.neg ((_ to_fp {e} {p}) RNE 1)) x)
                    (fp.leq x ((_ to_fp {e} {p}) RNE 1))
                    (= y (fp.add RNE x x))))))"
        );
        for sign in [0, 1u64 << (width * 4 - 1)] {
            for bits in 0..=3 {
                let word = sign | bits;
                let model =
                    format!("((define-fun y () {sort} ((_ to_fp {e} {p}) #x{word:0width$x})))");
                assert_eq!(accepts(&formula, &model), bits % 2 == 1, "{model}");
            }
        }
    }
}

#[test]
fn quantified_row_models_satisfy_the_original_scalar_assertions() {
    let source = "(declare-const m (Array (_ BitVec 32) (Array (_ BitVec 4) (_ BitVec 32))))
        (declare-const x Float32)
        (assert (fp.isZero x))
        (assert (not (exists ((i (_ BitVec 32)) (j (_ BitVec 4)))
          (let ((row (select m i)))
            (and (= ((_ to_fp 8 24) (select row #x2)) x) (= j #x2))))))";
    let control = CheckControl::new(&CheckLimits::default());
    let query = parse(source).unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    let (text, _) = check_model(&refs, &control).unwrap().unwrap();
    assert!(accepts(source, &text));
    assert!(!accepts(&format!("{source}(assert (fp.isNaN x))"), &text));
}

#[test]
fn constant_array_guards_cover_wide_indices_but_refuse_exceptions() {
    let sort = "(Array (_ BitVec 32) Bool)";
    let uniform = format!("((as const {sort}) true)");
    let exception = format!("(store {uniform} #x12003456 false)");
    for claim in [
        "(forall ((i (_ BitVec 32))) (or (select a i) (= i #x00000000)))",
        "(not (exists ((i (_ BitVec 32))) (let ((p (select a i))) (and (not p) (distinct i #x00000000)))))",
    ] {
        let source = format!("(declare-const a {sort})(assert {claim})");
        let model = |value: &str| format!("((define-fun a () {sort} {value}))");
        assert!(accepts(&source, &model(&uniform)));
        assert!(!accepts(&source, &model(&exception)));
    }
    // A read alone is invariant. A comparison that also uses the index is not.
    let dependent = format!("(declare-const a {sort})(assert (forall ((i (_ BitVec 32))) (or (= (select a i) (distinct i #x12003456)) false)))");
    assert!(!accepts(
        &dependent,
        &format!("((define-fun a () {sort} {uniform}))")
    ));
}

#[test]
fn sparse_indices_only_force_reads_when_all_other_rows_are_excluded() {
    let row = "(Array (_ BitVec 8) (_ BitVec 8))";
    let sort = format!("(Array (_ BitVec 8) {row})");
    let flag = "(Array (_ BitVec 8) Bool)";
    let zero = format!("((as const {row}) #x00)");
    let one = format!("((as const {row}) #x01)");
    let grid = format!("(store ((as const {sort}) {one}) #x20 {zero})");
    let flags = format!("(store ((as const {flag}) true) #x20 false)");
    let model =
        |a: &str, f: &str| format!("((define-fun a () {sort} {a}) (define-fun f () {flag} {f}))");
    let query = |condition: &str| {
        format!(
            "(declare-const a {sort})(declare-const f {flag})
         (assert (not (exists ((i (_ BitVec 8))(x (_ BitVec 8))(y (_ BitVec 8)))
         (and {condition}))))"
        )
    };
    let guard = query("(= (select (select a i) #x00) #x00) (distinct i #x20)");
    assert!(accepts(&guard, &model(&grid, &flags)));
    assert!(!accepts(
        &guard,
        &model(&format!("(store {grid} #x30 {zero})"), &flags)
    ));
    let read = query(
        "(not (select f i))
         (= x (select (select (store a i (store (select a i) #x00 y)) #x30) #x00))
         (= x #x00)",
    );
    assert!(accepts(&read, &model(&grid, &flags)));
    assert!(!accepts(
        &read,
        &model(&grid, &format!("(store {flags} #x30 false)"))
    ));
    assert!(!accepts(
        &read,
        &model(
            &grid,
            &format!("(store ((as const {flag}) true) #x30 false)")
        )
    ));
}

#[test]
fn nested_word_witness_requires_uniform_inner_guard() {
    let row = "(Array (_ BitVec 32) (_ BitVec 32))";
    let grid = format!("(Array (_ BitVec 32) {row})");
    let flags = "(Array (_ BitVec 32) Bool)";
    let source = format!(
        "(declare-const m {grid})(declare-const a {flags})
        (assert (not (forall ((i (_ BitVec 32)))
          (let ((r (select m i)))
            (or (distinct i #x00000001) (distinct (select r i) #x00000000)
              (exists ((j (_ BitVec 32)))
                (and (distinct i j) (not (select a j)))))))))"
    );
    let model = |values: &str| {
        format!(
            "((define-fun m () {grid} ((as const {grid}) ((as const {row}) #x00000000)))
          (define-fun a () {flags} {values}))"
        )
    };
    let uniform = format!("((as const {flags}) true)");
    assert!(accepts(&source, &model(&uniform)));
    let with_word = format!("(declare-const w (_ BitVec 32)) {source} (assert (= w #x00000001))");
    for formula in [
        with_word.clone(),
        with_word.replace("(not (select a j))", "(select a j)"),
    ] {
        let query = parse(&formula).unwrap();
        let refs = query.iter().collect::<Vec<_>>();
        let (printed, _) = check_model(&refs, &CheckControl::new(&CheckLimits::default()))
            .unwrap()
            .unwrap();
        assert!(accepts(&formula, &printed));
    }
    assert!(!accepts(
        &source,
        &model(&format!("(store {uniform} #x12003456 false)"))
    ));
    assert!(!accepts(
        &source
            .replace("(distinct i j)", "(= i j)")
            .replace("(not (select a j))", "(select a j)"),
        &model(&uniform)
    ));
}

#[test]
fn scalar_sign_checks_keep_ground_array_reads_in_the_final_judgment() {
    let source = "(declare-const a (Array (_ BitVec 8) (Array (_ BitVec 4) (_ BitVec 32))))
        (declare-const x Float32)
        (declare-const y Float32)
        (assert (= x ((_ to_fp 8 24) (select (select a #x80) #x3))))
        (assert (not (exists ((i (_ BitVec 32)))
            (= y ((_ to_fp 8 24) (bvand i #x80000000))))))";
    let query = parse(source).unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    let (model, _) = check_model(&refs, &CheckControl::new(&CheckLimits::default()))
        .unwrap()
        .unwrap();
    assert!(accepts(source, &model));
    assert!(!accepts(&format!("{source}(assert (fp.isZero y))"), &model));
    assert!(!accepts(
        &format!(
            "{source}(assert (forall ((k (_ BitVec 8)))
        (distinct x ((_ to_fp 8 24) (select (select a k) #x3)))))"
        ),
        &model
    ));
}

#[test]
fn word_under_quantifier_can_share_a_boundary_with_a_free_input() {
    let source = "(declare-const a (Array (_ BitVec 16) (_ BitVec 32)))
        (declare-const x (_ BitVec 32))
        (assert (exists ((i (_ BitVec 16)))
            (and (= x (_ bv37 32)) (fp.isZero ((_ to_fp 8 24) (select a i))))))
        (assert (not (exists ((j (_ BitVec 32)))
            (and (= x j) (bvult j (_ bv37 32))))))";
    let query = parse(source).unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    let (model, _) = check_model(&refs, &CheckControl::new(&CheckLimits::default()))
        .unwrap()
        .unwrap();
    assert!(accepts(source, &model));
    assert!(!accepts(
        &format!("{source}(assert (distinct x (_ bv37 32)))"),
        &model
    ));
}

#[test]
fn one_store_needs_an_untouched_index_to_separate_array_defaults() {
    let sort = "(Array (_ BitVec 1) Bool)";
    let ones = format!("((as const {sort}) true)");
    let zeros = format!("((as const {sort}) false)");
    let model = |b: &str| format!("((define-fun a () {sort} {ones})(define-fun b () {sort} {b}))");
    for equality in ["(= (store a i false) b)", "(= b (store a i false))"] {
        let source = format!(
            "(declare-const a {sort})(declare-const b {sort})
            (assert (not (exists ((i (_ BitVec 1)) (x (_ BitVec 32)))
                (and {equality} (= x #x12003456)))))"
        );
        assert!(accepts(&source, &model(&zeros)));
        assert!(!accepts(
            &source,
            &model(&format!("(store {zeros} #b0 true)"))
        ));
    }
}

#[test]
fn ground_array_projection_replays_existential_rows_in_the_nested_model() {
    let row = "(Array (_ BitVec 4) (_ BitVec 8))";
    let grid = format!("(Array (_ BitVec 4) {row})");
    let source = format!(
        "(declare-const a {grid})(declare-const b {grid})
         (declare-const i (_ BitVec 4))(declare-const x (_ BitVec 8))
         (assert (= i #x2))
         (assert (= (select (select b i) #x3) #x00))
         (assert (not (exists ((r {row})) (and (= (store a i r) b) (= (select r #x3) x)))))"
    );
    let query = parse(&source).unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    let (printed, _) = check_model(&refs, &CheckControl::new(&CheckLimits::default()))
        .unwrap()
        .unwrap();
    assert!(accepts(&source, &printed));
    assert!(!accepts(
        &format!("{source}(assert (distinct i #x2))"),
        &printed
    ));
}

#[test]
fn quantified_row_updates_check_the_last_write_at_each_index() {
    let row = "(Array (_ BitVec 1) Bool)";
    let grid = format!("(Array (_ BitVec 1) {row})");
    let source = format!(
        "(declare-const a {grid})(declare-const b {grid})
         (declare-const i (_ BitVec 1))(declare-const j (_ BitVec 1))"
    );
    let blank = format!("((as const {grid}) ((as const {row}) false))");
    let model = |j: u8| {
        format!(
            "((define-fun a () {grid} {blank})
          (define-fun b () {grid} (store {blank} #b1 ((as const {row}) true)))
          (define-fun i () (_ BitVec 1) #b0)
          (define-fun j () (_ BitVec 1) #b{j}))"
        )
    };
    let writes = format!("(exists ((u {row})(v {row})) (= (store (store a i u) j v) b))");
    for j in [0, 1] {
        assert_eq!(
            accepts(&format!("{source}(assert {writes})"), &model(j)),
            j == 1
        );
        assert_eq!(
            accepts(&format!("{source}(assert (not {writes}))"), &model(j)),
            j == 0
        );
    }
    let guarded = format!("(exists ((u {row})) (and (= b (store a j u)) (select u #b1)))");
    assert!(accepts(&format!("{source}(assert {guarded})"), &model(1)));
    assert!(!accepts(
        &format!("{source}(assert (not {guarded}))"),
        &model(1)
    ));
    // The overwritten row is free to satisfy a separate constraint.
    let hidden = format!(
        "(exists ((u {row})(v {row})) (and (= a (store (store a i u) i v)) (select u #b1)))"
    );
    assert!(!accepts(
        &format!("{source}(assert (not {hidden}))"),
        &model(0)
    ));
}

#[test]
fn nested_store_guard_compares_whole_rows_and_rechecks_ground_assertions() {
    let row = "(Array (_ BitVec 1) Bool)";
    let sort = format!("(Array (_ BitVec 32) {row})");
    let source = format!(
        "(declare-const a {sort})(declare-const b {sort})
        (assert (not (exists ((i (_ BitVec 32)))
            (and (= b (store a i (select b i))) (= i #x12003456)))))"
    );
    let query = parse(&source).unwrap();
    let refs = query.iter().collect::<Vec<_>>();
    let (printed, _) = check_model(&refs, &CheckControl::new(&CheckLimits::default()))
        .unwrap()
        .unwrap();
    assert!(accepts(&source, &printed));
    assert!(!accepts(&format!("{source}(assert (= a b))"), &printed));
    let same = format!(
        "((define-fun a () {sort} ((as const {sort}) ((as const {row}) true)))
        (define-fun b () {sort} ((as const {sort})
            (store (store ((as const {row}) false) #b0 true) #b1 true))))"
    );
    assert!(!accepts(&source, &same));
}

#[test]
fn small_refutations_cover_all_encodings_and_fail_closed() {
    let control = CheckControl::new(&CheckLimits::default());
    for (claim, expected) in [
        ("(exists ((y F)) (fp.isInfinite (fp.rem x y)))", true),
        ("(forall ((y F)) (not (fp.isNaN (fp.rem x y))))", true),
        (
            "(exists ((y F)) (and (fp.isNaN x) (fp.isNaN (fp.rem x y))))",
            false,
        ),
        (
            "(exists ((y F)) (and (= x (_ -zero 2 3)) (= (fp.rem x y) x)))",
            false,
        ),
        (
            "(exists ((y F)) (not (= (fp.min (_ +zero 2 3) (_ -zero 2 3)) x)))",
            false,
        ),
    ] {
        let source =
            format!("(define-sort F () (_ FloatingPoint 2 3))(declare-const x F)(assert {claim})");
        let forms = parse(&source).unwrap();
        let commands = forms.iter().collect::<Vec<_>>();
        assert_eq!(
            refute_small(&commands, &control).unwrap_or(false),
            expected,
            "{claim}"
        );
        assert!(!refute_small(&commands, &control.within_work(1)).unwrap_or(false));
    }
}

#[test]
fn nested_quantified_model_truth_matches_every_boolean_assignment() {
    let control = CheckControl::new(&CheckLimits::default());
    for outer_exists in [false, true] {
        for inner_exists in [false, true] {
            for body in [
                "(= x y)",
                "(= x b)",
                "(xor x y b)",
                "(= x (= y b))",
                "(let ((x y) (y x)) (xor x y b))",
            ] {
                let expression = parse(body).unwrap().remove(0);
                for b in [false, true] {
                    let mut env = Environment::default();
                    env.values.insert("b".into(), Value::Boolean(b));
                    let mut outer_values = Vec::new();
                    for x in [false, true] {
                        let mut inner_values = Vec::new();
                        for y in [false, true] {
                            let Value::Boolean(value) = env
                                .eval(
                                    &expression,
                                    &HashMap::from([
                                        ("x".into(), Value::Boolean(x)),
                                        ("y".into(), Value::Boolean(y)),
                                    ]),
                                    &control,
                                )
                                .unwrap()
                            else {
                                panic!("Boolean quantified body");
                            };
                            inner_values.push(value);
                        }
                        outer_values.push(if inner_exists {
                            inner_values.iter().any(|v| *v)
                        } else {
                            inner_values.iter().all(|v| *v)
                        });
                    }
                    let truth = if outer_exists {
                        outer_values.iter().any(|v| *v)
                    } else {
                        outer_values.iter().all(|v| *v)
                    };
                    let outer = if outer_exists { "exists" } else { "forall" };
                    let inner = if inner_exists { "exists" } else { "forall" };
                    let quantified = format!("({outer} ((x Bool)) ({inner} ((y Bool)) {body}))");
                    for claim in [false, true] {
                        let assertion = if claim {
                            quantified.clone()
                        } else {
                            format!("(not {quantified})")
                        };
                        let source = format!("(declare-const b Bool)(assert {assertion})");
                        let model = format!("((define-fun b () Bool {b}))");
                        assert_eq!(accepts(&source, &model), truth == claim, "{source}, b={b}");
                    }
                }
            }
        }
    }
}

#[test]
fn nested_quantified_model_truth_requires_checked_evidence_and_live_control() {
    for (source, model) in [
        (
            "(assert (forall ((x Bool)) (exists ((y Bool)) (= x y))))",
            "()",
        ),
        (
            "(declare-const b Bool)(assert (forall ((x Bool)) (exists ((x Bool)) (= x b))))",
            "((define-fun b () Bool true))",
        ),
    ] {
        assert!(accepts(source, model));
        finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
        assert!(!accepts(source, model));
        let commands = parse(source).unwrap();
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let control = CheckControl::new(&CheckLimits {
            timeout: None,
            cancellation: Some(cancellation),
        });
        assert!(judge(&commands.iter().collect::<Vec<_>>(), model, &control).is_err());
    }
}

#[test]
fn nested_float_blocks_share_instances_in_either_order() {
    let universal = "(forall ((y Float32)) (or (not (= y z)) (fp.isZero y)))";
    let existential = "(exists ((x Float32)) (and (= x z) (not (fp.isZero x))))";
    for (left, right) in [(universal, existential), (existential, universal)] {
        let source = format!("(assert (forall ((z Float32)) (or {left} {right})))");
        assert!(accepts(&source, "()"));
        finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
        assert!(!accepts(&source, "()"));
        let false_claim = source.replace("(not (fp.isZero x))", "(fp.isZero x)");
        assert!(!accepts(&false_claim, "()"));
    }
}

#[test]
fn nested_quantified_models_distinguish_ieee_equality_and_nan() {
    for sort in ["Float32", "(_ FloatingPoint 3 3)"] {
        for (outer, inner, body, truth) in [
            ("exists", "exists", "(fp.eq x y)", true),
            ("forall", "forall", "(fp.eq x y)", false),
            ("forall", "exists", "(fp.eq x y)", false),
            ("forall", "forall", "(= (fp.abs y) (fp.abs y))", true),
        ] {
            let quantified = format!("({outer} ((x {sort})) ({inner} ((y {sort})) {body}))");
            for claim in [false, true] {
                let assertion = if claim {
                    quantified.clone()
                } else {
                    format!("(not {quantified})")
                };
                let source = format!("(assert {assertion})");
                assert_eq!(accepts(&source, "()"), truth == claim, "{source}");
            }
        }
    }
}

#[test]
fn quantified_model_repairs_exceptional_values_and_rechecks_original_constraints() {
    for (exponent, precision) in [(8, 24), (11, 53)] {
        let f = Format::new(exponent, precision).unwrap();
        let source = format!("(declare-const x {sort})(declare-const y {sort})(declare-const z {sort})(assert (= z x))(assert (fp.isZero y))(assert (not (exists ((q {sort})) (= (fp.add RNE q x) y))))", sort=f.text());
        for case in 0..3 {
            let source = if case != 0 {
                format!("{source}(assert (not (fp.isNaN x)))")
            } else {
                source.clone()
            };
            let source = if case == 2 {
                format!("{source}(assert (not (fp.isInfinite x)))(assert (= y (_ +zero {exponent} {precision})))")
            } else {
                source
            };
            let commands = parse(&source).unwrap();
            let refs = commands.iter().collect::<Vec<_>>();
            let control = CheckControl::new(&CheckLimits {
                timeout: Some(std::time::Duration::from_secs(10)),
                cancellation: None,
            });
            let proposed = printed_model(HashMap::from([
                ("x".into(), Value::Float(f, 0)),
                ("y".into(), Value::Float(f, 0)),
                ("z".into(), Value::Float(f, 0)),
            ]));
            let prepared = prepare(&refs, &control).unwrap();
            let ground = prepared.iter().collect::<Vec<_>>();
            let result = judge_candidate(&refs, &ground, &proposed, &control).unwrap();
            if case == 2 {
                assert!(result.is_none());
            } else {
                let (printed, env) = result.expect("checked exceptional-value repair");
                assert!(accepts(&source, &printed));
                assert_eq!(env.values["y"], Value::Float(f, 0));
                assert_eq!(env.values["x"], env.values["z"]);
                if case == 1 {
                    let expression = parse("(fp.isInfinite x)").unwrap().remove(0);
                    assert_eq!(
                        env.eval(&expression, &HashMap::new(), &control).unwrap(),
                        Value::Boolean(true)
                    );
                }
            }
        }
    }
}

#[test]
fn quantified_infinity_repair_checks_original_models() {
    for (exponent, precision) in [(8, 24), (11, 53)] {
        let f = Format::new(exponent, precision).unwrap();
        let width = f.width();
        for negative in [false, true] {
            let sign = if negative {
                "fp.isNegative"
            } else {
                "fp.isPositive"
            };
            let source = format!("(declare-const f {sort})(declare-const z {sort})(assert (= z (_ +zero {exponent} {precision})))(assert (fp.isInfinite f))(assert ({sign} f))(assert (forall ((b (_ BitVec {width}))) (=> (= f ((_ to_fp {exponent} {precision}) b)) (fp.isInfinite f))))", sort=f.text());
            for contradiction in [
                "".to_owned(),
                "(assert (not (fp.isInfinite f)))".to_owned(),
                format!("(assert (= f (_ +zero {exponent} {precision})))"),
            ] {
                let source = format!("{source}{contradiction}");
                let commands = parse(&source).unwrap();
                let refs = commands.iter().collect::<Vec<_>>();
                let control = CheckControl::new(&CheckLimits {
                    timeout: Some(std::time::Duration::from_secs(10)),
                    cancellation: None,
                });
                let proposed = printed_model(HashMap::from([
                    ("f".into(), Value::Float(f, 0)),
                    ("z".into(), Value::Float(f, 0)),
                ]));
                let prepared = prepare(&refs, &control).unwrap();
                let ground = prepared.iter().collect::<Vec<_>>();
                let result = judge_candidate(&refs, &ground, &proposed, &control).unwrap();
                if contradiction.is_empty() {
                    let (printed, env) = result.expect("checked infinity repair");
                    assert!(accepts(&source, &printed));
                    assert_eq!(env.values["z"], Value::Float(f, 0));
                    let infinity = ((1u128 << exponent) - 1) << (precision - 1);
                    let sign = if negative { 1u128 << (width - 1) } else { 0 };
                    assert_eq!(env.values["f"], Value::Float(f, infinity | sign));
                } else {
                    assert!(result.is_none(), "{source}");
                }
            }
        }
    }
}

#[test]
fn quantified_model_repairs_infinity_signs_and_rechecks_original_bit_constraints() {
    for (exponent, precision) in [(8, 24), (11, 53)] {
        let f = Format::new(exponent, precision).unwrap();
        let width = f.width();
        let high = width / 2;
        let mask = (1u128 << (high - 1)) - 1;
        let infinity = ((1u128 << exponent) - 1) << (precision - 1);
        let prefix = infinity >> high;
        let source = format!("(declare-const f {sort})(declare-const g {sort})(declare-const high (_ BitVec {high}))(assert (= g f))(assert (exists ((b (_ BitVec {width}))) (and (= f ((_ to_fp {exponent} {precision}) b)) (= high (bvand ((_ extract {top} {high}) b) (_ bv{mask} {high}))))))(assert (exists ((b (_ BitVec {width}))) (and (= f ((_ to_fp {exponent} {precision}) b)) (bvsge (bvand ((_ extract {top} {high}) b) (_ bv{mask} {high})) (_ bv{prefix} {high})))))(assert (not (exists ((b (_ BitVec {width}))) (and (= f ((_ to_fp {exponent} {precision}) b)) (= high ((_ extract {top} {high}) b))))))", sort=f.text(),top=width-1);
        for positive in [false, true] {
            let source = if positive {
                format!("{source}(assert (fp.isPositive f))")
            } else {
                source.clone()
            };
            let commands = parse(&source).unwrap();
            let refs = commands.iter().collect::<Vec<_>>();
            let control = CheckControl::new(&CheckLimits {
                timeout: Some(std::time::Duration::from_secs(10)),
                cancellation: None,
            });
            let proposed = printed_model(HashMap::from([
                ("f".into(), Value::Float(f, infinity)),
                ("g".into(), Value::Float(f, infinity)),
                ("high".into(), Value::Bits(high, prefix.into())),
            ]));
            let prepared = prepare(&refs, &control).unwrap();
            let ground = prepared.iter().collect::<Vec<_>>();
            let result = judge_candidate(&refs, &ground, &proposed, &control).unwrap();
            if positive {
                assert!(result.is_none());
            } else {
                let (printed, _) = result.expect("checked sign repair");
                assert!(accepts(&source, &printed));
                let env = judge(&refs, &printed, &control).unwrap();
                assert_eq!(env.values["high"], Value::Bits(high, prefix.into()));
                assert_eq!(
                    env.values["f"],
                    Value::Float(f, infinity | (1u128 << (width - 1)))
                );
                assert_eq!(env.values["f"], env.values["g"]);
            }
        }
    }
}

#[test]
fn quantified_model_search_instances_track_original_ieee_carriers() {
    let source = "(declare-const f Float32)(declare-const high (_ BitVec 8))(assert (fp.isInfinite f))(assert (exists ((b (_ BitVec 32))) (and (= f ((_ to_fp 8 24) b)) (= high (bvand ((_ extract 31 24) b) #x7f)))))(assert (not (exists ((b (_ BitVec 32))) (and (= f ((_ to_fp 8 24) b)) (= high ((_ extract 31 24) b))))))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let (printed, _) = check_model(&refs, &control)
        .unwrap()
        .expect("checked carrier model");
    assert!(accepts(source, &printed));
    let expression = parse("(fp.isNegative f)").unwrap().remove(0);
    let env = judge(&refs, &printed, &control).unwrap();
    assert_eq!(
        env.eval(&expression, &HashMap::new(), &control).unwrap(),
        Value::Boolean(true)
    );
}

#[test]
fn quantified_model_truth_matches_all_tiny_original_models() {
    let f = Format::new(3, 3).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for body in [
        "(fp.lt (fp.abs x) y)",
        "(= (fp.add RNE x y) (_ +zero 3 3))",
        "(fp.isNaN (fp.div RNA x y))",
        "(let ((y x) (x y)) (fp.eq x y))",
    ] {
        let expression = parse(body).unwrap().remove(0);
        for bits in 0..64 {
            let mut env = Environment::default();
            env.values.insert("y".into(), Value::Float(f, bits));
            let expected = (0..64)
                .map(|x| {
                    let Value::Boolean(value) = env
                        .eval(
                            &expression,
                            &HashMap::from([("x".into(), Value::Float(f, x))]),
                            &control,
                        )
                        .unwrap()
                    else {
                        panic!("Boolean quantified body");
                    };
                    value
                })
                .collect::<Vec<_>>();
            for (quantifier, truth) in [
                ("exists", expected.iter().any(|x| *x)),
                ("forall", expected.iter().all(|x| *x)),
            ] {
                let quantified = format!("({quantifier} ((x (_ FloatingPoint 3 3))) {body})");
                let model = format!(
                    "((define-fun y () (_ FloatingPoint 3 3) {}))",
                    Value::Float(f, bits).text()
                );
                for correct in [true, false] {
                    let claim = if truth == correct {
                        quantified.clone()
                    } else {
                        format!("(not {quantified})")
                    };
                    let source = format!("(declare-const y (_ FloatingPoint 3 3))(assert {claim})");
                    assert_eq!(accepts(&source, &model), correct, "{source}, y={bits}");
                }
            }
        }
    }
}

#[test]
fn quantified_model_enumerates_complete_bool_bv_and_rounding_products() {
    for source in [
        "(assert (forall ((x Bool) (y Bool)) (= (and x y) (and y x))))",
        "(assert (not (forall ((x (_ BitVec 4))) (= (bvadd x #x1) x))))",
        "(assert (exists ((x RoundingMode)) (distinct x RTZ)))",
        "(assert (forall ((x RoundingMode)) (or (= x RNE) (= x RNA) (= x RTP) (= x RTN) (= x RTZ))))",
        "(assert (not (exists ((x (_ BitVec 4))) (bvult x #x0))))",
    ] {
        assert!(accepts(source, "()"), "{source}");
    }
    assert!(!accepts(
        "(assert (forall ((x (_ BitVec 4))) (= x #xf)))",
        "()"
    ));
}

#[test]
fn quantified_residual_sat_checks_witnesses_outside_sampled_values() {
    let hidden = "((_ to_fp 8 24) #x3fa12345)";
    for claim in [
        format!("(exists ((x Float32)) (= x {hidden}))"),
        format!("(not (forall ((x Float32)) (not (= x {hidden}))))"),
        "(exists ((x (_ BitVec 64))) (= (bvadd x (_ bv7 64)) (_ bv123456789 64)))".into(),
        "(exists ((x Float32) (b (_ BitVec 32))) (and (= ((_ to_fp 8 24) b) x) (= b #x3fa12345)))"
            .into(),
    ] {
        assert!(accepts(&format!("(assert {claim})"), "()"), "{claim}");
    }
    assert!(!accepts(
        "(assert (exists ((x Float32)) (and (= x ((_ to_fp 8 24) #x3fa12345)) (fp.isZero x))))",
        "()"
    ));
    assert!(!accepts(
        "(declare-const g Float32)(assert (exists ((x Float32)) (and (= x g) (= x ((_ to_fp 8 24) #x3fa12345)))))",
        "((define-fun g () Float32 (_ +zero 8 24)))"
    ));
}

#[test]
fn quantified_residual_sat_refuses_a_spurious_abstract_arithmetic_witness() {
    let ground =
        parse("(declare-const x Float32)(assert (= (fp.mul RNE x x) ((_ to_fp 8 24) #xbf800000)))")
            .unwrap();
    let refs = ground.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let proposals = finite::abstraction::propose(&refs, &control, false).unwrap();
    assert!(!proposals.is_empty());
    assert!(finite::abstraction::propose(&refs, &control, true)
        .unwrap()
        .is_empty());
    for printed in proposals {
        assert!(judge(&refs, &printed, &control).is_err());
    }
    assert!(!accepts(
        "(assert (exists ((x Float32)) (= (fp.mul RNE x x) ((_ to_fp 8 24) #xbf800000))))",
        "()"
    ));
}

#[test]
fn quantified_model_residual_proofs_keep_global_and_local_scopes() {
    let zero = "((define-fun g () Float32 (_ +zero 8 24)))";
    let negative_zero = "((define-fun g () Float32 (_ -zero 8 24)))";
    let source = "(declare-const g Float32)(define-fun p ((a Float32)) Bool (= g (_ +zero 8 24)))(assert (let ((g (_ -zero 8 24))) (forall ((x Float32)) (p x))))";
    assert!(accepts(source, zero));
    assert!(!accepts(source, negative_zero));
    assert!(accepts("(declare-const g Float32)(assert (let ((g (_ -oo 8 24)) (y g)) (forall ((g Float32)) (not (fp.lt (fp.abs g) y)))))", zero));
    assert!(!accepts("(declare-const g Float32)(assert (let ((g (_ -oo 8 24)) (y g)) (forall ((g Float32)) (not (fp.lt (fp.abs g) y)))))", "((define-fun g () Float32 (_ +oo 8 24)))"));
    assert!(accepts(
        "(define-sort F () Float32)(assert (not (exists ((x F)) (fp.isNegative (fp.abs x)))))",
        "()"
    ));
}

#[test]
fn quantified_model_does_not_use_other_original_assertions_as_premises() {
    let hidden = "((_ to_fp 8 24) #x3fa12345)";
    for suffix in [
        "",
        "(assert false)",
        "(assert (not (exists ((y Float32)) (= y ((_ to_fp 8 24) #x3fa12345)))))",
    ] {
        let source = format!("(assert (forall ((x Float32)) (not (= x {hidden})))){suffix}");
        assert!(!accepts(&source, "()"), "{source}");
    }
    assert!(!accepts(
        "(declare-const y Float32)(assert (not (exists ((x Float32)) (fp.lt (fp.abs x) y))))",
        "((define-fun y () Float32 (_ +oo 8 24)))"
    ));
    assert!(accepts(
        "(declare-const y Float32)(assert (not (exists ((x Float32)) (fp.lt (fp.abs x) y))))",
        "((define-fun y () Float32 (_ -oo 8 24)))"
    ));
}

#[test]
fn quantified_model_native_truth_requires_checked_evidence_and_live_control() {
    let expr = parse("(forall ((x Float32)) (= x x))").unwrap().remove(0);
    let env = Environment {
        quantified_models: true,
        ..Environment::default()
    };
    let control = CheckControl::new(&CheckLimits::default());
    assert!(evaluate(&env, &expr, &HashMap::new(), &control).unwrap());
    finite::abstraction::force_evidence_for_test(UnsatEvidenceLevel::Trusted);
    assert!(evaluate(&env, &expr, &HashMap::new(), &control).is_err());
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(evaluate(&env, &expr, &HashMap::new(), &cancelled).is_err());
    let limited = control.within_work(2);
    assert!(evaluate(&env, &expr, &HashMap::new(), &limited).is_err());
}

#[test]
fn quantified_model_candidate_strips_proxies_and_rechecks_original_globals() {
    let commands = parse("(declare-const y Float32)(assert (fp.isNegative y))(assert (not (exists ((x Float32)) (fp.lt (fp.abs x) y))))").unwrap();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let (printed, _) = check_model(&commands.iter().collect::<Vec<_>>(), &control)
        .unwrap()
        .unwrap();
    let values = model_values(&printed, &control).unwrap();
    assert_eq!(values.len(), 1);
    assert!(values.contains_key("y"));
    assert!(judge(&commands.iter().collect::<Vec<_>>(), &printed, &control).is_ok());
    assert!(!accepts("(declare-const y Float32)(assert (fp.isNegative y))(assert (not (exists ((x Float32)) (fp.lt (fp.abs x) y))))", "((define-fun y () Float32 (_ +oo 8 24)))"));
}

#[test]
fn quantified_model_sampling_proposals_supply_checked_nonextremal_bv_witnesses() {
    let source = "(declare-const y Float32)(assert (fp.isNaN y))(assert (exists ((b (_ BitVec 32))) (and (= ((_ to_fp 8 24) b) y) (= (bvand b #x7fffffff) #x7fa12345))))(assert (not (exists ((x Float32)) (fp.isNegative (fp.abs x)))))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let printed = "((define-fun y () Float32 (_ NaN 8 24)))";
    assert!(judge(&refs, printed, &control).is_ok());
    assert!(judge_with_samples(
        &refs,
        printed,
        &[Value::Bits(32, 0x7fa12345u32.into())],
        &control
    )
    .is_ok());
    assert!(judge_with_samples(
        &refs,
        printed,
        &[Value::Bits(32, 0x7fa12347u32.into())],
        &control
    )
    .is_ok());
    let impossible = parse(&source.replace("#x7fa12345", "#xffa12345")).unwrap();
    assert!(judge_with_samples(
        &impossible.iter().collect::<Vec<_>>(),
        printed,
        &[Value::Bits(32, 0xffa12345u32.into())],
        &control
    )
    .is_err());
    let (candidate, _) = check_model(&refs, &control).unwrap().unwrap();
    let values = model_values(&candidate, &control).unwrap();
    assert_eq!(values.len(), 1);
    assert_eq!(
        values.get("y").unwrap().sort(),
        Sort::Float(Format::new(8, 24).unwrap())
    );
}

#[test]
fn quantified_model_repairs_bounded_polynomial_image_complements_with_nan() {
    let source = "(declare-fun x4 () (_ FloatingPoint 8 24))(declare-fun x2 () (_ BitVec 32))(declare-fun x3 () (_ BitVec 32))(assert (= x2 (_ bv0 32)))(assert (not (exists ((x1 (_ FloatingPoint 8 24))) (and (fp.leq x1 ((_ to_fp 8 24) RNE 1)) (fp.geq x1 (fp.neg ((_ to_fp 8 24) RNE 1))) (= (fp.add RNE (fp.mul RNE x1 ((_ to_fp 8 24) RNE 0.20000001)) (fp.add RNE (fp.mul RNE ((_ to_fp 8 24) RNE 0.30000001) x1) (fp.mul RNE ((_ to_fp 8 24) RNE 0.50000001) x1))) x4)))))(assert (= x3 (_ bv1 32)))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let (printed, _) = check_model(&refs, &control).unwrap().unwrap();
    let values = model_values(&printed, &control).unwrap();
    assert_eq!(values.get("x2"), Some(&Value::Bits(32, 0.into())));
    assert_eq!(values.get("x3"), Some(&Value::Bits(32, 1.into())));
    let Value::Float(f, bits) = values.get("x4").unwrap() else {
        panic!("FP image output");
    };
    let mut env = Environment::default();
    env.values.insert("y".into(), Value::Float(*f, *bits));
    assert_eq!(
        env.eval(
            &parse("(fp.isNaN y)").unwrap().remove(0),
            &HashMap::new(),
            &control
        )
        .unwrap(),
        Value::Boolean(true)
    );
    assert!(judge(&refs, &printed, &control).is_ok());
    let wrong = printed.replace("(_ bv1 32)", "(_ bv0 32)");
    assert!(judge(&refs, &wrong, &control).is_err());
}

#[test]
fn quantified_model_nan_repair_cannot_override_original_constraints() {
    let source =
        "(declare-const y Float32)(assert (fp.isZero y))(assert (forall ((x Float32)) (= x x)))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let (printed, _) = check_model(&refs, &control).unwrap().unwrap();
    assert!(judge(&refs, &printed, &control).is_ok());
    assert!(!accepts(source, "((define-fun y () Float32 (_ NaN 8 24)))"));
}

#[test]
fn quantified_model_repairs_dependent_outputs_and_rechecks_every_equality() {
    let source = "(declare-const input Float32)(declare-const square Float32)(declare-const coefficient Float32)(declare-const output Float32)(assert (exists ((b (_ BitVec 32))) (and (= b #x3f400000) (= input ((_ to_fp 8 24) b)))))(assert (and (= square (fp.mul RNE input input)) (= output (fp.add RNE square coefficient))))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(10)),
        cancellation: None,
    });
    let (printed, _) = check_model(&refs, &control).unwrap().unwrap();
    assert!(judge(&refs, &printed, &control).is_ok());
    let values = model_values(&printed, &control).unwrap();
    assert_eq!(
        values["input"],
        Value::Float(Format::new(8, 24).unwrap(), 0x3f400000)
    );
    assert_eq!(
        values["square"],
        Value::Float(Format::new(8, 24).unwrap(), 0x3f100000)
    );
    let contradictory = parse(&format!("{source}(assert (= square (_ +zero 8 24)))")).unwrap();
    assert!(judge(
        &contradictory.iter().collect::<Vec<_>>(),
        &printed,
        &control
    )
    .is_err());
}

#[test]
fn quantified_candidate_repairs_guarded_witness_outputs_and_rechecks_originals() {
    let source = "(declare-const output Float32)(declare-const bits (_ BitVec 32))(assert (exists ((mode RoundingMode)) (and (= mode RTP) (= output (fp.add mode ((_ to_fp 8 24) #x3f800000) ((_ to_fp 8 24) #x33800000))))))";
    let control = CheckControl::new(&CheckLimits::default());
    let f = Format::new(8, 24).unwrap();
    for (constraint, proxy, initial, expected) in [
        ("", true, 1, Some(0x3f800001)),
        ("", false, 1, None),
        ("(assert (fp.isZero output))", true, 1, None),
        (
            "(assert (= output ((_ to_fp 8 24) bits)))",
            true,
            0x3f800000,
            None,
        ),
    ] {
        let commands = parse(&format!("{source}{constraint}")).unwrap();
        let refs = commands.iter().collect::<Vec<_>>();
        let prepared = prepare(&refs, &control).unwrap();
        let ground = prepared.iter().collect::<Vec<_>>();
        let mut values = HashMap::from([
            ("output".into(), Value::Float(f, initial)),
            ("bits".into(), Value::Bits(32, 0x3f800000u32.into())),
        ]);
        for command in &prepared {
            let xs = items(command).unwrap();
            if xs.len() == 3 && atom(&xs[0]) == Some("declare-const") {
                let name = symbol(&xs[1]).unwrap();
                match atom(&xs[2]) {
                    Some("Bool") => {
                        values.insert(name.into(), Value::Boolean(proxy));
                    }
                    Some("RoundingMode") => {
                        values.insert(name.into(), Value::Rounding(2));
                    }
                    _ => {}
                }
            }
        }
        let result = judge_candidate(&refs, &ground, &printed_model(values), &control).unwrap();
        if let Some(bits) = expected {
            let (printed, _) = result.expect("checked guarded witness repair");
            let values = model_values(&printed, &control).unwrap();
            assert_eq!(values.len(), 2, "private witness symbols must be stripped");
            assert_eq!(values["output"], Value::Float(f, bits));
            assert!(judge(&refs, &printed, &control).is_ok());
        } else {
            assert!(
                result.is_none(),
                "original constraint must reject the repair"
            );
        }
    }
}

#[test]
fn quantified_candidate_repair_rechecks_separate_original_constraints() {
    let source = "(declare-const a Float32)(declare-const square Float32)(assert (= a ((_ to_fp 8 24) #x3f400000)))(assert (= square (fp.mul RNE a a)))";
    let printed = "((define-fun a () Float32 ((_ to_fp 8 24) #x3f400000))(define-fun square () Float32 (_ +zero 8 24)))";
    let control = CheckControl::new(&CheckLimits::default());
    let commands = parse(source).unwrap();
    assert!(
        repair_candidate(&commands.iter().collect::<Vec<_>>(), printed, &control)
            .unwrap()
            .is_some()
    );
    let commands = parse(&format!("{source}(assert (fp.isZero square))")).unwrap();
    assert!(
        repair_candidate(&commands.iter().collect::<Vec<_>>(), printed, &control)
            .unwrap()
            .is_none()
    );
}

#[test]
fn quantified_model_nan_repair_preserves_representation_inputs_and_transitive_aliases() {
    for representation in [
        "(fp ((_ extract 63 63) b) ((_ extract 62 52) b) ((_ extract 51 0) b))",
        "((_ to_fp 11 53) b)",
    ] {
        let source = format!("(define-sort F () Float64)(declare-const input F)(declare-const alias F)(declare-const alias2 F)(declare-const coefficient F)(declare-const output F)(declare-const high (_ BitVec 32))(assert (bvslt high #x00000000))(assert (= alias input))(assert (= alias2 alias))(assert (= output (fp.mul RNE coefficient (fp.add RNE alias2 coefficient))))(assert (exists ((b (_ BitVec 64))) (and (= high ((_ extract 63 32) b)) (bvult (bvand ((_ extract 63 32) b) #x7fffffff) #x3ff00000) (= input {representation}))))");
        let commands = parse(&source).unwrap();
        let refs = commands.iter().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(std::time::Duration::from_secs(10)),
            cancellation: None,
        });
        let (printed, _) = check_model(&refs, &control).unwrap().unwrap();
        let values = model_values(&printed, &control).unwrap();
        let input = values.get("input").unwrap();
        assert_eq!(values.get("alias"), Some(input));
        assert_eq!(values.get("alias2"), Some(input));
        let Value::Float(f, bits) = input else {
            panic!("FP input");
        };
        assert_ne!(
            (bits >> (f.precision - 1)) & ((1u128 << f.exponent) - 1),
            (1u128 << f.exponent) - 1
        );
        assert_eq!(bits >> (f.width() - 1), 1);
        let Value::Float(f, bits) = values.get("output").unwrap() else {
            panic!("FP output");
        };
        assert_eq!(
            (bits >> (f.precision - 1)) & ((1u128 << f.exponent) - 1),
            (1u128 << f.exponent) - 1
        );
        assert_ne!(bits & ((1u128 << (f.precision - 1)) - 1), 0);
        assert!(judge_with_samples(
            &refs,
            &printed,
            &[match input {
                Value::Float(f, bits) => Value::Bits(f.width(), (*bits).into()),
                _ => unreachable!(),
            },],
            &control
        )
        .is_ok());
    }
}

#[test]
fn quantified_model_refuses_bad_binders_and_generated_name_shadowing() {
    for source in [
        "(assert (exists () true))",
        "(assert (exists ((x Bool) (x Bool)) x))",
        "(assert (exists ((x Real)) (= x x)))",
        "(assert (exists ((x Float32)) #b0))",
        "(define-fun |fp| ((s (_ BitVec 1)) (e (_ BitVec 8)) (m (_ BitVec 23))) Float32 (_ +zero 8 24))(assert (forall ((x Float32)) (= x x)))",
        "(define-fun f () Bool (exists ((x Bool)) x))(assert (forall ((x Bool)) (or x f)))",
        "(define-fun f ((a Bool)) Bool a)(assert (exists ((f Bool)) (f true)))",
    ] {
        assert!(!accepts(source, "()"), "{source}");
    }
}

#[test]
fn quantified_model_handles_symbolic_rounding_in_a_mixed_fp_polynomial() {
    let commands = parse(POLYNOMIAL_WITH_SYMBOLIC_ROUNDING)
        .unwrap()
        .into_iter()
        .filter(|command| {
            items(command)
                .ok()
                .and_then(|xs| xs.first())
                .and_then(atom)
                .is_some_and(|name| matches!(name, "declare-fun" | "assert"))
        })
        .collect::<Vec<_>>();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(1)),
        cancellation: None,
    });
    let Some((printed, _)) = check_model(&refs, &control)
        .unwrap_or_else(|reason| panic!("mixed FP polynomial proposal: {reason}"))
    else {
        panic!("missing checked mixed FP polynomial model");
    };
    let values = model_values(&printed, &control).unwrap();
    assert_eq!(values.len(), 19);
    assert!(matches!(values.get("x2"), Some(Value::Rounding(0..=4))));
    assert_eq!(values.get("x6"), values.get("x13"));
    assert!(judge(&refs, &printed, &control).is_ok());
}

const POLYNOMIAL_WITH_SYMBOLIC_ROUNDING: &str = r#"(set-option :print-success false)
(set-logic BVFPLRA)
(declare-fun x8 () (_ FloatingPoint 11 53))
(declare-fun x11 () (_ FloatingPoint 11 53))
(declare-fun x4 () (_ FloatingPoint 11 53))
(declare-fun x12 () (_ FloatingPoint 11 53))
(declare-fun x1 () (_ FloatingPoint 11 53))
(declare-fun x17 () (_ FloatingPoint 11 53))
(declare-fun x5 () (_ FloatingPoint 11 53))
(declare-fun x7 () (_ FloatingPoint 11 53))
(declare-fun x13 () (_ FloatingPoint 11 53))
(declare-fun x18 () (_ FloatingPoint 11 53))
(declare-fun x9 () (_ BitVec 32))
(declare-fun x16 () (_ BitVec 32))
(declare-fun x15 () (_ FloatingPoint 11 53))
(declare-fun x14 () (_ FloatingPoint 11 53))
(declare-fun x6 () (_ FloatingPoint 11 53))
(declare-fun x20 () (_ FloatingPoint 11 53))
(declare-fun x19 () (_ FloatingPoint 11 53))
(declare-fun x10 () (_ FloatingPoint 11 53))
(declare-fun x2 () RoundingMode)
(assert (and (bvslt x9 (_ bv0 32)) (= (fp.mul x2 x19 (fp.add x2 (fp.mul x2 x19 (fp.add x2 (fp.mul x2 (fp.add x2 x1 (fp.mul x2 (fp.add x2 (fp.mul x2 (fp.add x2 x12 (fp.mul x2 x19 x7)) x19) x8) x19)) x19) x10)) x14)) x20) (= x5 (fp.add x2 x11 (fp.mul x2 x19 (fp.add x2 x17 (fp.mul x2 x19 (fp.add x2 x15 (fp.mul x2 (fp.add x2 (fp.mul x2 x4 x19) x18) x19))))))) (= (fp.mul x2 ((_ to_fp 11 53) x2 (/ 1 2)) (fp.add x2 x11 x13)) x19)))
(assert (and (exists ((x3 (_ BitVec 64))) (and (= x16 (bvand ((_ extract 63 32) x3) (_ bv2147483647 32))) (= (fp ((_ extract 63 63) x3) ((_ extract 62 52) x3) ((_ extract 51 0) x3)) x6))) (exists ((x3 (_ BitVec 64))) (and (not (bvsge (bvand (_ bv2147483647 32) ((_ extract 63 32) x3)) (_ bv1072693248 32))) (= x6 (fp ((_ extract 63 63) x3) ((_ extract 62 52) x3) ((_ extract 51 0) x3))))) (= x6 x13) (exists ((x3 (_ BitVec 64))) (and (= x9 ((_ extract 63 32) x3)) (= (fp ((_ extract 63 63) x3) ((_ extract 62 52) x3) ((_ extract 51 0) x3)) x6)))))
(assert (not false))
(check-sat)
(exit)
"#;

#[test]
fn quantified_candidate_checks_signed_zero_repairs_and_retains_subnormals() {
    let control = CheckControl::new(&CheckLimits::default());
    for (e, p) in [(3, 5), (8, 24), (11, 53)] {
        let f = Format::new(e, p).unwrap();
        for negative in [false, true] {
            let sign = u128::from(negative) << (f.width() - 1);
            let printed = printed_model(HashMap::from([("y".into(), Value::Float(f, sign | 1))]));
            let polarity = if negative {
                "fp.isNegative"
            } else {
                "fp.isPositive"
            };
            let source = format!("(declare-const y (_ FloatingPoint {e} {p}))(assert (and (fp.isZero y) ({polarity} y)))");
            let commands = parse(&source).unwrap();
            let refs = commands.iter().collect::<Vec<_>>();
            let (repaired, _) = repair_candidate(&refs, &printed, &control)
                .unwrap()
                .expect("signed zero proposal");
            assert!(judge(&refs, &repaired, &control).is_ok());
            assert_eq!(
                model_values(&repaired, &control).unwrap()["y"],
                Value::Float(f, sign)
            );
            let source =
                format!("(declare-const y (_ FloatingPoint {e} {p}))(assert (fp.isSubnormal y))");
            let commands = parse(&source).unwrap();
            let (retained, _) =
                repair_candidate(&commands.iter().collect::<Vec<_>>(), &printed, &control)
                    .unwrap()
                    .expect("original subnormal remains available");
            assert_eq!(
                model_values(&retained, &control).unwrap()["y"],
                Value::Float(f, sign | 1)
            );
        }
    }
}

#[test]
fn quantified_model_refines_bounded_image_proposals_before_expensive_rechecks() {
    let source = "(declare-const a Float32)(declare-const b Float32)(declare-const positive Float32)(declare-const output Float32)
(assert (not (and (fp.geq a (fp.neg ((_ to_fp 8 24) RNE 1)))
    (exists ((x Float32)) (and (= output (fp.add RNE (fp.mul RNE ((_ to_fp 8 24) RNE 0.2) x) (fp.add RNE (fp.mul RNE x ((_ to_fp 8 24) RNE 0.5)) (fp.mul RNE ((_ to_fp 8 24) RNE 0.3) x)))) (fp.leq (fp.neg ((_ to_fp 8 24) RNE 1)) x) (fp.geq ((_ to_fp 8 24) RNE 1) x)))
    (fp.geq ((_ to_fp 8 24) RNE 1) a) (fp.gt positive (_ +zero 8 24)))))
(assert (and (fp.geq ((_ to_fp 8 24) RNE 1) b) (fp.gt positive (_ +zero 8 24)) (fp.leq (fp.neg ((_ to_fp 8 24) RNE 1)) a) (fp.leq (fp.neg ((_ to_fp 8 24) RNE 1)) b) (fp.geq ((_ to_fp 8 24) RNE 1) a)))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(5)),
        cancellation: None,
    });
    let (printed, _) = check_model(&refs, &control)
        .unwrap()
        .expect("a refined model is checked within the production search window");
    assert!(judge(&refs, &printed, &control).is_ok());
}

#[test]
fn bounded_nan_repair_respects_both_bounds_and_the_original_quantifier() {
    let coarse = "((define-fun x () Float32 (_ +zero 8 24))
                   (define-fun y () Float32 (_ +zero 8 24)))";
    let control = CheckControl::new(&CheckLimits::default());
    for (constraint, accepted) in [("(fp.isNaN y)", true), ("(fp.isZero y)", false)] {
        let source = format!(
            "(declare-const x Float32)(declare-const y Float32)
            (assert (and (fp.gt x (_ +zero 8 24)) (fp.lt x (_ +oo 8 24))))
            (assert (forall ((z Bool)) (=> z {constraint})))"
        );
        let commands = parse(&source).unwrap();
        let refs = commands.iter().collect::<Vec<_>>();
        let prepared = prepare(&refs, &control).unwrap();
        let bounds = violated_bounds(&refs, coarse, &control).unwrap().unwrap();
        let result = try_bounded_nan(
            bounds,
            &refs,
            &prepared.iter().collect::<Vec<_>>(),
            &control,
        );
        assert_eq!(result.is_some(), accepted);
        if let Some((printed, _)) = result {
            assert!(judge(&refs, &printed, &control).is_ok());
        }
        let (printed, _) = check_model(&refs, &control)
            .unwrap()
            .expect("checked model after repair or fallback");
        assert!(judge(&refs, &printed, &control).is_ok());
    }
}
