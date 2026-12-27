use super::*;
use crate::certify::real_eval::{RealRoots, RealSymbol};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

#[path = "nonlinear_critical_move_tests.rs"]
mod critical_moves;

#[path = "nonlinear_parameter_tests.rs"]
mod parameter;

#[path = "nonlinear_bound_tests.rs"]
mod bounds;

#[path = "nonlinear_guard_tests.rs"]
mod guards;

fn q(numerator: i64, denominator: i64) -> Rational {
    Rational::from((numerator, denominator))
}

#[test]
fn cell_sampler_controlled_covers_each_known_root_cell() {
    let control = CheckControl::new(&CheckLimits::default());
    for (coefficients, roots) in [
        (
            vec![q(-6, 1), q(11, 1), q(-6, 1), q(1, 1)],
            vec![q(1, 1), q(2, 1), q(3, 1)],
        ),
        (
            vec![q(2, 1), q(-3, 1), q(0, 1), q(1, 1)],
            vec![q(-2, 1), q(1, 1)],
        ),
    ] {
        let samples = cell_samples_controlled(&coefficients, 4096, &control).unwrap();
        // Compare against the full Sturm counts, including a repeated
        // root and exact dyadic endpoints.
        assert_eq!(
            sample_roots(
                &coefficients,
                4096,
                Refinement::Separate(20),
                Some(&control)
            )
            .unwrap(),
            cell_samples_refined(&coefficients, 4096, 20).unwrap()
        );
        assert!(samples.iter().any(|sample| sample < &roots[0]));
        assert!(samples.iter().any(|sample| sample > roots.last().unwrap()));
        for pair in roots.windows(2) {
            assert!(samples
                .iter()
                .any(|sample| sample > &pair[0] && sample < &pair[1]));
        }
    }
}

#[test]
fn cell_sampler_controlled_stops_inside_arithmetic_without_stopping_its_parent() {
    use std::{cell::Cell, rc::Rc, time::Duration};
    let elapsed = Rc::new(Cell::new(Duration::ZERO));
    let clock = Rc::clone(&elapsed);
    let parent = CheckControl::with_test_clock(&CheckLimits::default(), move || {
        let now = clock.get();
        clock.set(now + Duration::from_millis(1));
        now
    });
    let child = parent.within(Duration::from_millis(20));
    let mut polynomial = vec![q(0, 1); 9];
    polynomial[0] = q(-1, 1);
    polynomial[8] = q(1, 1);
    assert!(cell_samples_controlled(&polynomial, 4096, &child).is_none());
    assert_eq!(
        child.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
    assert!(parent.poll().is_ok());
    let exhausted = parent.within_work(0);
    assert!(cell_samples_controlled(&polynomial, 4096, &exhausted).is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn parameter_samples_stop_inside_refined_cell_arithmetic_without_stopping_its_parent() {
    use std::{cell::Cell, rc::Rc, time::Duration};
    let elapsed = Rc::new(Cell::new(Duration::ZERO));
    let clock = Rc::clone(&elapsed);
    let parent = CheckControl::with_test_clock(&CheckLimits::default(), move || {
        let now = clock.get();
        clock.set(now + Duration::from_millis(1));
        now
    });
    let original = originals("(declare-const x Real)(assert (> x 0.0))");
    let sorts = sorts(&original.symbols);
    let preferred =
        vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
    let mut space = jump_space(&original, &sorts, &preferred, &parent);
    space.bounds = Some(vec![(K::GreaterThan, Polynomial::symbol(0))]);
    // One clock tick per poll: the deadline lands past the root-isolation pass, inside the
    // sixteen refinements of each of x^8 - 1's two isolated roots.
    let child = parent.within(Duration::from_millis(160));
    let mut polynomial = vec![q(0, 1); 9];
    polynomial[0] = q(-1, 1);
    polynomial[8] = q(1, 1);
    let stopped = super::parameter::samples(&space, &polynomial, Some(&child));
    assert!(stopped.is_empty());
    assert_eq!(
        child.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
    assert!(parent.poll().is_ok());
    let exhausted = parent.within_work(0);
    let stopped = super::parameter::samples(&space, &polynomial, Some(&exhausted));
    assert!(stopped.is_empty());
    assert!(parent.poll().is_ok());
}

#[test]
fn proportional_restrictions_contribute_one_cell_boundary_polynomial() {
    let control = CheckControl::new(&CheckLimits::default());
    let quadratic = vec![q(-2, 1), q(0, 1), q(1, 1)];
    let mut restrictions = vec![Vec::new(), vec![q(7, 1)], vec![q(0, 1); 4]];
    for scale in -32..=32 {
        let mut scaled: Vec<_> = quadratic.iter().map(|c| c.clone() * scale).collect();
        scaled.push(q(0, 1));
        restrictions.push(scaled);
    }
    assert_eq!(
        cell_polynomial(restrictions, usize::MAX, &control).unwrap(),
        quadratic
    );
}

#[test]
fn duplicate_restrictions_leave_degree_for_distinct_cell_boundaries() {
    let control = CheckControl::new(&CheckLimits::default());
    let first = vec![q(-1, 2), q(1, 1)];
    let second = vec![q(-3, 1), q(1, 1)];
    let restrictions = vec![
        first.clone(),
        vec![q(1, 1), q(-2, 1)],
        first.clone(),
        second.clone(),
    ];
    let together = cell_polynomial(restrictions, 2, &control).unwrap();
    assert_eq!(together, product(&first, &second));
    let samples = cell_samples(&together, 4096).unwrap();
    assert!(samples.iter().any(|s| *s < q(1, 2)));
    assert!(samples.iter().any(|s| *s > q(1, 2) && *s < q(3, 1)));
    assert!(samples.iter().any(|s| *s > q(3, 1)));
    assert_eq!(
        cell_polynomial([first], 0, &control).unwrap(),
        vec![q(1, 1)]
    );
}

#[test]
fn distinct_atoms_can_share_a_boundary_after_specialization() {
    let control = CheckControl::new(&CheckLimits::default());
    let x = Polynomial::symbol(0);
    let y = Polynomial::symbol(1);
    let atoms = [x.add(&y, -1), x.scale(&q(-2, 1)).add(&y, 1)];
    assert_ne!(atoms[0], atoms[1]);
    let assigned = [q(0, 1), q(0, 1)];
    let restricted = atoms.iter().map(|p| p.univariate(0, &assigned).unwrap());
    let together = cell_polynomial(restricted, usize::MAX, &control).unwrap();
    assert_eq!(together, vec![q(0, 1), q(1, 1)]);
    assert_eq!(
        cell_samples(&together, 4096).unwrap(),
        vec![q(-1, 1), q(0, 1), q(1, 1)]
    );
}

#[test]
fn repeated_cell_boundaries_observe_the_child_work_limit() {
    let control = CheckControl::new(&CheckLimits::default());
    let child = control.within_work(8);
    let restrictions = std::iter::repeat_with(|| vec![q(-1, 1), q(1, 1)]).take(100);
    assert!(cell_polynomial(restrictions, 2, &child).is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn cell_samples_keep_sturm_members_within_a_small_size_cap() {
    // 3x^8 - 7x^6 + 2x^5 + 9x^3 - 4x + 1 has four real roots, near -1.777, -0.683, 0.333 and
    // 0.447. Its Sturm remainders reach 548-bit coefficients over the rationals and 46 bits as
    // primitive integer polynomials, so a 64-bit cap still isolates every root.
    let p = [1, -4, 0, 9, 0, 2, -7, 0, 3].map(|c| q(c, 1));
    let samples = cell_samples(&p, 64).unwrap();
    let cells = [
        (q(-100, 1), q(-1777, 1000)),
        (q(-1776, 1000), q(-683, 1000)),
        (q(-682, 1000), q(332, 1000)),
        (q(333, 1000), q(446, 1000)),
        (q(447, 1000), q(100, 1)),
    ];
    for (low, high) in &cells {
        assert!(
            samples.iter().any(|s| s > low && s < high),
            "no sample in ({low}, {high}): {samples:?}"
        );
    }
}

#[test]
fn cell_samples_fall_between_and_beyond_the_roots() {
    // x^2 - 2: roots at -sqrt 2 and sqrt 2.
    let samples = cell_samples(&[q(-2, 1), q(0, 1), q(1, 1)], 1 << 20).unwrap();
    let (below, between, above) = (
        samples.iter().any(|s| *s < q(-1414, 1000)),
        samples
            .iter()
            .any(|s| *s > q(-1414, 1000) && *s < q(1414, 1000)),
        samples.iter().any(|s| *s > q(1415, 1000)),
    );
    assert!(below && between && above, "{samples:?}");
    // (x - 1/2)^2 (x - 3): the squarefree part keeps two roots and three cells; a sample is a root
    // only when a halving lands on it exactly.
    let p = product(
        &product(&[q(-1, 2), q(1, 1)], &[q(-1, 2), q(1, 1)]),
        &[q(-3, 1), q(1, 1)],
    );
    let samples = cell_samples(&p, 1 << 20).unwrap();
    let cells = [
        samples.iter().any(|s| *s < q(1, 2)),
        samples.iter().any(|s| *s > q(1, 2) && *s < q(3, 1)),
        samples.iter().any(|s| *s > q(3, 1)),
    ];
    assert_eq!(cells, [true; 3], "{samples:?}");
    for sample in &samples {
        assert!(
            evaluate(&p, sample) != 0 || *sample == q(1, 2) || *sample == q(3, 1),
            "{sample}"
        );
    }
    // A constant has one cell.
    assert_eq!(
        cell_samples(&[q(5, 1)], 1 << 20).unwrap(),
        vec![Rational::new()]
    );
}

#[test]
fn polynomials_cover_products_sums_and_constant_quotients_only() {
    let numeral = |value: i64| RealNode {
        kind: K::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::from_parts(value.into(), 1.into())),
    };
    let node = |kind, args: &[u32]| RealNode {
        kind,
        sort: RealSort::Real,
        args: args.into(),
        constant: None,
    };
    let nodes = vec![
        node(K::Variable(0), &[]),
        node(K::Variable(1), &[]),
        numeral(2),
        node(K::Mul, &[0, 0, 1]),
        node(K::Div, &[3, 2]),
        node(K::Div, &[2, 1]),
        node(K::Sub, &[4, 1, 2]),
    ];
    let polynomials = polynomials(&nodes, &CheckControl::new(&CheckLimits::default())).unwrap();
    let x2y_half = Polynomial(BTreeMap::from([(vec![(0, 2), (1, 1)], q(1, 2))]));
    assert_eq!(polynomials[4], Some(x2y_half.clone()));
    assert_eq!(
        polynomials[5], None,
        "a quotient by a symbol has no polynomial"
    );
    let expected = x2y_half
        .add(&Polynomial::symbol(1), -1)
        .add(&Polynomial::constant(q(2, 1)), -1);
    assert_eq!(polynomials[6], Some(expected));
}

/// Originals of `script` (QF_NRA), its symbol sorts, and its roots.
fn originals(script: &str) -> super::super::Originals {
    let control = CheckControl::new(&CheckLimits::default());
    super::super::tests::originals_of(
        &format!("(set-logic QF_NRA){script}(check-sat)"),
        super::super::RealSyntaxLogic::QfNra,
        &control,
    )
}

fn sorts(symbols: &[RealSymbol]) -> Vec<RealSort> {
    symbols.iter().map(|symbol| symbol.result_sort).collect()
}

fn jump_space<'a>(
    original: &'a super::super::Originals,
    sorts: &'a [RealSort],
    preferred: &'a [RealEvalValue],
    control: &CheckControl,
) -> Space<'a> {
    let comparisons = comparisons(
        &original.nodes,
        &polynomials(&original.nodes, control).unwrap(),
    );
    Space {
        nodes: &original.nodes,
        roots: &original.roots,
        sorts,
        preferred,
        atoms: atoms(&comparisons),
        comparisons,
        clauses: clauses(&original.nodes, &original.roots, control).unwrap(),
        bits: 4096,
        completion: None,
        bounds: None,
    }
}

fn accepts_jump(
    original: &super::super::Originals,
    values: &[RealEvalValue],
    control: &CheckControl,
) -> bool {
    let roots = RealRoots {
        assertions: original.roots.clone().into(),
        assumptions: Box::new([]),
    };
    super::super::satisfies(
        original,
        &roots,
        &super::super::model_of(original, values.to_vec()),
        &super::super::Limits::corpus(),
        control,
    )
}

#[test]
fn separate_roots_expose_a_narrow_rational_gap() {
    let mut script = String::from(
        "(declare-const x Real)(assert (> (* x x) 2))(assert (< (* x x) 2.00000000001))",
    );
    for limit in 3..36 {
        script.push_str(&format!("(assert (< (* x x) {limit}))"));
    }
    let source = originals(&script);
    let control = CheckControl::new(&CheckLimits::default());
    let sample = |active: &CheckControl| {
        independent_cells(
            &source.nodes,
            &source.roots,
            source.symbols.len(),
            4096,
            &|values| accepts_jump(&source, values, active),
            active,
        )
    };
    assert!(sample(&control.within_work(1)).is_none());
    let values = sample(&control).expect("a rational between the roots");
    let x = number(&values[0]).unwrap();
    let square = x.square();
    assert!(square > 2 && square < q(200_000_000_001, 100_000_000_000));
    script.push_str("(assert (<= (* x x) 2))");
    let impossible = originals(&script);
    assert!(independent_cells(
        &impossible.nodes,
        &impossible.roots,
        impossible.symbols.len(),
        4096,
        &|values| accepts_jump(&impossible, values, &control),
        &control,
    )
    .is_none());
}

#[test]
fn the_search_finds_a_point_inside_a_polynomial_region() {
    // x6 > x5 >= 0, 1 < x1 < x6, and a cubic in x6 below a quartic in x1, as the meti-tarski files
    // state them.
    let originals = originals(
        "(declare-fun x6 () Real)(declare-fun x1 () Real)(declare-fun x5 () Real)\
         (assert (and (>= x5 0.0) (> x6 x5) (> x1 1.0) (< x1 x6)\
         (< (* x6 x6 x6) (- (* x1 x1 x1 x1) 1.0))))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let zero = RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
    let found = search(
        &originals.nodes,
        &originals.roots,
        &sorts(&originals.symbols),
        &vec![zero; originals.symbols.len()],
        1 << 20,
        &|_| true,
        &control,
    )
    .expect("a model");
    let number = |value: &RealEvalValue| match value {
        RealEvalValue::Real(value) => {
            Rational::from((value.numerator().clone(), value.denominator().clone()))
        }
        _ => panic!("a real value"),
    };
    // Symbols are numbered in the order the assertions first mention them.
    let named = |name: &str| {
        let id = originals
            .symbols
            .iter()
            .position(|symbol| symbol.name == name)
            .unwrap();
        number(&found[id])
    };
    let (x6, x1, x5) = (named("x6"), named("x1"), named("x5"));
    assert!(x5 >= 0 && x6 > x5 && x1 > 1 && x1 < x6, "{x6} {x1} {x5}");
    assert!(x6.clone().pow(3) < (x1.clone().pow(4) - 1u32), "{x6} {x1}");
}

#[test]
fn the_search_gives_up_on_an_empty_region_and_past_its_symbol_cap() {
    let control = CheckControl::new(&CheckLimits::default());
    let empty = originals("(declare-fun x () Real)(assert (< (* x x) (- 1.0)))");
    let zero = RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
    assert!(search(
        &empty.nodes,
        &empty.roots,
        &sorts(&empty.symbols),
        std::slice::from_ref(&zero),
        1 << 20,
        &|_| true,
        &control
    )
    .is_none());
    let many: String = (0..=SEARCH_SYMBOLS)
        .map(|i| format!("(declare-fun v{i} () Real)"))
        .collect();
    // Every declared symbol is mentioned, so the originals number all of them and the cylindrical
    // passes do not run; from zero no jump moves, since each restriction of v0 * v1 > 1 is constant.
    let sum: String = (0..=SEARCH_SYMBOLS).map(|i| format!(" v{i}")).collect();
    let wide = originals(&format!(
        "{many}(assert (and (> (* v0 v1) 1.0) (> (+{sum}) (- 100.0))))"
    ));
    assert_eq!(wide.symbols.len(), SEARCH_SYMBOLS + 1);
    assert!(search(
        &wide.nodes,
        &wide.roots,
        &sorts(&wide.symbols),
        &vec![zero; wide.symbols.len()],
        1 << 20,
        &|_| true,
        &control
    )
    .is_none());
}

#[test]
fn past_its_symbol_cap_the_search_jumps_from_the_preferred_values() {
    let control = CheckControl::new(&CheckLimits::default());
    let declare = |count: usize| -> String {
        (0..count)
            .map(|i| format!("(declare-fun v{i} () Real)"))
            .collect()
    };
    let real = |value: i64| RealEvalValue::Real(RealRational::from_parts(value.into(), 1.into()));
    // Every symbol appears, in a sum that stays above its bound from either start: the originals
    // number only the symbols the assertions mention.
    let run = |count: usize, start: i64| {
        let sum: String = (0..count).map(|i| format!(" v{i}")).collect();
        let script = originals(&format!(
            "{}(assert (and (> (* v0 v1) 1.0) (> (+{sum}) (- 100.0))))",
            declare(count)
        ));
        assert_eq!(script.symbols.len(), count);
        search(
            &script.nodes,
            &script.roots,
            &sorts(&script.symbols),
            &vec![real(start); script.symbols.len()],
            1 << 20,
            &|_| true,
            &control,
        )
    };
    // No jump leaves zero, where every restriction of v0 * v1 > 1 to one symbol is constant.
    assert!(run(SEARCH_SYMBOLS + 1, 0).is_none());
    // From one, v0 jumps past the root of v0 - 1.
    let found = run(SEARCH_SYMBOLS + 1, 1).expect("a jump");
    let number = |value: &RealEvalValue| match value {
        RealEvalValue::Real(value) => {
            Rational::from((value.numerator().clone(), value.denominator().clone()))
        }
        _ => panic!("a real value"),
    };
    assert!(number(&found[0]) * number(&found[1]) > 1, "{found:?}");
}

#[test]
fn a_linear_restriction_samples_its_exact_root() {
    // 3x - 1: the root 1/3 is no dyadic halving's end.
    let samples = cell_samples(&[q(-1, 1), q(3, 1)], 1 << 20).unwrap();
    assert!(samples.contains(&q(1, 3)), "{samples:?}");
    assert!(samples.iter().any(|s| *s < q(1, 3)) && samples.iter().any(|s| *s > q(1, 3)));
}

#[test]
fn the_jump_scores_conjuncts_so_one_assertion_still_guides_it() {
    // One assertion of three conjuncts: from all-ones, each conjunct is fixed by its own jump,
    // where scoring whole assertions would see no move improve on one false assertion.
    let control = CheckControl::new(&CheckLimits::default());
    let declarations: String = (0..=SEARCH_SYMBOLS)
        .map(|i| format!("(declare-fun v{i} () Real)"))
        .collect();
    let sum: String = (0..=SEARCH_SYMBOLS).map(|i| format!(" v{i}")).collect();
    let script = originals(&format!(
        "{declarations}(assert (and (> (* v0 v1) 3.0) (< (* v2 v3) (- 2.0)) (= (* 3.0 v4) 1.0) \
         (> (+{sum}) (- 100.0))))"
    ));
    // Past the symbol cap, so only the jump runs.
    assert_eq!(script.symbols.len(), SEARCH_SYMBOLS + 1);
    let one = RealEvalValue::Real(RealRational::from_parts(1.into(), 1.into()));
    let found = search(
        &script.nodes,
        &script.roots,
        &sorts(&script.symbols),
        &vec![one; script.symbols.len()],
        1 << 20,
        &|_| true,
        &control,
    )
    .expect("a jump");
    let number = |value: &RealEvalValue| match value {
        RealEvalValue::Real(value) => {
            Rational::from((value.numerator().clone(), value.denominator().clone()))
        }
        _ => panic!("a real value"),
    };
    let v: Vec<Rational> = found.iter().map(number).collect();
    assert!(Rational::from(&v[0] * &v[1]) > 3, "{v:?}");
    assert!(Rational::from(&v[2] * &v[3]) < -2, "{v:?}");
    assert_eq!(v[4], q(1, 3), "{v:?}");
}

#[test]
fn repeated_jump_moves_keep_the_first_tie_winning_exact_witness() {
    let original = originals(
        "(declare-const x Real)(declare-const y Real)\
         (assert (or (> x 0.0) (> y 0.0)))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let sorts = sorts(&original.symbols);
    let zero = RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
    let one = RealEvalValue::Real(RealRational::from_parts(1.into(), 1.into()));
    let preferred = vec![zero.clone(); sorts.len()];
    let mut space = jump_space(&original, &sorts, &preferred, &control);
    space.comparisons = (0..8)
        .flat_map(|_| space.comparisons.iter().cloned())
        .collect();
    let accept = |values: &[RealEvalValue]| accepts_jump(&original, values, &control);
    let child = control.within_work(1);
    assert!(jump(&space, &accept, &child).is_none());
    assert!(control.poll().is_ok());
    let found = jump(&space, &accept, &control).expect("an exact point");
    let x = original
        .symbols
        .iter()
        .position(|symbol| symbol.name == "x")
        .unwrap();
    let y = original
        .symbols
        .iter()
        .position(|symbol| symbol.name == "y")
        .unwrap();
    assert_eq!(found[x], one);
    assert_eq!(found[y], zero);
    assert!(accept(&found));
}

#[test]
fn jump_moves_are_reassessed_after_an_intermediate_coordinate_changes() {
    let original = originals(
        "(declare-const x Real)(declare-const y Real)\
         (assert (and (> y 0.0) (or (> y 0.0) (> x 0.0)) (> (* x y) 0.0)))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let sorts = sorts(&original.symbols);
    let zero = RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
    let one = RealEvalValue::Real(RealRational::from_parts(1.into(), 1.into()));
    let preferred = vec![zero; sorts.len()];
    let space = jump_space(&original, &sorts, &preferred, &control);
    let accept = |values: &[RealEvalValue]| accepts_jump(&original, values, &control);
    let found = jump(&space, &accept, &control).expect("successive coordinate moves");
    assert_eq!(found, vec![one; sorts.len()]);
    assert!(accept(&found));
}

#[test]
fn duplicate_jump_moves_still_spend_the_original_assessment_allowance() {
    let original = originals("(declare-const x Real)(assert (> x 0.0))");
    let control = CheckControl::new(&CheckLimits::default());
    let sorts = sorts(&original.symbols);
    let preferred = vec![RealEvalValue::Real(RealRational::from_parts(
        0.into(),
        1.into(),
    ))];
    let mut space = jump_space(&original, &sorts, &preferred, &control);
    space.comparisons = vec![space.comparisons[0].clone(); SEARCH_STEPS];
    let accepted = std::cell::Cell::new(0);
    assert!(jump(
        &space,
        &|_| {
            accepted.set(accepted.get() + 1);
            true
        },
        &control
    )
    .is_none());
    assert_eq!(
        accepted.get(),
        0,
        "the limit precedes committing the first SAT move"
    );
    assert!(control.poll().is_ok());
}

#[test]
fn incremental_trials_match_full_values_and_restore_shared_numeric_and_boolean_nodes() {
    let node = |kind, sort, args: &[u32]| RealNode {
        kind,
        sort,
        args: args.into(),
        constant: None,
    };
    let real = |n: i64, d: i64| RealEvalValue::Real(RealRational::from_parts(n.into(), d.into()));
    let mut nodes = vec![
        node(K::Variable(0), RealSort::Real, &[]),
        node(K::Variable(0), RealSort::Real, &[]),
        node(K::Variable(1), RealSort::Real, &[]),
        node(K::Variable(2), RealSort::Boolean, &[]),
        node(K::RealNumeral, RealSort::Real, &[]),
        node(K::Mul, RealSort::Real, &[0, 1]),
        node(K::Add, RealSort::Real, &[0, 1, 4]),
        node(K::Div, RealSort::Real, &[6, 2]),
        node(K::Itte, RealSort::Real, &[3, 7, 5]),
        node(K::GreaterThan, RealSort::Boolean, &[8, 4]),
        node(K::Not, RealSort::Boolean, &[3]),
        node(K::Or, RealSort::Boolean, &[3, 9]),
        node(K::And, RealSort::Boolean, &[10, 9]),
        node(K::UnaryMinus, RealSort::Real, &[1]),
        node(K::Mul, RealSort::Real, &[6, 13]),
        node(K::Equal, RealSort::Boolean, &[14, 14]),
        node(K::Power, RealSort::Real, &[0, 4]),
        node(K::GreaterThan, RealSort::Boolean, &[16, 4]),
        node(K::Or, RealSort::Boolean, &[3, 17]),
    ];
    nodes[4].constant = Some(RealRational::from_parts(2.into(), 1.into()));
    let control = CheckControl::new(&CheckLimits::default());
    let fresh = vec![false; nodes.len()];
    let mut assignment = vec![real(1, 1), real(1, 1), RealEvalValue::Boolean(false)];
    let full = |assignment: &[RealEvalValue]| {
        values(&nodes, &[], &fresh, &Default::default(), assignment, 8)
    };
    let mut base = full(&assignment);
    let mut trials = TrialValues::new(&nodes, assignment.len(), &base, &control).unwrap();
    for (symbol, value) in [
        (0, real(16, 1)),
        (1, real(0, 1)),
        (2, RealEvalValue::Boolean(true)),
        (0, real(1, 3)),
    ] {
        let previous = std::mem::replace(&mut assignment[symbol], value);
        let expected = full(&assignment);
        let observed = trials
            .trial(symbol, &assignment, 8, &control, |values| values.to_vec())
            .unwrap();
        assert_eq!(observed, expected);
        assert_eq!(
            trials.working, base,
            "a trial rolls back every affected node"
        );
        assignment[symbol] = previous;
    }
    assignment[2] = RealEvalValue::Boolean(true);
    base = full(&assignment);
    trials.commit(2, &base, &control).unwrap();
    assert_eq!(trials.working, base);
    assignment[1] = real(0, 1);
    let observed = trials
        .trial(1, &assignment, 8, &control, |values| values.to_vec())
        .unwrap();
    assert_eq!(observed, full(&assignment));
    assert!(observed[7].is_none(), "division by zero stays unknown");
    assert_eq!(
        observed[18],
        Some(Value::Truth(true)),
        "a decisive Boolean survives an unknown child"
    );
    assert_eq!(trials.working, base);
}

#[test]
fn stopped_incremental_trials_and_commits_restore_the_base_and_leave_parent_usable() {
    let mut nodes = vec![RealNode {
        kind: K::Variable(0),
        sort: RealSort::Real,
        args: Box::new([]),
        constant: None,
    }];
    for id in 1..600 {
        nodes.push(RealNode {
            kind: K::UnaryMinus,
            sort: RealSort::Real,
            args: vec![id - 1].into(),
            constant: None,
        });
    }
    let control = CheckControl::new(&CheckLimits::default());
    let fresh = vec![false; nodes.len()];
    let initial = [RealEvalValue::Real(RealRational::from_parts(
        1.into(),
        1.into(),
    ))];
    let changed = [RealEvalValue::Real(RealRational::from_parts(
        2.into(),
        1.into(),
    ))];
    let base = values(&nodes, &[], &fresh, &Default::default(), &initial, 64);
    let expected = values(&nodes, &[], &fresh, &Default::default(), &changed, 64);
    let mut trials = TrialValues::new(&nodes, 1, &base, &control).unwrap();
    trials.affected(0, &control).unwrap();
    assert!(trials
        .trial(0, &changed, 64, &control.within_work(1), |_| ())
        .is_none());
    assert_eq!(trials.working, base);
    assert!(control.poll().is_ok());
    assert!(trials
        .commit(0, &expected, &control.within_work(1))
        .is_none());
    assert_eq!(trials.working, base);
    assert!(control.poll().is_ok());
    let observed = trials
        .trial(0, &changed, 64, &control, |values| values.to_vec())
        .unwrap();
    assert_eq!(observed, expected);
    trials.commit(0, &expected, &control).unwrap();
    assert_eq!(trials.working, expected);
}

#[test]
fn incremental_dependency_preparation_refuses_invalid_graphs_and_symbol_references() {
    let control = CheckControl::new(&CheckLimits::default());
    let forward = [RealNode {
        kind: K::UnaryMinus,
        sort: RealSort::Real,
        args: vec![0].into(),
        constant: None,
    }];
    assert!(TrialValues::new(&forward, 1, &[None], &control).is_none());
    let foreign = [RealNode {
        kind: K::Variable(1),
        sort: RealSort::Real,
        args: Box::new([]),
        constant: None,
    }];
    assert!(TrialValues::new(&foreign, 1, &[None], &control).is_none());
}

#[test]
fn clauses_open_nested_conjunctions_only() {
    let script = originals(
        "(declare-fun x () Real)(declare-fun p () Bool)\
         (assert (and (> x 0.0) (and p (< x 2.0))))(assert (or p (> x 5.0)))",
    );
    let kinds: Vec<K> = clauses(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
    .into_iter()
    .map(|id| script.nodes[id].kind)
    .collect();
    assert_eq!(
        kinds,
        [K::GreaterThan, K::Variable(1), K::LessThan, K::Or],
        "{kinds:?}"
    );
}

#[test]
fn polynomial_rebuild_observes_interior_cancellation() {
    let script = originals("(declare-const x Real)(assert (and (= (* x x) 2.0) (> x 0.0)))");
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        polynomials(&script.nodes, &control).unwrap().len(),
        script.nodes.len()
    );
    let (control, token) = super::super::tests::cancel_after_polls(2);
    assert!(polynomials(&script.nodes, &control).is_none());
    assert!(token.is_cancelled());
}

#[test]
fn conjunction_rebuild_observes_interior_cancellation() {
    let script = originals("(declare-const x Real)(assert (and (= (* x x) 2.0) (> x 0.0)))");
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        clauses(&script.nodes, &script.roots, &control)
            .unwrap()
            .len(),
        2
    );
    let (control, token) = super::super::tests::cancel_after_polls(2);
    assert!(clauses(&script.nodes, &script.roots, &control).is_none());
    assert!(token.is_cancelled());
}
