use super::super::real_eval::RealRational;
use super::*;
use crate::query::CheckLimits;

use RealNodeKind as K;

/// The rational size bound the corpus limits give the nonlinear lanes.
const BITS: usize = 1_048_576;

#[derive(Default)]
struct Graph {
    nodes: Vec<RealNode>,
    roots: Vec<RealRoot>,
    symbols: Vec<RealSymbol>,
}

impl Graph {
    fn push(&mut self, kind: RealNodeKind, sort: RealSort, args: &[u32]) -> u32 {
        self.nodes.push(RealNode {
            kind,
            sort,
            args: args.into(),
            constant: None,
        });
        u32::try_from(self.nodes.len() - 1).unwrap()
    }

    fn symbol(&mut self, name: &str) -> u32 {
        self.symbols.push(RealSymbol {
            name: name.into(),
            result_sort: RealSort::Int,
            argument_sorts: Box::new([]),
        });
        let symbol = u32::try_from(self.symbols.len() - 1).unwrap();
        self.push(K::Variable(symbol), RealSort::Int, &[])
    }

    fn int(&mut self, value: i32) -> u32 {
        self.nodes.push(RealNode {
            kind: K::IntNumeral,
            sort: RealSort::Int,
            args: Box::new([]),
            constant: Some(RealRational::from_parts(value.into(), 1.into())),
        });
        u32::try_from(self.nodes.len() - 1).unwrap()
    }

    fn real_symbol(&mut self, name: &str) -> u32 {
        self.symbols.push(RealSymbol {
            name: name.into(),
            result_sort: RealSort::Real,
            argument_sorts: Box::new([]),
        });
        let symbol = u32::try_from(self.symbols.len() - 1).unwrap();
        self.push(K::Variable(symbol), RealSort::Real, &[])
    }

    fn real(&mut self, numerator: i32, denominator: i32) -> u32 {
        self.nodes.push(RealNode {
            kind: K::RealNumeral,
            sort: RealSort::Real,
            args: Box::new([]),
            constant: Some(RealRational::from_parts(
                numerator.into(),
                denominator.into(),
            )),
        });
        u32::try_from(self.nodes.len() - 1).unwrap()
    }

    fn apply(&mut self, kind: RealNodeKind, args: &[u32]) -> u32 {
        self.push(kind, RealSort::Real, args)
    }

    fn mul(&mut self, a: u32, b: u32) -> u32 {
        self.push(K::Mul, RealSort::Int, &[a, b])
    }

    fn assert_equal(&mut self, a: u32, b: u32) {
        let node = self.push(K::Equal, RealSort::Boolean, &[a, b]);
        self.roots.push(RealRoot {
            node,
            position: self.roots.len(),
        });
    }

    fn view(&self) -> RealGraph<'_> {
        RealGraph {
            nodes: &self.nodes,
            roots: &self.roots,
            symbols: &self.symbols,
        }
    }
}

fn bind(original: &Graph, relaxed: &Graph) -> Result<(), RelaxationRefusal> {
    check_relaxation(
        &original.view(),
        &relaxed.view(),
        1_000,
        BITS,
        &CheckControl::new(&CheckLimits::default()),
    )
}

/// `(= (* x y) 6)` and `(= (* x z) 7)` over Int symbols `x`, `y`, `z`.
fn two_products() -> Graph {
    let mut original = Graph::default();
    let (x, y, z) = (
        original.symbol("x"),
        original.symbol("y"),
        original.symbol("z"),
    );
    let (xy, xz) = (original.mul(x, y), original.mul(x, z));
    let (six, seven) = (original.int(6), original.int(7));
    original.assert_equal(xy, six);
    original.assert_equal(xz, seven);
    original
}

#[test]
fn fresh_variables_in_place_of_products_are_bound() {
    let mut relaxed = Graph::default();
    let (t0, t1) = (relaxed.symbol("t0"), relaxed.symbol("t1"));
    let (six, seven) = (relaxed.int(6), relaxed.int(7));
    relaxed.assert_equal(t0, six);
    relaxed.assert_equal(t1, seven);
    assert_eq!(bind(&two_products(), &relaxed), Ok(()));
}

#[test]
fn equal_products_may_share_one_fresh_variable() {
    let mut original = Graph::default();
    let (x, y) = (original.symbol("x"), original.symbol("y"));
    let (first, second) = (original.mul(x, y), original.mul(x, y));
    original.assert_equal(first, second);
    let mut relaxed = Graph::default();
    let t = relaxed.symbol("t");
    relaxed.assert_equal(t, t);
    assert_eq!(bind(&original, &relaxed), Ok(()));
}

#[test]
fn a_fresh_variable_shared_by_different_products_is_refused() {
    let mut relaxed = Graph::default();
    let t = relaxed.symbol("t");
    let (six, seven) = (relaxed.int(6), relaxed.int(7));
    relaxed.assert_equal(t, six);
    relaxed.assert_equal(t, seven);
    assert!(matches!(
        bind(&two_products(), &relaxed),
        Err(RelaxationRefusal::SharedFresh { .. })
    ));
}

#[test]
fn products_over_different_compound_children_never_share_a_fresh_variable() {
    let mut original = Graph::default();
    let (x, y) = (original.symbol("x"), original.symbol("y"));
    let (one, two) = (original.int(1), original.int(2));
    let first_sum = original.push(K::Add, RealSort::Int, &[x, one]);
    let second_sum = original.push(K::Add, RealSort::Int, &[x, two]);
    let (first, second) = (original.mul(first_sum, y), original.mul(second_sum, y));
    let (six, eight) = (original.int(6), original.int(8));
    original.assert_equal(first, six);
    original.assert_equal(second, eight);
    let mut relaxed = Graph::default();
    let t = relaxed.symbol("t");
    let (six, eight) = (relaxed.int(6), relaxed.int(8));
    relaxed.assert_equal(t, six);
    relaxed.assert_equal(t, eight);
    assert!(matches!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::SharedFresh { .. })
    ));
}

#[test]
fn a_fresh_variable_that_is_an_original_symbol_is_refused() {
    let mut original = Graph::default();
    let (x, y) = (original.symbol("x"), original.symbol("y"));
    let xy = original.mul(x, y);
    original.assert_equal(xy, x);
    let mut relaxed = Graph::default();
    let v = relaxed.symbol("v");
    relaxed.assert_equal(v, v);
    assert_eq!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::FreshOriginalSymbol { symbol: 0 })
    );
}

#[test]
fn an_extra_or_missing_root_is_refused() {
    let mut relaxed = Graph::default();
    let (t0, t1) = (relaxed.symbol("t0"), relaxed.symbol("t1"));
    let (six, seven) = (relaxed.int(6), relaxed.int(7));
    relaxed.assert_equal(t0, six);
    relaxed.assert_equal(t1, seven);
    relaxed.assert_equal(t0, t1);
    assert_eq!(
        bind(&two_products(), &relaxed),
        Err(RelaxationRefusal::RootCount {
            original: 2,
            relaxed: 3
        })
    );
    relaxed.roots.truncate(1);
    assert!(matches!(
        bind(&two_products(), &relaxed),
        Err(RelaxationRefusal::RootCount { .. })
    ));
}

#[test]
fn two_original_symbols_on_one_relaxed_symbol_are_refused() {
    let mut original = Graph::default();
    let (x, y) = (original.symbol("x"), original.symbol("y"));
    original.assert_equal(x, y);
    let mut relaxed = Graph::default();
    let v = relaxed.symbol("v");
    relaxed.assert_equal(v, v);
    assert!(matches!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::SymbolMap { .. })
    ));
}

#[test]
fn changed_constants_and_replaced_linear_nodes_are_refused() {
    let mut relaxed = Graph::default();
    let (t0, t1) = (relaxed.symbol("t0"), relaxed.symbol("t1"));
    let (five, seven) = (relaxed.int(5), relaxed.int(7));
    relaxed.assert_equal(t0, five);
    relaxed.assert_equal(t1, seven);
    assert!(matches!(
        bind(&two_products(), &relaxed),
        Err(RelaxationRefusal::Mismatch { .. })
    ));

    let mut original = Graph::default();
    let (x, y) = (original.symbol("x"), original.symbol("y"));
    let sum = original.push(K::Add, RealSort::Int, &[x, y]);
    let zero = original.int(0);
    original.assert_equal(sum, zero);
    let mut relaxed = Graph::default();
    let t = relaxed.symbol("t");
    let zero = relaxed.int(0);
    relaxed.assert_equal(t, zero);
    assert!(matches!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
}

#[test]
fn function_applications_are_refused_on_either_side() {
    let mut original = Graph::default();
    let x = original.symbol("x");
    let applied = original.push(K::Function(0), RealSort::Int, &[x]);
    let zero = original.int(0);
    original.assert_equal(applied, zero);
    let mut relaxed = Graph::default();
    let v = relaxed.symbol("v");
    let applied = relaxed.push(K::Function(0), RealSort::Int, &[v]);
    let zero = relaxed.int(0);
    relaxed.assert_equal(applied, zero);
    assert!(matches!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
}

#[test]
fn a_fresh_variable_of_another_sort_is_refused() {
    let mut relaxed = Graph::default();
    let (t0, t1) = (relaxed.symbol("t0"), relaxed.symbol("t1"));
    relaxed.symbols[0].result_sort = RealSort::Real;
    let (six, seven) = (relaxed.int(6), relaxed.int(7));
    relaxed.assert_equal(t0, six);
    relaxed.assert_equal(t1, seven);
    assert!(matches!(
        bind(&two_products(), &relaxed),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
}

#[test]
fn the_walk_stops_at_its_bound_and_on_the_stop_control() {
    let mut relaxed = Graph::default();
    let (t0, t1) = (relaxed.symbol("t0"), relaxed.symbol("t1"));
    let (six, seven) = (relaxed.int(6), relaxed.int(7));
    relaxed.assert_equal(t0, six);
    relaxed.assert_equal(t1, seven);
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        check_relaxation(&two_products().view(), &relaxed.view(), 2, BITS, &control),
        Err(RelaxationRefusal::Bound(2))
    );
    let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
    assert!(matches!(
        check_relaxation(
            &two_products().view(),
            &relaxed.view(),
            1_000,
            BITS,
            &control
        ),
        Err(RelaxationRefusal::Stopped(_))
    ));
}

fn bind_within(original: &Graph, relaxed: &Graph, bits: usize) -> Result<(), RelaxationRefusal> {
    check_relaxation(
        &original.view(),
        &relaxed.view(),
        1_000,
        bits,
        &CheckControl::new(&CheckLimits::default()),
    )
}

/// `(= x c)` over a Real symbol, with `c` built by `constant`.
fn equal_to_constant(constant: impl Fn(&mut Graph) -> u32) -> Graph {
    let mut graph = Graph::default();
    let x = graph.real_symbol("x");
    let c = constant(&mut graph);
    graph.assert_equal(x, c);
    graph
}

#[test]
fn a_real_constant_binds_its_printed_value() {
    // (* (- 1.0) (/ 3.0 2.0)) against (- (/ 3.0 2.0)), and 0.1 against (/ 1.0 10.0).
    let original = equal_to_constant(|g| {
        let one = g.real(1, 1);
        let minus_one = g.apply(K::UnaryMinus, &[one]);
        let (three, two) = (g.real(3, 1), g.real(2, 1));
        let half = g.apply(K::Div, &[three, two]);
        g.apply(K::Mul, &[minus_one, half])
    });
    let relaxed = equal_to_constant(|g| {
        let (three, two) = (g.real(3, 1), g.real(2, 1));
        let half = g.apply(K::Div, &[three, two]);
        g.apply(K::UnaryMinus, &[half])
    });
    assert_eq!(bind(&original, &relaxed), Ok(()));
    let tenth = equal_to_constant(|g| g.real(1, 10));
    let printed = equal_to_constant(|g| {
        let (one, ten) = (g.real(1, 1), g.real(10, 1));
        g.apply(K::Div, &[one, ten])
    });
    assert_eq!(bind(&tenth, &printed), Ok(()));
}

#[test]
fn a_real_constant_of_another_value_or_a_folded_term_is_refused() {
    // (/ 1 3) printed as 0.5.
    let third = equal_to_constant(|g| {
        let (one, three) = (g.real(1, 1), g.real(3, 1));
        g.apply(K::Div, &[one, three])
    });
    let half = equal_to_constant(|g| g.real(1, 2));
    assert!(matches!(
        bind(&third, &half),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
    // (* x y) printed as the numeral 5.0.
    let mut product = Graph::default();
    let (x, y) = (product.real_symbol("x"), product.real_symbol("y"));
    let xy = product.apply(K::Mul, &[x, y]);
    let six = product.real(6, 1);
    product.assert_equal(xy, six);
    let mut folded = Graph::default();
    let (five, six) = (folded.real(5, 1), folded.real(6, 1));
    folded.assert_equal(five, six);
    assert!(matches!(
        bind(&product, &folded),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
}

#[test]
fn a_constant_through_a_zero_divisor_or_past_the_bits_has_no_value() {
    // (/ 1.0 0.0) printed as 0.0.
    let free = equal_to_constant(|g| {
        let (one, zero) = (g.real(1, 1), g.real(0, 1));
        g.apply(K::Div, &[one, zero])
    });
    let zero = equal_to_constant(|g| g.real(0, 1));
    assert!(matches!(
        bind(&free, &zero),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
    // 2/4 is not a reduced numeral.
    let unreduced = equal_to_constant(|g| g.real(2, 4));
    let half = equal_to_constant(|g| g.real(1, 2));
    assert!(matches!(
        bind(&unreduced, &half),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
    // (* 16.0 16.0) needs nine bits.
    let square = equal_to_constant(|g| {
        let sixteen = g.real(16, 1);
        g.apply(K::Mul, &[sixteen, sixteen])
    });
    let value = equal_to_constant(|g| g.real(256, 1));
    assert_eq!(bind_within(&square, &value, 9), Ok(()));
    assert!(matches!(
        bind_within(&square, &value, 8),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
}

#[test]
fn a_division_by_a_constant_zero_never_binds() {
    // (/ x 0.0) against the identical relaxed (/ x 0.0).
    let quotient = || {
        equal_to_constant(|g| {
            let y = g.real_symbol("y");
            let zero = g.real(0, 1);
            g.apply(K::Div, &[y, zero])
        })
    };
    assert!(matches!(
        bind(&quotient(), &quotient()),
        Err(RelaxationRefusal::Mismatch { .. })
    ));
}

/// A constant built by its closure, and the value one product scaled by it equals.
type Scale<'a> = (&'a dyn Fn(&mut Graph) -> u32, i32);

/// `(= (* x y c) v)` for each `(c, v)`; the relaxed graph shares one fresh `t`.
fn scaled_products(scales: &[Scale<'_>]) -> (Graph, Graph) {
    let mut original = Graph::default();
    let (x, y) = (original.real_symbol("x"), original.real_symbol("y"));
    let mut relaxed = Graph::default();
    let t = relaxed.real_symbol("t");
    for (scale, value) in scales {
        let c = scale(&mut original);
        let product = original.apply(K::Mul, &[x, y, c]);
        let v = original.real(*value, 1);
        original.assert_equal(product, v);
        let v = relaxed.real(*value, 1);
        relaxed.assert_equal(t, v);
    }
    (original, relaxed)
}

#[test]
fn constants_of_one_value_share_a_class_and_n_ary_subtraction_folds_left() {
    // (* x y 2.0) and (* x y (+ 1.0 1.0)) may share one fresh variable.
    let two = |g: &mut Graph| g.real(2, 1);
    let one_plus_one = |g: &mut Graph| {
        let one = g.real(1, 1);
        g.apply(K::Add, &[one, one])
    };
    let (original, relaxed) = scaled_products(&[(&two, 6), (&one_plus_one, 6)]);
    assert_eq!(bind(&original, &relaxed), Ok(()));
    // (* x y 2.0) and (* x y 3.0) may not.
    let three = |g: &mut Graph| g.real(3, 1);
    let (original, relaxed) = scaled_products(&[(&two, 6), (&three, 6)]);
    assert!(matches!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::SharedFresh { .. })
    ));
    // (- 6.0 2.0 1.0) is 3: it shares with 3.0 and never with 5.0 (the right fold's value).
    let difference = |g: &mut Graph| {
        let (six, two, one) = (g.real(6, 1), g.real(2, 1), g.real(1, 1));
        g.apply(K::Sub, &[six, two, one])
    };
    let five = |g: &mut Graph| g.real(5, 1);
    let (original, relaxed) = scaled_products(&[(&difference, 3), (&three, 4)]);
    assert_eq!(bind(&original, &relaxed), Ok(()));
    let (original, relaxed) = scaled_products(&[(&difference, 3), (&five, 5)]);
    assert!(matches!(
        bind(&original, &relaxed),
        Err(RelaxationRefusal::SharedFresh { .. })
    ));
}

#[test]
fn conversions_and_unbuilt_kinds_never_bind() {
    for kind in [K::ToReal, K::Floor, K::Power] {
        let graph = || {
            equal_to_constant(|g| {
                let y = g.real_symbol("y");
                g.apply(kind, &[y])
            })
        };
        assert!(
            matches!(
                bind(&graph(), &graph()),
                Err(RelaxationRefusal::Mismatch { .. })
            ),
            "{kind:?}"
        );
    }
}
