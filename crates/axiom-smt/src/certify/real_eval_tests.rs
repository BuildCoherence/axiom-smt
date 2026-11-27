//! Hand-written tests for the exact Real evaluator: the item two kinds at
//! their edge cases, the total division, the three failure classes, and the
//! per-decision fault cases, each one named for the decision it holds.

use super::*;
use crate::query::CheckLimits;
use std::cell::RefCell;

fn rat(text: &str) -> RealRational {
    RealRational::parse(text).unwrap_or_else(|| panic!("bad rational {text}"))
}

/// A table and model under assembly: nodes in post-order, symbols, values,
/// symbol values, function interpretations, exceptional operators.
#[derive(Default)]
struct T {
    nodes: RefCell<Vec<RealNode>>,
    symbols: RefCell<Vec<RealSymbol>>,
    values: RefCell<Vec<RealEvalValue>>,
    symbol_values: RefCell<Vec<Option<u32>>>,
    interpretations: RefCell<Vec<Option<RealFunctionInterpretation>>>,
    exceptional: RefCell<Vec<RealExceptionalInterpretation>>,
}

impl T {
    fn value(&self, value: RealEvalValue) -> u32 {
        self.values.borrow_mut().push(value);
        (self.values.borrow().len() - 1) as u32
    }

    fn rval(&self, text: &str) -> u32 {
        self.value(RealEvalValue::Real(rat(text)))
    }

    fn bval(&self, truth: bool) -> u32 {
        self.value(RealEvalValue::Boolean(truth))
    }

    fn mval(&self, sort: u32, index: u32) -> u32 {
        self.value(RealEvalValue::Member(RealMemberId {
            sort: RealSortId(sort),
            index,
        }))
    }

    /// A constant symbol (no argument sorts) with its value index.
    fn const_sym(&self, sort: RealSort, value: Option<u32>) -> u32 {
        let id = self.symbols.borrow().len() as u32;
        self.symbols.borrow_mut().push(RealSymbol {
            name: format!("s{id}"),
            result_sort: sort,
            argument_sorts: Box::new([]),
        });
        self.symbol_values.borrow_mut().push(value);
        self.interpretations.borrow_mut().push(None);
        id
    }

    /// A function symbol with argument sorts and no value.
    fn func_sym(&self, argument_sorts: &[RealSort], result_sort: RealSort) -> u32 {
        let id = self.symbols.borrow().len() as u32;
        self.symbols.borrow_mut().push(RealSymbol {
            name: format!("f{id}"),
            result_sort,
            argument_sorts: Box::from(argument_sorts),
        });
        self.symbol_values.borrow_mut().push(None);
        self.interpretations.borrow_mut().push(None);
        id
    }

    fn interpret(&self, id: u32, rows: &[(Vec<u32>, u32)], default: u32) {
        self.interpretations.borrow_mut()[table_index(id)] = Some(RealFunctionInterpretation {
            rows: rows
                .iter()
                .map(|(arguments, result)| RealFunctionRow {
                    arguments: arguments.clone().into_boxed_slice(),
                    result: *result,
                })
                .collect(),
            default,
        });
    }

    /// The total division: numerator value to result rows, plus default.
    fn zero_div(&self, rows: &[(u32, u32)], default: u32) {
        self.exceptional
            .borrow_mut()
            .push(RealExceptionalInterpretation {
                operator: RealExceptionalOperator::Division,
                rows: rows
                    .iter()
                    .map(|(numerator, result)| RealFunctionRow {
                        arguments: Box::new([*numerator]),
                        result: *result,
                    })
                    .collect(),
                default,
            });
    }

    fn node(
        &self,
        kind: RealNodeKind,
        arguments: &[u32],
        sort: RealSort,
        constant: Option<RealRational>,
    ) -> u32 {
        self.nodes.borrow_mut().push(RealNode {
            kind,
            sort,
            args: Box::from(arguments),
            constant,
        });
        (self.nodes.borrow().len() - 1) as u32
    }

    fn var(&self, symbol: u32) -> u32 {
        let sort = self.symbols.borrow()[table_index(symbol)].result_sort;
        self.node(RealNodeKind::Variable(symbol), &[], sort, None)
    }

    fn num(&self, text: &str) -> u32 {
        self.node(
            RealNodeKind::RealNumeral,
            &[],
            RealSort::Real,
            Some(rat(text)),
        )
    }

    fn un(&self, kind: RealNodeKind, argument: u32, sort: RealSort) -> u32 {
        self.node(kind, &[argument], sort, None)
    }

    fn bin(&self, kind: RealNodeKind, left: u32, right: u32, sort: RealSort) -> u32 {
        self.node(kind, &[left, right], sort, None)
    }

    fn nary(&self, kind: RealNodeKind, arguments: &[u32], sort: RealSort) -> u32 {
        self.node(kind, arguments, sort, None)
    }

    fn app(&self, symbol: u32, arguments: &[u32]) -> u32 {
        let sort = self.symbols.borrow()[table_index(symbol)].result_sort;
        self.node(RealNodeKind::Function(symbol), arguments, sort, None)
    }

    fn eval(&self, assertions: &[u32], assumptions: &[u32]) -> RealEvaluation {
        let roots = RealRoots {
            assertions: assertions
                .iter()
                .enumerate()
                .map(|(position, node)| RealRoot {
                    node: *node,
                    position,
                })
                .collect(),
            assumptions: assumptions
                .iter()
                .enumerate()
                .map(|(position, node)| RealRoot {
                    node: *node,
                    position,
                })
                .collect(),
        };
        let model = RealModel {
            symbols: self.symbols.borrow().clone().into_boxed_slice(),
            values: self.values.borrow().clone().into_boxed_slice(),
            symbol_values: self.symbol_values.borrow().clone().into_boxed_slice(),
            interpretations: self.interpretations.borrow().clone().into_boxed_slice(),
            exceptional: self.exceptional.borrow().clone().into_boxed_slice(),
        };
        evaluate_originals(
            &self.nodes.borrow(),
            &roots,
            &model,
            &RealLimits::unbounded(),
            &CheckControl::new(&CheckLimits::default()),
        )
    }
}

fn decided(t: &T, assertions: &[u32], assumptions: &[u32]) -> RealVerdict {
    match t.eval(assertions, assumptions) {
        RealEvaluation::Decided(verdict) => verdict,
        other => panic!("expected a decision, found {other:?}"),
    }
}

fn verdict_truth(t: &T, root: u32) -> bool {
    let verdict = decided(t, &[root], &[]);
    assert_eq!(verdict.assertions.len(), 1);
    verdict.assertions[0]
}

// ------------------------------------------------------------------ exactness

#[test]
fn decimals_and_reduced_fractions_are_exact() {
    let t = T::default();
    let left = t.nary(
        RealNodeKind::Add,
        &[t.num("0.1"), t.num("0.2")],
        RealSort::Real,
    );
    let right = t.num("0.3");
    let equal = t.bin(RealNodeKind::Equal, left, right, RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "0.1 + 0.2 must equal 0.3 exactly");

    let product = t.nary(
        RealNodeKind::Mul,
        &[t.num("1/3"), t.num("3")],
        RealSort::Real,
    );
    let one = t.num("1");
    let equal = t.bin(RealNodeKind::Equal, product, one, RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "1/3 * 3 must equal 1 exactly");
}

#[test]
fn unary_minus_and_left_associative_nary_minus() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("1")));
    let y = t.const_sym(RealSort::Real, Some(t.rval("1/3")));
    let z = t.const_sym(RealSort::Real, Some(t.rval("1/6")));
    let vx = t.var(x);
    let vy = t.var(y);
    let vz = t.var(z);

    let negated = t.un(RealNodeKind::UnaryMinus, vx, RealSort::Real);
    let minus_one = t.num("-1");
    let equal = t.bin(RealNodeKind::Equal, negated, minus_one, RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "unary minus of 1 is -1");

    // Left associative: 1 - 1/3 - 1/6 = 1/2, not 1 - (1/3 - 1/6) = 5/6.
    let chain = t.nary(RealNodeKind::Sub, &[vx, vy, vz], RealSort::Real);
    let expected = t.num("1/2");
    let equal = t.bin(RealNodeKind::Equal, chain, expected, RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "n-ary minus folds left: 1 - 1/3 - 1/6 = 1/6"
    );
}

#[test]
fn nary_addition_and_multiplication() {
    let t = T::default();
    let sum = t.nary(
        RealNodeKind::Add,
        &[t.num("1/2"), t.num("1/3"), t.num("1/6")],
        RealSort::Real,
    );
    let one = t.num("1");
    let equal = t.bin(RealNodeKind::Equal, sum, one, RealSort::Boolean);
    assert!(verdict_truth(&t, equal));

    let product = t.nary(
        RealNodeKind::Mul,
        &[t.num("-2"), t.num("3/2"), t.num("1/3")],
        RealSort::Real,
    );
    let minus_one = t.num("-1");
    let equal = t.bin(RealNodeKind::Equal, product, minus_one, RealSort::Boolean);
    assert!(verdict_truth(&t, equal));
}

#[test]
fn division_is_the_exact_quotient() {
    let t = T::default();
    let quotient = t.bin(RealNodeKind::Div, t.num("6"), t.num("4"), RealSort::Real);
    let expected = t.num("3/2");
    let equal = t.bin(RealNodeKind::Equal, quotient, expected, RealSort::Boolean);
    assert!(verdict_truth(&t, equal));
}

// ------------------------------------------------------------ total division

#[test]
fn zero_divisor_reads_its_interpretation_row() {
    let t = T::default();
    let one = t.rval("1");
    let seven = t.rval("7");
    let nine = t.rval("9");
    t.zero_div(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Real, Some(one));
    let vx = t.var(x);
    let zero = t.num("0");

    let divided = t.bin(RealNodeKind::Div, vx, zero, RealSort::Real);
    let equal = t.bin(RealNodeKind::Equal, divided, t.num("7"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "(/ x 0) with x = 1 must read the row, not zero"
    );
}

#[test]
fn zero_divisor_default_when_no_row_hits() {
    let t = T::default();
    let one = t.rval("1");
    let seven = t.rval("7");
    let nine = t.rval("9");
    t.zero_div(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Real, Some(t.rval("2")));
    let vx = t.var(x);
    let zero = t.num("0");

    let divided = t.bin(RealNodeKind::Div, vx, zero, RealSort::Real);
    let equal = t.bin(RealNodeKind::Equal, divided, t.num("9"), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "the default row must be read");
}

#[test]
fn zero_divisor_keyed_by_value_not_by_term() {
    let t = T::default();
    let one = t.rval("1");
    let seven = t.rval("7");
    let nine = t.rval("9");
    t.zero_div(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Real, Some(one));
    let vx = t.var(x);
    let zero = t.num("0");
    // A second term with the same value 1: 0.5 * 2.
    let other = t.nary(
        RealNodeKind::Mul,
        &[t.num("0.5"), t.num("2")],
        RealSort::Real,
    );

    let first = t.bin(RealNodeKind::Div, vx, zero, RealSort::Real);
    let second = t.bin(RealNodeKind::Div, other, zero, RealSort::Real);
    let equal = t.bin(RealNodeKind::Equal, first, second, RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "equal numerators must read the same row, whatever the terms"
    );
    let is_seven = t.bin(RealNodeKind::Equal, second, t.num("7"), RealSort::Boolean);
    assert!(verdict_truth(&t, is_seven));
}

#[test]
fn zero_divisor_missing_interpretation_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("1")));
    let vx = t.var(x);
    let zero = t.num("0");
    let divided = t.bin(RealNodeKind::Div, vx, zero, RealSort::Real);
    let is_seven = t.bin(RealNodeKind::Equal, divided, t.num("7"), RealSort::Boolean);
    assert_eq!(
        t.eval(&[is_seven], &[]),
        RealEvaluation::Rejected(RealArtifactError::ExceptionalInterpretationMissing {
            node: divided,
            operator: RealExceptionalOperator::Division,
        })
    );
}

// ----------------------------------------------------------------- functions

#[test]
fn function_row_hit_returns_the_row_result() {
    let t = T::default();
    let half = t.rval("1/2");
    let five = t.rval("5");
    let fallback = t.rval("99");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![half], five)], fallback);
    let x = t.const_sym(RealSort::Real, Some(half));
    let applied = t.app(f, &[t.var(x)]);
    let equal = t.bin(RealNodeKind::Equal, applied, t.num("5"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "a row hit must return the row result"
    );
}

#[test]
fn function_default_when_no_row_hits() {
    let t = T::default();
    let half = t.rval("1/2");
    let five = t.rval("5");
    let fallback = t.rval("99");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![half], five)], fallback);
    let x = t.const_sym(RealSort::Real, Some(t.rval("3")));
    let vx = t.var(x);
    let applied = t.app(f, &[vx]);
    let equal = t.bin(RealNodeKind::Equal, applied, t.num("99"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "no row hit must return the default"
    );
}

#[test]
fn function_rows_keyed_by_value_one_row_for_equal_terms() {
    let t = T::default();
    let half = t.rval("1/2");
    let five = t.rval("5");
    let fallback = t.rval("99");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![half], five)], fallback);
    let x = t.const_sym(RealSort::Real, Some(half));
    let vx = t.var(x);
    // A different term with the same value 1/2: 1/4 * 2.
    let other = t.nary(
        RealNodeKind::Mul,
        &[t.num("1/4"), t.num("2")],
        RealSort::Real,
    );

    let first = t.app(f, &[vx]);
    let second = t.app(f, &[other]);
    let equal = t.bin(RealNodeKind::Equal, first, second, RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "equal arguments must read one row"
    );
    let is_five = t.bin(RealNodeKind::Equal, first, t.num("5"), RealSort::Boolean);
    assert!(verdict_truth(&t, is_five));
}

#[test]
fn nested_function_application_walks_the_rows() {
    let t = T::default();
    let two = t.rval("2");
    let three = t.rval("3");
    let four = t.rval("4");
    let fallback = t.rval("99");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![two], three), (vec![three], four)], fallback);
    let x = t.const_sym(RealSort::Real, Some(two));
    let vx = t.var(x);
    let inner = t.app(f, &[vx]);
    let outer = t.app(f, &[inner]);
    let equal = t.bin(RealNodeKind::Equal, outer, t.num("4"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "f(f(2)) = f(3) = 4 through the rows"
    );
}

#[test]
fn memo_is_per_node_not_per_kind() {
    let t = T::default();
    let one = t.rval("1");
    let two = t.rval("2");
    let five = t.rval("5");
    let seven = t.rval("7");
    let fallback = t.rval("99");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![one], five), (vec![two], seven)], fallback);
    let x = t.const_sym(RealSort::Real, Some(one));
    let y = t.const_sym(RealSort::Real, Some(two));
    let vx = t.var(x);
    let vy = t.var(y);
    let first = t.app(f, &[vx]);
    let second = t.app(f, &[vy]);
    let distinct = t.bin(RealNodeKind::Distinct, first, second, RealSort::Boolean);
    assert!(
        verdict_truth(&t, distinct),
        "the same kind applied to different values must differ"
    );
    let is_five = t.bin(RealNodeKind::Equal, first, t.num("5"), RealSort::Boolean);
    let is_seven = t.bin(RealNodeKind::Equal, second, t.num("7"), RealSort::Boolean);
    assert!(verdict_truth(&t, is_five));
    assert!(verdict_truth(&t, is_seven));
}

// ------------------------------------------------------- equality and distinct

#[test]
fn equality_over_three_arguments() {
    let t = T::default();
    let a = t.const_sym(RealSort::Real, Some(t.rval("3/2")));
    let b = t.const_sym(RealSort::Real, Some(t.rval("1.5")));
    let c = t.const_sym(RealSort::Real, Some(t.rval("3/2")));
    let d = t.const_sym(RealSort::Real, Some(t.rval("4")));
    let equal = t.nary(
        RealNodeKind::Equal,
        &[t.var(a), t.var(b), t.var(c)],
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, equal),
        "= compares all arguments, 3/2 and 1.5 are one value"
    );
    let not_equal = t.nary(
        RealNodeKind::Equal,
        &[t.var(a), t.var(b), t.var(d)],
        RealSort::Boolean,
    );
    assert!(!verdict_truth(&t, not_equal));
}

#[test]
fn equality_over_a_declared_sort() {
    let t = T::default();
    let first = t.mval(0, 1);
    let second = t.mval(0, 1);
    let other = t.mval(0, 2);
    let u = t.const_sym(RealSort::Declared(RealSortId(0)), Some(first));
    let v = t.const_sym(RealSort::Declared(RealSortId(0)), Some(second));
    let w = t.const_sym(RealSort::Declared(RealSortId(0)), Some(other));
    let equal = t.bin(RealNodeKind::Equal, t.var(u), t.var(v), RealSort::Boolean);
    assert!(verdict_truth(&t, equal));
    let not_equal = t.bin(RealNodeKind::Equal, t.var(u), t.var(w), RealSort::Boolean);
    assert!(!verdict_truth(&t, not_equal));
}

#[test]
fn distinct_three_with_two_equal_written_differently() {
    let t = T::default();
    let a = t.const_sym(RealSort::Real, Some(t.rval("1/2")));
    let b = t.const_sym(RealSort::Real, Some(t.rval("0.5")));
    let c = t.const_sym(RealSort::Real, Some(t.rval("3")));
    let d = t.const_sym(RealSort::Real, Some(t.rval("4")));
    let distinct = t.nary(
        RealNodeKind::Distinct,
        &[t.var(a), t.var(b), t.var(c)],
        RealSort::Boolean,
    );
    assert!(
        !verdict_truth(&t, distinct),
        "1/2 and 0.5 are one value, so distinct must be false"
    );
    let distinct = t.nary(
        RealNodeKind::Distinct,
        &[t.var(a), t.var(c), t.var(d)],
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, distinct),
        "different values are distinct, whatever their notation"
    );
}

#[test]
fn distinct_catches_a_non_adjacent_equal_pair() {
    let t = T::default();
    let a = t.const_sym(RealSort::Real, Some(t.rval("3")));
    let b = t.const_sym(RealSort::Real, Some(t.rval("4")));
    let c = t.const_sym(RealSort::Real, Some(t.rval("3")));
    let distinct = t.nary(
        RealNodeKind::Distinct,
        &[t.var(a), t.var(b), t.var(c)],
        RealSort::Boolean,
    );
    assert!(
        !verdict_truth(&t, distinct),
        "distinct checks every pair, not only neighbors"
    );
}

// ------------------------------------------------------------- comparisons

#[test]
fn chainable_comparison_checks_every_link() {
    let t = T::default();
    let a = t.const_sym(RealSort::Real, Some(t.rval("1")));
    let b = t.const_sym(RealSort::Real, Some(t.rval("2")));
    let c = t.const_sym(RealSort::Real, Some(t.rval("1/2")));
    let chain = t.nary(
        RealNodeKind::LessEqual,
        &[t.var(a), t.var(b), t.var(c)],
        RealSort::Boolean,
    );
    assert!(
        !verdict_truth(&t, chain),
        "1 <= 2 but 2 <= 1/2: the second link must be checked"
    );
    let c = t.const_sym(RealSort::Real, Some(t.rval("3")));
    let chain = t.nary(
        RealNodeKind::LessEqual,
        &[t.var(a), t.var(b), t.var(c)],
        RealSort::Boolean,
    );
    assert!(verdict_truth(&t, chain), "1 <= 2 <= 3");
}

#[test]
fn less_than_is_strict_and_leq_is_not() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("1/3")));
    let vx = t.var(x);
    let equal = t.var(x);
    let strict = t.bin(RealNodeKind::LessThan, vx, equal, RealSort::Boolean);
    assert!(
        !verdict_truth(&t, strict),
        "< is strict: equal operands are false"
    );
    let non_strict = t.bin(RealNodeKind::LessEqual, vx, equal, RealSort::Boolean);
    assert!(verdict_truth(&t, non_strict));
    let above = t.bin(RealNodeKind::GreaterThan, vx, equal, RealSort::Boolean);
    assert!(!verdict_truth(&t, above));
    let below = t.bin(RealNodeKind::GreaterEqual, vx, equal, RealSort::Boolean);
    assert!(verdict_truth(&t, below));
}

#[test]
fn comparisons_across_negatives_and_fractions() {
    let t = T::default();
    let a = t.num("-1/2");
    let b = t.num("1/3");
    let below = t.bin(RealNodeKind::LessThan, a, b, RealSort::Boolean);
    assert!(verdict_truth(&t, below));
    let c = t.num("-1/3");
    let above = t.bin(RealNodeKind::GreaterEqual, a, c, RealSort::Boolean);
    assert!(!verdict_truth(&t, above), "-1/2 is below -1/3");
    let below = t.bin(RealNodeKind::LessThan, a, c, RealSort::Boolean);
    assert!(verdict_truth(&t, below));
}

// ------------------------------------------------------------------ Boolean

#[test]
fn implies_folds_right_over_three_arguments() {
    let t = T::default();
    let p = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    let q = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let r = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    // (=> p q r) = p => (q => r) = false => false = true.
    // Left association would read (p => q) => r = true => false = false.
    let chain = t.nary(
        RealNodeKind::Implies,
        &[t.var(p), t.var(q), t.var(r)],
        RealSort::Boolean,
    );
    assert!(verdict_truth(&t, chain), "=> associates to the right");
}

#[test]
fn xor_of_three_arguments() {
    let t = T::default();
    let p = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let q = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    let r = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let odd = t.nary(
        RealNodeKind::Xor,
        &[t.var(p), t.var(q), t.var(r)],
        RealSort::Boolean,
    );
    assert!(
        !verdict_truth(&t, odd),
        "three arguments: odd parity is true, so xor of t f t is false"
    );
}

#[test]
fn and_or_not_over_many_arguments() {
    let t = T::default();
    let p = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let q = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    let anded = t.nary(
        RealNodeKind::And,
        &[t.var(p), t.var(q), t.var(p)],
        RealSort::Boolean,
    );
    assert!(!verdict_truth(&t, anded));
    let ored = t.nary(
        RealNodeKind::Or,
        &[t.var(p), t.var(q), t.var(q)],
        RealSort::Boolean,
    );
    assert!(verdict_truth(&t, ored));
    let negated = t.un(RealNodeKind::Not, t.var(q), RealSort::Boolean);
    assert!(verdict_truth(&t, negated));
}

// ---------------------------------------------------------------------- ite

#[test]
fn itte_of_reals_under_a_comparison() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("-1")));
    let vx = t.var(x);
    let zero = t.num("0");
    let negative = t.bin(RealNodeKind::LessThan, zero, vx, RealSort::Boolean);
    let chosen = t.num("5");
    let ited = t.nary(RealNodeKind::Itte, &[negative, vx, chosen], RealSort::Real);
    // 0 < -1 is false, so the ite takes 5, and 5 > 4.
    let four = t.num("4");
    let above = t.bin(RealNodeKind::GreaterThan, ited, four, RealSort::Boolean);
    assert!(verdict_truth(&t, above));

    let y = t.const_sym(RealSort::Real, Some(t.rval("2")));
    let vy = t.var(y);
    let negative = t.bin(RealNodeKind::LessThan, zero, vy, RealSort::Boolean);
    let ited = t.nary(RealNodeKind::Itte, &[negative, vy, chosen], RealSort::Real);
    // 0 < 2 is true, so the ite takes 2, and 2 > 4 is false.
    let above = t.bin(RealNodeKind::GreaterThan, ited, four, RealSort::Boolean);
    assert!(!verdict_truth(&t, above));
}

// --------------------------------------------------------- roots and verdict

#[test]
fn a_false_assumption_is_reported_when_every_assertion_holds() {
    let t = T::default();
    let p = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let q = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    let assertion = t.var(p);
    let assumption = t.var(q);
    let verdict = decided(&t, &[assertion], &[assumption]);
    assert_eq!(verdict.assertions, vec![true].into_boxed_slice());
    assert_eq!(verdict.assumptions, vec![false].into_boxed_slice());
    assert_eq!(
        verdict.first_false,
        Some(RealFalseRoot::Assumption { position: 0 })
    );
}

#[test]
fn the_first_false_assertion_wins_over_a_later_false_assumption() {
    let t = T::default();
    let p = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let q = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    let r = t.const_sym(RealSort::Boolean, Some(t.bval(false)));
    let first = t.var(p);
    let second = t.var(q);
    let assumption = t.var(r);
    let verdict = decided(&t, &[first, second], &[assumption]);
    assert_eq!(
        verdict.first_false,
        Some(RealFalseRoot::Assertion { position: 1 })
    );
}

#[test]
fn every_root_true_leaves_no_first_false() {
    let t = T::default();
    let p = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let q = t.const_sym(RealSort::Boolean, Some(t.bval(true)));
    let verdict = decided(&t, &[t.var(p)], &[t.var(q)]);
    assert_eq!(verdict.first_false, None);
}

// --------------------------------------------------------- artifact errors

#[test]
fn a_symbol_without_a_value_is_rejected() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, None);
    let vx = t.var(x);
    let one = t.num("1");
    let root = t.bin(RealNodeKind::Equal, vx, one, RealSort::Boolean);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::SymbolValueMissing { symbol: x })
    );
}

#[test]
fn a_value_of_the_wrong_sort_is_rejected() {
    let t = T::default();
    let u = t.const_sym(RealSort::Declared(RealSortId(0)), Some(t.mval(0, 1)));
    let x = t.const_sym(RealSort::Real, Some(t.rval("1")));
    let root = t.bin(
        RealNodeKind::LessThan,
        t.var(u),
        t.var(x),
        RealSort::Boolean,
    );
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentSort {
            node: root,
            argument: 0,
            expected: RealSort::Real,
            found: RealSort::Declared(RealSortId(0)),
        })
    );
}

#[test]
fn a_variable_node_on_a_function_symbol_is_rejected() {
    let t = T::default();
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[], t.rval("1"));
    let node = t.node(RealNodeKind::Variable(f), &[], RealSort::Real, None);
    assert_eq!(
        t.eval(&[], &[node]),
        RealEvaluation::Rejected(RealArtifactError::VariableSymbolIsFunction { node, symbol: f })
    );
}

#[test]
fn a_function_node_on_a_constant_symbol_is_rejected() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("1")));
    let argument = t.var(x);
    let node = t.node(RealNodeKind::Function(x), &[argument], RealSort::Real, None);
    assert_eq!(
        t.eval(&[], &[node]),
        RealEvaluation::Rejected(RealArtifactError::FunctionSymbolIsConstant { node, symbol: x })
    );
}

#[test]
fn an_argument_that_is_not_an_earlier_node_is_rejected() {
    let t = T::default();
    let a = t.num("1");
    // Node 1 reads node 1 itself: not an earlier node.
    let node = t.node(RealNodeKind::Add, &[a, 1], RealSort::Real, None);
    assert_eq!(
        t.eval(&[], &[node]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentNotEarlier { node, argument: 1 })
    );
}

#[test]
fn a_wrong_argument_count_is_rejected() {
    let t = T::default();
    let a = t.num("1");
    let node = t.node(RealNodeKind::LessThan, &[a], RealSort::Boolean, None);
    assert_eq!(
        t.eval(&[], &[node]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentCount {
            node,
            kind: RealNodeKind::LessThan,
            expected: 2,
            found: 1,
        })
    );
}

#[test]
fn a_non_boolean_root_is_rejected() {
    let t = T::default();
    let root = t.num("1");
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::RootNotBoolean {
            root: 0,
            node: root,
            sort: RealSort::Real,
        })
    );
}

#[test]
fn a_numeral_without_its_constant_is_rejected() {
    let t = T::default();
    let node = t.node(RealNodeKind::RealNumeral, &[], RealSort::Real, None);
    assert_eq!(
        t.eval(&[], &[node]),
        RealEvaluation::Rejected(RealArtifactError::MissingNumeral { node })
    );
}

#[test]
fn a_non_reduced_stored_rational_is_rejected() {
    let t = T::default();
    t.value(RealEvalValue::Real(RealRational::from_parts(
        Integer::from(2),
        Integer::from(4),
    )));
    let x = t.const_sym(RealSort::Real, Some(0));
    let vx = t.var(x);
    let one = t.num("1/2");
    let root = t.bin(RealNodeKind::Equal, vx, one, RealSort::Boolean);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::MalformedRational {
            site: RealValueSite::ModelValue(0),
            defect: RealRationalDefect::NonReduced,
        })
    );
}

#[test]
fn a_zero_denominator_is_rejected() {
    let t = T::default();
    t.value(RealEvalValue::Real(RealRational::from_parts(
        Integer::from(1),
        Integer::from(0),
    )));
    let x = t.const_sym(RealSort::Real, Some(0));
    let root = t.var(x);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::MalformedRational {
            site: RealValueSite::ModelValue(0),
            defect: RealRationalDefect::ZeroDenominator,
        })
    );
}

#[test]
fn a_non_canonical_zero_is_rejected() {
    let t = T::default();
    t.value(RealEvalValue::Real(RealRational::from_parts(
        Integer::from(0),
        Integer::from(5),
    )));
    let x = t.const_sym(RealSort::Real, Some(0));
    let root = t.var(x);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::MalformedRational {
            site: RealValueSite::ModelValue(0),
            defect: RealRationalDefect::NonCanonicalZero,
        })
    );
}

#[test]
fn two_rows_with_equal_arguments_and_different_results_are_rejected() {
    let t = T::default();
    let half = t.rval("1/2");
    let five = t.rval("5");
    let six = t.rval("6");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![half], five), (vec![half], six)], t.rval("9"));
    let x = t.const_sym(RealSort::Real, Some(half));
    let applied = t.app(f, &[t.var(x)]);
    assert_eq!(
        t.eval(&[], &[applied]),
        RealEvaluation::Rejected(RealArtifactError::ConflictingRow {
            symbol: f,
            row: 1,
            conflict_with: 0,
        })
    );
}

#[test]
fn two_rows_with_equal_arguments_and_equal_results_are_rejected() {
    let t = T::default();
    let half = t.rval("1/2");
    let five = t.rval("5");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![half], five), (vec![half], five)], t.rval("9"));
    let x = t.const_sym(RealSort::Real, Some(half));
    let applied = t.app(f, &[t.var(x)]);
    assert_eq!(
        t.eval(&[], &[applied]),
        RealEvaluation::Rejected(RealArtifactError::DuplicateRow {
            symbol: f,
            row: 1,
            duplicate_of: 0,
        })
    );
}

#[test]
fn a_row_with_the_wrong_arity_is_rejected() {
    let t = T::default();
    let one = t.rval("1");
    let two = t.rval("2");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![one, two], one)], one);
    let x = t.const_sym(RealSort::Real, Some(one));
    let applied = t.app(f, &[t.var(x)]);
    assert_eq!(
        t.eval(&[], &[applied]),
        RealEvaluation::Rejected(RealArtifactError::InterpretationArity {
            symbol: f,
            row: 0,
            expected: 1,
            found: 2,
        })
    );
}

#[test]
fn a_row_with_a_value_of_the_wrong_sort_is_rejected() {
    let t = T::default();
    let member = t.mval(0, 1);
    let one = t.rval("1");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![member], one)], one);
    let x = t.const_sym(RealSort::Real, Some(one));
    let applied = t.app(f, &[t.var(x)]);
    assert_eq!(
        t.eval(&[], &[applied]),
        RealEvaluation::Rejected(RealArtifactError::InterpretationArgumentSort {
            symbol: f,
            row: 0,
            slot: 0,
            expected: RealSort::Real,
            found: RealSort::Declared(RealSortId(0)),
        })
    );
}

#[test]
fn a_result_value_of_the_wrong_sort_is_rejected() {
    let t = T::default();
    let member = t.mval(0, 1);
    let one = t.rval("1");
    let f = t.func_sym(&[RealSort::Real], RealSort::Real);
    t.interpret(f, &[(vec![one], member)], member);
    let x = t.const_sym(RealSort::Real, Some(one));
    let applied = t.app(f, &[t.var(x)]);
    assert_eq!(
        t.eval(&[], &[applied]),
        RealEvaluation::Rejected(RealArtifactError::InterpretationResultSort {
            symbol: f,
            site: RealResultSite::Row(0),
            expected: RealSort::Real,
            found: RealSort::Declared(RealSortId(0)),
        })
    );
}

#[test]
fn a_constant_with_an_interpretation_is_rejected() {
    let t = T::default();
    let one = t.rval("1");
    let x = t.const_sym(RealSort::Real, Some(one));
    t.interpret(x, &[(vec![one], one)], one);
    let root = t.var(x);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::UnexpectedInterpretation { symbol: x })
    );
}

#[test]
fn a_mismatched_model_entry_count_is_rejected() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("1")));
    t.symbol_values.borrow_mut().push(None);
    let root = t.var(x);
    let nodes = t.nodes.borrow().clone();
    let model = RealModel {
        symbols: t.symbols.borrow().clone().into_boxed_slice(),
        values: t.values.borrow().clone().into_boxed_slice(),
        symbol_values: t.symbol_values.borrow().clone().into_boxed_slice(),
        interpretations: t.interpretations.borrow().clone().into_boxed_slice(),
        exceptional: Box::new([]),
    };
    assert_eq!(
        evaluate_originals(
            &nodes,
            &RealRoots {
                assertions: Box::new([RealRoot {
                    node: root,
                    position: 0
                }]),
                assumptions: Box::new([]),
            },
            &model,
            &RealLimits::unbounded(),
            &CheckControl::new(&CheckLimits::default()),
        ),
        RealEvaluation::Rejected(RealArtifactError::ModelEntryCount {
            expected_symbols: 1,
            found: 2,
        })
    );
}

// ------------------------------------------------- unsupported and precedence

#[test]
fn a_recognized_but_unbuilt_kind_is_incomplete() {
    let t = T::default();
    let a = t.num("4");
    let node = t.bin(RealNodeKind::Power, a, a, RealSort::Real);
    let other = t.num("5");
    let root = t.bin(RealNodeKind::Equal, node, other, RealSort::Boolean);
    assert_eq!(
        t.eval(&[], &[root]),
        RealEvaluation::Incomplete(RealIncomplete::NotSupported {
            node,
            kind: RealNodeKind::Power,
        })
    );
}

#[test]
fn a_malformed_node_wins_over_an_unsupported_one() {
    let t = T::default();
    let a = t.num("1");
    // Node 1 is malformed (reads itself); node 2 is unsupported.
    t.node(RealNodeKind::Add, &[a, 1], RealSort::Real, None);
    let node = t.bin(RealNodeKind::Power, a, a, RealSort::Real);
    assert_eq!(
        t.eval(&[], &[node]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentNotEarlier {
            node: 1,
            argument: 1,
        })
    );
}

// ----------------------------------------------------------------- boundary

#[test]
fn two_hundred_digit_numerators_and_denominators() {
    let t = T::default();
    let long = "3".repeat(200);
    let even_longer = "7".repeat(200);
    let a = t.num(&format!("{long}/{even_longer}"));
    let b = t.bin(
        RealNodeKind::Div,
        t.num(&long),
        t.num(&even_longer),
        RealSort::Real,
    );
    let equal = t.bin(RealNodeKind::Equal, a, b, RealSort::Boolean);
    assert!(verdict_truth(&t, equal));
}

#[test]
fn a_thirty_place_decimal_is_exact() {
    let t = T::default();
    let places = "0.".to_string() + &"0".repeat(29) + "1";
    let decimal = t.num(&places);
    let fraction = t.num(&format!("1/{}", "1".to_string() + &"0".repeat(30)));
    let equal = t.bin(RealNodeKind::Equal, decimal, fraction, RealSort::Boolean);
    assert!(verdict_truth(&t, equal));
}
