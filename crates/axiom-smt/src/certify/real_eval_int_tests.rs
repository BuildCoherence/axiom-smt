//! Hand-written tests for the exact evaluator at the Int sort: integer
//! arithmetic, Euclidean div and mod, the total zero divisors through
//! their interpretations, the mixed conversions, the three failure
//! classes at Int, and the literal-parser refusals.

use super::validate::table_lengths_fit;
use super::*;
use crate::query::CheckLimits;
use std::cell::RefCell;

fn rat(text: &str) -> RealRational {
    RealRational::parse(text).unwrap_or_else(|| panic!("bad rational {text}"))
}

fn integer(text: &str) -> Integer {
    Integer::from_str(text).unwrap_or_else(|_| panic!("bad integer {text}"))
}

/// A table and model under assembly: nodes in post-order, symbols,
/// values, symbol values, function interpretations, exceptional
/// operators.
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

    fn ival(&self, text: &str) -> u32 {
        self.value(RealEvalValue::Int(integer(text)))
    }

    fn bval(&self, truth: bool) -> u32 {
        self.value(RealEvalValue::Boolean(truth))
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

    /// The total integer division: numerator value to result rows,
    /// plus default.
    fn zero_int_div(&self, rows: &[(u32, u32)], default: u32) {
        self.exceptional
            .borrow_mut()
            .push(RealExceptionalInterpretation {
                operator: RealExceptionalOperator::IntegerDivision,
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

    /// The total integer modulus: numerator value to result rows, plus
    /// default.
    fn zero_int_mod(&self, rows: &[(u32, u32)], default: u32) {
        self.exceptional
            .borrow_mut()
            .push(RealExceptionalInterpretation {
                operator: RealExceptionalOperator::IntegerModulus,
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

    fn inum(&self, n: i32) -> u32 {
        self.node(
            RealNodeKind::IntNumeral,
            &[],
            RealSort::Int,
            Some(RealRational::from_parts(Integer::from(n), Integer::from(1))),
        )
    }

    /// A false literal node: a Boolean root that stands alone so a
    /// malformed subterm is still named by the check.
    fn num_bool(&self) -> u32 {
        self.node(
            RealNodeKind::BoolLiteral(false),
            &[],
            RealSort::Boolean,
            None,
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

// ------------------------------------------------------- integer arithmetic

#[test]
fn int_numerals_and_unary_minus() {
    let t = T::default();
    let negated = t.un(RealNodeKind::UnaryMinus, t.inum(5), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, negated, t.inum(-5), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "the integer unary minus of 5 is -5"
    );
}

#[test]
fn int_nary_addition_and_multiplication_are_exact() {
    let t = T::default();
    let sum = t.nary(
        RealNodeKind::Add,
        &[t.inum(7), t.inum(6), t.inum(-5)],
        RealSort::Int,
    );
    let equal = t.bin(RealNodeKind::Equal, sum, t.inum(8), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "7 + 6 + -5 is 8 exactly");

    let product = t.nary(
        RealNodeKind::Mul,
        &[t.inum(-2), t.inum(3), t.inum(4)],
        RealSort::Int,
    );
    let equal = t.bin(RealNodeKind::Equal, product, t.inum(-24), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "-2 * 3 * 4 is -24 exactly");
}

#[test]
fn int_nary_minus_folds_left() {
    let t = T::default();
    let chain = t.nary(
        RealNodeKind::Sub,
        &[t.inum(10), t.inum(4), t.inum(3)],
        RealSort::Int,
    );
    let equal = t.bin(RealNodeKind::Equal, chain, t.inum(3), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "10 - 4 - 3 folds left to 3, not 10 - (4 - 3)"
    );
}

#[test]
fn div_is_the_euclidean_quotient_with_positive_divisor() {
    let t = T::default();
    let divided = t.bin(RealNodeKind::IntDiv, t.inum(7), t.inum(2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(3), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(div 7 2) is 3");

    let modulus = t.bin(RealNodeKind::IntMod, t.inum(7), t.inum(2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(1), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(mod 7 2) is 1");
}

#[test]
fn div_and_mod_of_negative_by_positive() {
    // -7 = 2 * -4 + 1: the quotient is the floor, the remainder 0..|n|.
    let t = T::default();
    let divided = t.bin(RealNodeKind::IntDiv, t.inum(-7), t.inum(2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(-4), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(div -7 2) is -4");

    let modulus = t.bin(RealNodeKind::IntMod, t.inum(-7), t.inum(2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(1), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(mod -7 2) is 1, not -1");
}

#[test]
fn div_and_mod_of_positive_by_negative() {
    // 7 = -2 * -3 + 1: the quotient is the ceiling for a negative
    // divisor, the remainder 0..|n|.
    let t = T::default();
    let divided = t.bin(RealNodeKind::IntDiv, t.inum(7), t.inum(-2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(-3), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(div 7 -2) is -3, not -4");

    let modulus = t.bin(RealNodeKind::IntMod, t.inum(7), t.inum(-2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(1), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(mod 7 -2) is 1");
}

#[test]
fn div_and_mod_of_negative_by_negative() {
    // -7 = -2 * 4 + 1.
    let t = T::default();
    let divided = t.bin(RealNodeKind::IntDiv, t.inum(-7), t.inum(-2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(4), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(div -7 -2) is 4");

    let modulus = t.bin(RealNodeKind::IntMod, t.inum(-7), t.inum(-2), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(1), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(mod -7 -2) is 1");
}

#[test]
fn div_by_minus_one_negates() {
    let t = T::default();
    let divided = t.bin(
        RealNodeKind::IntDiv,
        t.inum(12345),
        t.inum(-1),
        RealSort::Int,
    );
    let equal = t.bin(
        RealNodeKind::Equal,
        divided,
        t.inum(-12345),
        RealSort::Boolean,
    );
    assert!(verdict_truth(&t, equal), "(div 12345 -1) is -12345");

    let modulus = t.bin(
        RealNodeKind::IntMod,
        t.inum(12345),
        t.inum(-1),
        RealSort::Int,
    );
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(0), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(mod 12345 -1) is 0");
}

#[test]
fn div_of_an_exact_multiple() {
    let t = T::default();
    let divided = t.bin(RealNodeKind::IntDiv, t.inum(12), t.inum(3), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(4), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(div 12 3) is 4");

    let modulus = t.bin(RealNodeKind::IntMod, t.inum(12), t.inum(3), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(0), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(mod 12 3) is 0");
}

// -------------------------------------------------------- total zero divisors

#[test]
fn div_zero_divisor_reads_its_interpretation_row() {
    let t = T::default();
    let one = t.ival("1");
    let seven = t.ival("7");
    let nine = t.ival("9");
    t.zero_int_div(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Int, Some(one));
    let vx = t.var(x);
    let zero = t.inum(0);

    let divided = t.bin(RealNodeKind::IntDiv, vx, zero, RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(7), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "(div x 0) with x = 1 must read the row, not zero"
    );
}

#[test]
fn div_zero_divisor_default_when_no_row_hits() {
    let t = T::default();
    let one = t.ival("1");
    let seven = t.ival("7");
    let nine = t.ival("9");
    t.zero_int_div(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Int, Some(t.ival("2")));
    let vx = t.var(x);
    let zero = t.inum(0);

    let divided = t.bin(RealNodeKind::IntDiv, vx, zero, RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, divided, t.inum(9), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "the default row must be read");
}

#[test]
fn mod_zero_divisor_reads_its_interpretation_row() {
    let t = T::default();
    let one = t.ival("1");
    let seven = t.ival("7");
    let nine = t.ival("9");
    t.zero_int_mod(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Int, Some(one));
    let vx = t.var(x);
    let zero = t.inum(0);

    let modulus = t.bin(RealNodeKind::IntMod, vx, zero, RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, modulus, t.inum(7), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "(mod x 0) with x = 1 must read the row, not zero"
    );
}

#[test]
fn div_and_mod_zero_divisors_are_separate_operators() {
    let t = T::default();
    let one = t.ival("1");
    let seven = t.ival("7");
    let three = t.ival("3");
    t.zero_int_div(&[(one, seven)], seven);
    t.zero_int_mod(&[(one, three)], three);
    let x = t.const_sym(RealSort::Int, Some(one));
    let vx = t.var(x);
    let zero = t.inum(0);

    let division_hit = t.bin(
        RealNodeKind::Equal,
        t.bin(RealNodeKind::IntDiv, vx, zero, RealSort::Int),
        t.inum(7),
        RealSort::Boolean,
    );
    let modulus_hit = t.bin(
        RealNodeKind::Equal,
        t.bin(RealNodeKind::IntMod, vx, zero, RealSort::Int),
        t.inum(3),
        RealSort::Boolean,
    );
    let both = t.bin(
        RealNodeKind::And,
        division_hit,
        modulus_hit,
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, both),
        "(div 1 0) and (mod 1 0) must read their own interpretations"
    );
}

#[test]
fn zero_divisor_keyed_by_value_not_by_term() {
    let t = T::default();
    let one = t.ival("1");
    let seven = t.ival("7");
    let nine = t.ival("9");
    t.zero_int_div(&[(one, seven)], nine);
    let x = t.const_sym(RealSort::Int, Some(one));
    let vx = t.var(x);
    let zero = t.inum(0);
    // A second term with the same value 1: 0 + 1.
    let other = t.nary(RealNodeKind::Add, &[t.inum(0), t.inum(1)], RealSort::Int);

    let first = t.bin(RealNodeKind::IntDiv, vx, zero, RealSort::Int);
    let second = t.bin(RealNodeKind::IntDiv, other, zero, RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, first, second, RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "equal numerators must read the same row, whatever the terms"
    );
    let is_seven = t.bin(RealNodeKind::Equal, second, t.inum(7), RealSort::Boolean);
    assert!(verdict_truth(&t, is_seven));
}

#[test]
fn div_zero_missing_interpretation_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Int, Some(t.ival("1")));
    let vx = t.var(x);
    let zero = t.inum(0);
    let divided = t.bin(RealNodeKind::IntDiv, vx, zero, RealSort::Int);
    let is_seven = t.bin(RealNodeKind::Equal, divided, t.inum(7), RealSort::Boolean);
    assert_eq!(
        t.eval(&[is_seven], &[]),
        RealEvaluation::Rejected(RealArtifactError::ExceptionalInterpretationMissing {
            node: divided,
            operator: RealExceptionalOperator::IntegerDivision,
        })
    );
}

#[test]
fn mod_zero_missing_interpretation_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Int, Some(t.ival("1")));
    let vx = t.var(x);
    let zero = t.inum(0);
    let modulus = t.bin(RealNodeKind::IntMod, vx, zero, RealSort::Int);
    let is_seven = t.bin(RealNodeKind::Equal, modulus, t.inum(7), RealSort::Boolean);
    assert_eq!(
        t.eval(&[is_seven], &[]),
        RealEvaluation::Rejected(RealArtifactError::ExceptionalInterpretationMissing {
            node: modulus,
            operator: RealExceptionalOperator::IntegerModulus,
        })
    );
}

#[test]
fn zero_divisors_not_reached_are_fine_without_interpretations() {
    let t = T::default();
    let x = t.const_sym(RealSort::Int, Some(t.ival("1")));
    let vx = t.var(x);
    let equal = t.bin(RealNodeKind::Equal, vx, t.inum(1), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "no zero divisor is reached, so no interpretation is owed"
    );
}

// ------------------------------------------------------------ the conversions

#[test]
fn abs_is_the_magnitude() {
    let t = T::default();
    for (value, magnitude) in [(-3, 3), (3, 3), (0, 0)] {
        let absolute = t.un(RealNodeKind::IntAbs, t.inum(value), RealSort::Int);
        let equal = t.bin(
            RealNodeKind::Equal,
            absolute,
            t.inum(magnitude),
            RealSort::Boolean,
        );
        assert!(verdict_truth(&t, equal), "(abs {value}) is {magnitude}");
    }
}

#[test]
fn to_real_is_the_same_value() {
    let t = T::default();
    let converted = t.un(RealNodeKind::ToReal, t.inum(3), RealSort::Real);
    let equal = t.bin(
        RealNodeKind::Equal,
        converted,
        t.num("3.0"),
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, equal),
        "(to_real 3) must equal the real 3"
    );

    let negative = t.un(RealNodeKind::ToReal, t.inum(-2), RealSort::Real);
    let equal = t.bin(
        RealNodeKind::Equal,
        negative,
        t.num("-2.0"),
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, equal),
        "(to_real -2) must equal the real -2"
    );
}

#[test]
fn to_int_is_the_floor() {
    let t = T::default();
    let floored = t.un(RealNodeKind::ToInt, t.num("-1/2"), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, floored, t.inum(-1), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "(to_int -1/2) is the floor, -1, not the truncation 0"
    );

    let floored = t.un(RealNodeKind::ToInt, t.num("-5/2"), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, floored, t.inum(-3), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(to_int -5/2) is -3");

    let floored = t.un(RealNodeKind::ToInt, t.num("1/2"), RealSort::Int);
    let equal = t.bin(RealNodeKind::Equal, floored, t.inum(0), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(to_int 1/2) is 0");
}

#[test]
fn is_int_is_true_exactly_on_integral_values() {
    let t = T::default();
    for (text, integral) in [
        ("2.0", true),
        ("0.0", true),
        ("-5/2", false),
        ("-1/2", false),
        ("1/2", false),
        ("5/2", false),
    ] {
        let node = t.un(RealNodeKind::IsInt, t.num(text), RealSort::Boolean);
        let root = if integral {
            node
        } else {
            t.un(RealNodeKind::Not, node, RealSort::Boolean)
        };
        assert!(verdict_truth(&t, root), "(is_int {text}) is {integral}");
    }
}

// ------------------------------------------------------- mixed and malformed

#[test]
fn a_fractional_int_value_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Int, Some(t.rval("1/2")));
    let vx = t.var(x);
    let equal = t.bin(RealNodeKind::Equal, vx, t.inum(1), RealSort::Boolean);
    assert_eq!(
        t.eval(&[equal], &[]),
        RealEvaluation::Rejected(RealArtifactError::SymbolValueSort {
            symbol: x,
            expected: RealSort::Int,
            found: RealSort::Real,
        })
    );
}

#[test]
fn an_int_value_on_a_real_symbol_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.ival("3")));
    let vx = t.var(x);
    let equal = t.bin(RealNodeKind::Equal, vx, t.num("3.0"), RealSort::Boolean);
    assert_eq!(
        t.eval(&[equal], &[]),
        RealEvaluation::Rejected(RealArtifactError::SymbolValueSort {
            symbol: x,
            expected: RealSort::Real,
            found: RealSort::Int,
        })
    );
}

#[test]
fn a_mixed_addition_without_to_real_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Int, Some(t.ival("1")));
    let vx = t.var(x);
    let half = t.num("0.5");
    let mixed = t.bin(RealNodeKind::Add, vx, half, RealSort::Int);
    let root = t.un(RealNodeKind::Not, t.num_bool(), RealSort::Boolean);
    let _ = mixed;
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentSort {
            node: mixed,
            argument: half,
            expected: RealSort::Int,
            found: RealSort::Real,
        })
    );
}

#[test]
fn a_mixed_multiplication_without_to_real_is_malformed() {
    let t = T::default();
    let x = t.const_sym(RealSort::Real, Some(t.rval("2.0")));
    let vx = t.var(x);
    let two = t.inum(2);
    let mixed = t.bin(RealNodeKind::Mul, vx, two, RealSort::Real);
    let root = t.un(RealNodeKind::Not, t.num_bool(), RealSort::Boolean);
    let _ = mixed;
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentSort {
            node: mixed,
            argument: two,
            expected: RealSort::Real,
            found: RealSort::Int,
        })
    );
}

#[test]
fn a_real_division_site_is_real_only() {
    let t = T::default();
    let x = t.const_sym(RealSort::Int, Some(t.ival("1")));
    let vx = t.var(x);
    let two = t.num("2.0");
    let mixed = t.bin(RealNodeKind::Div, vx, two, RealSort::Real);
    let root = t.un(RealNodeKind::Not, t.num_bool(), RealSort::Boolean);
    let _ = mixed;
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::ArgumentSort {
            node: mixed,
            argument: vx,
            expected: RealSort::Real,
            found: RealSort::Int,
        })
    );
}

// --------------------------------------------------------- integer relations

#[test]
fn int_comparisons_chain_left_to_right() {
    let t = T::default();
    let chain = t.nary(
        RealNodeKind::LessThan,
        &[t.inum(-2), t.inum(0), t.inum(7)],
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, chain),
        "(-2 < 0 < 7) chains: -2 < 0 and 0 < 7"
    );

    let chain = t.nary(
        RealNodeKind::LessThan,
        &[t.inum(-2), t.inum(-2), t.inum(7)],
        RealSort::Boolean,
    );
    assert!(
        !verdict_truth(&t, chain),
        "(-2 < -2 < 7) is false: the chain is not strict"
    );
}

#[test]
fn equality_and_distinct_at_int() {
    let t = T::default();
    let equal = t.bin(RealNodeKind::Equal, t.inum(3), t.inum(3), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "3 = 3 at Int");

    let distinct = t.bin(
        RealNodeKind::Distinct,
        t.inum(3),
        t.inum(3),
        RealSort::Boolean,
    );
    assert!(!verdict_truth(&t, distinct), "distinct 3 3 is false at Int");
}

#[test]
fn ite_at_int() {
    let t = T::default();
    let chosen = t.nary(
        RealNodeKind::Itte,
        &[
            t.node(
                RealNodeKind::BoolLiteral(true),
                &[],
                RealSort::Boolean,
                None,
            ),
            t.inum(3),
            t.inum(4),
        ],
        RealSort::Int,
    );
    let equal = t.bin(RealNodeKind::Equal, chosen, t.inum(3), RealSort::Boolean);
    assert!(verdict_truth(&t, equal), "(ite true 3 4) is 3 at Int");
}

// ------------------------------------------------------- the literal parser

#[test]
fn the_zero_denominator_literals_are_refused() {
    assert!(
        RealRational::parse("0/0").is_none(),
        "\"0/0\" is not a value and must not parse to zero"
    );
    assert!(
        RealRational::parse("5/0").is_none(),
        "\"5/0\" is not a value"
    );
    assert!(
        RealRational::parse("-5/0").is_none(),
        "\"-5/0\" is not a value"
    );
}

#[test]
fn repeated_plus_and_mixed_signs_are_refused() {
    for text in ["++5", "+5", "-+5", "--5", "5++2"] {
        assert!(
            RealRational::parse(text).is_none(),
            "{text:?} is not literal notation"
        );
    }
}

#[test]
fn plain_literals_still_parse() {
    assert_eq!(RealRational::parse("5"), Some(rat("5")));
    assert_eq!(RealRational::parse("-5"), Some(rat("-5")));
    assert_eq!(RealRational::parse("3/2"), Some(rat("3/2")));
    assert_eq!(RealRational::parse("-3/2"), Some(rat("-3/2")));
    assert_eq!(RealRational::parse("0.25"), Some(rat("1/4")));
    assert_eq!(RealRational::parse("3.0"), Some(rat("3")));
}

#[test]
fn a_non_integer_constant_at_int_is_malformed() {
    let t = T::default();
    let root = t.un(RealNodeKind::Not, t.num_bool(), RealSort::Boolean);
    let bad = t.node(
        RealNodeKind::IntNumeral,
        &[],
        RealSort::Int,
        Some(rat("3/2")),
    );
    let _ = bad;
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::MalformedRational {
            site: RealValueSite::Numeral(bad),
            defect: RealRationalDefect::NonInteger,
        })
    );
}

#[test]
fn a_zero_interpretation_row_of_the_wrong_sort_is_malformed() {
    let t = T::default();
    let one_real = t.rval("1");
    let seven = t.ival("7");
    let nine = t.ival("9");
    t.zero_int_div(&[(one_real, seven)], nine);
    let root = t.un(RealNodeKind::Not, t.num_bool(), RealSort::Boolean);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::ExceptionalArgumentSort {
            at: 0,
            row: 0,
            found: RealSort::Real,
        })
    );
}

#[test]
fn a_conflicting_zero_division_row_is_malformed() {
    let t = T::default();
    let one = t.ival("1");
    let seven = t.ival("7");
    let three = t.ival("3");
    t.zero_int_div(&[(one, seven), (one, three)], seven);
    let root = t.un(RealNodeKind::Not, t.num_bool(), RealSort::Boolean);
    assert_eq!(
        t.eval(&[root], &[]),
        RealEvaluation::Rejected(RealArtifactError::ConflictingExceptionalRow {
            at: 0,
            row: 1,
            conflict_with: 0,
        })
    );
}

// ---------------------------------------------------------- table lengths

#[test]
fn table_lengths_fit_rejects_an_oversized_node_table() {
    let rows = [0usize];
    assert_eq!(
        table_lengths_fit(u32::MAX as usize + 1, 0, 0, 0, 0, &rows, &rows),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::Nodes,
            found: u32::MAX as usize + 1,
        })
    );
}

#[test]
fn table_lengths_fit_rejects_oversized_values_symbols_and_rows() {
    let rows = [0usize, 0];
    assert_eq!(
        table_lengths_fit(0, u32::MAX as usize + 1, 0, 0, 0, &rows, &rows),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::Values,
            found: u32::MAX as usize + 1,
        })
    );
    assert_eq!(
        table_lengths_fit(0, 0, u32::MAX as usize + 1, 0, 0, &rows, &rows),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::Symbols,
            found: u32::MAX as usize + 1,
        })
    );
    assert_eq!(
        table_lengths_fit(0, 0, 0, u32::MAX as usize + 1, 0, &rows, &rows),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::Exceptional,
            found: u32::MAX as usize + 1,
        })
    );
    assert_eq!(
        table_lengths_fit(0, 0, 0, 0, u32::MAX as usize + 1, &rows, &rows),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::Roots,
            found: u32::MAX as usize + 1,
        })
    );
    assert_eq!(
        table_lengths_fit(0, 0, 2, 0, 0, &[0, u32::MAX as usize + 1], &rows),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::FunctionRows(1),
            found: u32::MAX as usize + 1,
        })
    );
    assert_eq!(
        table_lengths_fit(0, 0, 0, 1, 0, &rows, &[u32::MAX as usize + 1]),
        Err(RealArtifactError::TableTooLarge {
            site: RealTableSite::ExceptionalRows(0),
            found: u32::MAX as usize + 1,
        })
    );
    assert_eq!(table_lengths_fit(10, 10, 2, 2, 5, &[3, 4], &[2, 0]), Ok(()));
}

// ------------------------------------------------------------ the unchanged

#[test]
fn real_behavior_stays_at_three_landed_cases() {
    let t = T::default();
    let left = t.nary(
        RealNodeKind::Add,
        &[t.num("0.1"), t.num("0.2")],
        RealSort::Real,
    );
    let equal = t.bin(RealNodeKind::Equal, left, t.num("0.3"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "0.1 + 0.2 must still equal 0.3 exactly"
    );

    let x = t.const_sym(RealSort::Real, Some(t.rval("1")));
    let vx = t.var(x);
    let seven = t.rval("7");
    let nine = t.rval("9");
    t.exceptional
        .borrow_mut()
        .push(RealExceptionalInterpretation {
            operator: RealExceptionalOperator::Division,
            rows: Box::new([RealFunctionRow {
                arguments: Box::new([t.rval("1")]),
                result: seven,
            }]),
            default: nine,
        });
    let divided = t.bin(RealNodeKind::Div, vx, t.num("0"), RealSort::Real);
    let equal = t.bin(RealNodeKind::Equal, divided, t.num("7"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "(/ x 0) with x = 1 must still read the real division row"
    );

    let chain = t.nary(
        RealNodeKind::Sub,
        &[t.num("1"), t.num("1/3"), t.num("1/6")],
        RealSort::Real,
    );
    let equal = t.bin(RealNodeKind::Equal, chain, t.num("1/2"), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "real n-ary minus must still fold left"
    );
}

// ---------------------------------------------------------- bounds and rows

#[test]
fn int_products_are_bounded_by_the_bit_bound() {
    let t = T::default();
    let mut nodes = vec![RealNode {
        kind: RealNodeKind::IntNumeral,
        sort: RealSort::Int,
        args: Box::new([]),
        constant: Some(rat("3")),
    }];
    for _ in 0..60 {
        let top = (nodes.len() - 1) as u32;
        nodes.push(RealNode {
            kind: RealNodeKind::Mul,
            sort: RealSort::Int,
            args: Box::new([top, 0]),
            constant: None,
        });
    }
    let total = (nodes.len() - 1) as u32;
    nodes.push(RealNode {
        kind: RealNodeKind::Equal,
        sort: RealSort::Boolean,
        args: Box::new([total, 0]),
        constant: None,
    });
    let root = (nodes.len() - 1) as u32;
    let roots = RealRoots {
        assertions: Box::new([RealRoot {
            node: root,
            position: 0,
        }]),
        assumptions: Box::new([]),
    };
    let model = RealModel {
        symbols: Box::new([]),
        values: Box::new([]),
        symbol_values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    };
    let limits = RealLimits {
        unique_nodes: usize::MAX,
        rational_bits: 50,
    };
    let _ = t;
    match evaluate_originals(
        &nodes,
        &roots,
        &model,
        &limits,
        &CheckControl::new(&CheckLimits::default()),
    ) {
        RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
            bound,
            operation,
            node,
        }) => {
            assert_eq!(bound, RealBound::RationalBits(50));
            assert_eq!(operation, RealNodeKind::Mul);
            assert!(node > 0, "the bound trips inside the product chain");
        }
        other => panic!("expected the bit bound, found {other:?}"),
    }
}

#[test]
fn int_function_rows_are_keyed_by_value() {
    let t = T::default();
    let one = t.ival("1");
    let five = t.ival("5");
    let fallback = t.ival("99");
    let h = t.func_sym(&[RealSort::Int], RealSort::Int);
    t.interpret(h, &[(vec![one], five)], fallback);

    let hit = t.app(h, &[t.inum(1)]);
    let equal = t.bin(RealNodeKind::Equal, hit, t.inum(5), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "a row hit must return the row result at Int"
    );

    let same_value = t.app(
        h,
        &[t.nary(RealNodeKind::Add, &[t.inum(1), t.inum(0)], RealSort::Int)],
    );
    let equal = t.bin(
        RealNodeKind::Equal,
        same_value,
        t.inum(5),
        RealSort::Boolean,
    );
    assert!(
        verdict_truth(&t, equal),
        "equal integer arguments must read one row, whatever the terms"
    );

    let miss = t.app(h, &[t.inum(2)]);
    let equal = t.bin(RealNodeKind::Equal, miss, t.inum(99), RealSort::Boolean);
    assert!(
        verdict_truth(&t, equal),
        "no row hit must return the default at Int"
    );
}
