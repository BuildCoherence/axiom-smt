use super::*;
use crate::query::CheckLimits;

fn eval(source: &str) -> Result<Value, String> {
    let forms = parse(source)?;
    Environment::default().eval(
        &forms[0],
        &HashMap::new(),
        &CheckControl::new(&CheckLimits::default()),
    )
}

#[test]
fn integer_conversions_follow_fixed_rounding_and_range_tables() {
    for (bits, width, signed, expected) in [
        (
            0x40200000u32,
            8,
            true,
            [Some(2), Some(3), Some(3), Some(2), Some(2)],
        ),
        (
            0xc0200000,
            8,
            true,
            [Some(254), Some(253), Some(254), Some(253), Some(254)],
        ),
        (
            0x42ff0000,
            8,
            true,
            [None, None, None, Some(127), Some(127)],
        ),
        (
            0xc3008000,
            8,
            true,
            [Some(128), None, Some(128), None, Some(128)],
        ),
        (
            0xbf000000,
            8,
            false,
            [Some(0), None, Some(0), None, Some(0)],
        ),
        (
            0x437f8000,
            8,
            false,
            [None, None, None, Some(255), Some(255)],
        ),
        (0x80000000, 8, false, [Some(0); 5]),
        (
            0x00000001,
            8,
            false,
            [Some(0), Some(0), Some(1), Some(0), Some(0)],
        ),
        (
            0x80000001,
            8,
            true,
            [Some(0), Some(0), Some(0), Some(255), Some(0)],
        ),
        (
            0x80000001,
            8,
            false,
            [Some(0), Some(0), Some(0), None, Some(0)],
        ),
        (0xbf800000, 1, true, [Some(1); 5]),
        (0x3f000000, 1, true, [Some(0), None, None, Some(0), Some(0)]),
        (0xbfc00000, 1, true, [None, None, Some(1), None, Some(1)]),
    ] {
        for (mode, expected) in ROUNDING_NAMES.iter().zip(expected) {
            let operator = if signed { "fp.to_sbv" } else { "fp.to_ubv" };
            let expression =
                format!("((_ {operator} {width}) {mode} ((_ to_fp 8 24) (_ bv{bits} 32)))");
            match expected {
                Some(bits) => assert_eq!(
                    eval(&expression).unwrap(),
                    Value::Bits(width, bits.into()),
                    "{expression}"
                ),
                None => assert!(eval(&expression).is_err(), "{expression}"),
            }
        }
    }
    assert_eq!(
        eval("((_ fp.to_ubv 4) RNE (fp #b0 #b10 #b11))").unwrap(),
        Value::Bits(4, 4.into())
    );
    for width in [1, 32, 64, 128] {
        for mode in ROUNDING_NAMES {
            assert_eq!(
                eval(&format!(
                    "((_ fp.to_sbv {width}) {mode} ((_ to_fp 8 24) #xbf800000))"
                ))
                .unwrap(),
                Value::Bits(width, (Integer::from(1) << width) - 1)
            );
        }
    }
}

#[test]
fn integer_conversions_exhaust_tiny_bits_without_fp_rounding() {
    for bits in 0..32u128 {
        let exponent = (bits >> 2) & 3;
        let fraction = bits & 3;
        let magnitude_quarters = if exponent == 0 {
            fraction
        } else {
            (4 + fraction) << (exponent - 1)
        };
        for (rm, mode) in ROUNDING_NAMES.iter().enumerate() {
            let negative = bits & 16 != 0;
            let floor_magnitude = magnitude_quarters / 4;
            let remainder = magnitude_quarters % 4;
            let increment = match rm {
                0 => remainder > 2 || (remainder == 2 && floor_magnitude & 1 != 0),
                1 => remainder >= 2,
                2 => !negative && remainder != 0,
                3 => negative && remainder != 0,
                _ => false,
            };
            let magnitude = floor_magnitude as i32 + i32::from(increment);
            let integer = if negative { -magnitude } else { magnitude };
            for width in [1, 4, 8, 128] {
                for signed in [false, true] {
                    let limit = Integer::from(1) << (width - u32::from(signed));
                    let lower = if signed {
                        -limit.clone()
                    } else {
                        Integer::from(0)
                    };
                    let expected = if exponent == 3 || integer < lower || integer >= limit {
                        None
                    } else {
                        Some(Value::Bits(
                            width,
                            Integer::from(integer) & ((Integer::from(1) << width) - 1),
                        ))
                    };
                    let operator = if signed { "fp.to_sbv" } else { "fp.to_ubv" };
                    let expression =
                        format!("((_ {operator} {width}) {mode} ((_ to_fp 2 3) (_ bv{bits} 5)))");
                    assert_eq!(eval(&expression).ok(), expected, "{expression}");
                }
            }
        }
    }
}

#[test]
fn integer_conversions_refuse_exceptional_and_malformed_terms() {
    for expression in [
        "((_ fp.to_sbv 8) RTZ (_ NaN 5 11))",
        "((_ fp.to_sbv 32) RTZ (fp #b0 #b11111 #b0000000001))",
        "((_ fp.to_sbv 32) RTZ (fp #b0 #b11111 #b0000000010))",
        "((_ fp.to_ubv 8) RNE (_ +oo 8 24))",
        "((_ fp.to_sbv 8) RNE (_ -oo 8 24))",
        "((_ fp.to_sbv 0) RNE (_ +zero 8 24))",
        "((_ fp.to_ubv 129) RNE (_ +zero 8 24))",
        "((_ fp.to_sbv 8 1) RNE (_ +zero 8 24))",
        "((_ fp.to_sbv 8) (_ +zero 8 24) RNE)",
        "((_ fp.to_sbv 8) RNE)",
        "((_ fp.to_sbv 8) RNE (_ +zero 8 24) (_ +zero 8 24))",
        "((_ fp.to_sbv 8) #b000 (_ +zero 8 24))",
        "((_ fp.to_sbv 8) RNE #x00)",
    ] {
        assert!(eval(expression).is_err(), "{expression}");
    }
    assert!(Float {
        format: Format::new(2, 3).unwrap(),
        bits: 0
    }
    .round_integer(5)
    .is_err());
}

#[test]
fn signed_bv_division_remainder_and_modulus_are_total_and_canonical() {
    for (a, b, results) in [
        (9, 2, [13, 15, 1]),
        (7, 14, [13, 1, 15]),
        (9, 14, [3, 15, 15]),
        (8, 15, [8, 0, 0]),
        (9, 0, [1, 9, 9]),
        (7, 0, [15, 7, 7]),
        (0, 0, [15, 0, 0]),
        (8, 0, [1, 8, 8]),
    ] {
        for (operator, result) in ["bvsdiv", "bvsrem", "bvsmod"].iter().zip(results) {
            assert_eq!(
                eval(&format!("({operator} (_ bv{a} 4) (_ bv{b} 4))")).unwrap(),
                Value::Bits(4, result.into())
            );
        }
    }
    for width in [1, 32, 64, 128] {
        let mask: Integer = (Integer::from(1) << width) - 1;
        let minimum: Integer = Integer::from(1) << (width - 1);
        for (operator, expected) in [
            ("bvsdiv", minimum.clone()),
            ("bvsrem", 0.into()),
            ("bvsmod", 0.into()),
        ] {
            assert_eq!(
                eval(&format!(
                    "({operator} (_ bv{minimum} {width}) (_ bv{mask} {width}))"
                ))
                .unwrap(),
                Value::Bits(width, expected)
            );
        }
        for (operator, expected) in [
            ("bvsdiv", Integer::from(1)),
            ("bvsrem", mask.clone()),
            ("bvsmod", mask.clone()),
        ] {
            assert_eq!(
                eval(&format!(
                    "({operator} (_ bv{mask} {width}) (_ bv0 {width}))"
                ))
                .unwrap(),
                Value::Bits(width, expected)
            );
        }
    }
}

#[test]
fn integer_masks_cannot_validate_a_false_distinct_assertion() {
    for assertion in [
        "(distinct ((_ fp.to_sbv 8) RTZ ((_ to_fp 8 24) #xbf800000)) #xff)",
        "(distinct (bvsrem #xf9 #x02) #xff)",
    ] {
        let forms = parse(&format!("(assert {assertion})")).unwrap();
        assert!(
            judge(
                &forms.iter().collect::<Vec<_>>(),
                "()",
                &CheckControl::new(&CheckLimits::default())
            )
            .is_err(),
            "{assertion}"
        );
    }
}

#[test]
fn associative_bv_evaluation_folds_only_the_supported_operators() {
    for (operator, expected) in [
        ("bvadd", 4),
        ("bvmul", 10),
        ("bvand", 2),
        ("bvor", 15),
        ("bvxor", 14),
    ] {
        assert_eq!(
            eval(&format!("({operator} #xf #x3 #x2)")).unwrap(),
            Value::Bits(4, expected.into())
        );
    }
    for operator in [
        "bvsub", "bvxnor", "bvnand", "bvudiv", "bvult", "bvcomp", "concat",
    ] {
        assert!(
            eval(&format!("({operator} #x1 #x2 #x3)")).is_err(),
            "{operator}"
        );
    }
    for expression in [
        "(bvadd)",
        "(bvmul #x1)",
        "(bvadd #x1 #x2 #b0)",
        "(bvadd #x1 #x2 true)",
    ] {
        assert!(eval(expression).is_err(), "{expression}");
    }
    let forms = parse("(bvadd #x1 #x2 #x3)").unwrap();
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(Environment::default()
        .eval(&forms[0], &HashMap::new(), &control)
        .is_err());
}
