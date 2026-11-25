use super::*;

pub(super) fn reference_formats() -> [(u32, u32, u128, u128, u128, u128); 3] {
    [
        (5, 11, 0x3c01, 0x3bfe, 0xbc00, 0x8010),
        (8, 24, 0x3f800001, 0x3f7ffffe, 0xbf800000, 0xa8800000),
        (
            11,
            53,
            0x3ff0000000000001,
            0x3feffffffffffffe,
            0xbff0000000000000,
            0xb970000000000000,
        ),
    ]
}

#[test]
fn fp_fma_evaluator_reference_cancellation_rounds_once() {
    for (e, p, x, y, z, expected) in reference_formats() {
        let f = Format::new(e, p).unwrap();
        for rm in 0..5 {
            assert_eq!(fma_value(f, rm, x, y, z), expected, "{e}/{p} mode {rm}");
        }
        assert_ne!(
            arithmetic_value(f, "fp.add", 0, arithmetic_value(f, "fp.mul", 0, x, y), z),
            expected
        );
    }
}

#[test]
fn fp_fma_evaluator_reference_boundaries_and_signed_zeros() {
    for (e, p, _, _, _, _) in reference_formats() {
        let f = Format::new(e, p).unwrap();
        let sign = 1 << (f.width() - 1);
        let one = (f.bias() as u128) << (p - 1);
        let two = ((f.bias() + 1) as u128) << (p - 1);
        let half = ((f.bias() - 1) as u128) << (p - 1);
        let maximum = (((1u128 << e) - 2) << (p - 1)) | ((1u128 << (p - 1)) - 1);
        for rm in 0..5 {
            assert_eq!(fma_value(f, rm, maximum, two, sign | maximum), maximum);
            assert_eq!(
                fma_value(f, rm, sign | maximum, two, maximum),
                sign | maximum
            );
            assert_eq!(fma_value(f, rm, 1, half, 1), [2, 2, 2, 1, 1][rm as usize]);
            assert_eq!(
                fma_value(f, rm, sign | 1, half, sign | 1),
                sign | [2, 2, 1, 2, 1][rm as usize]
            );
            assert_eq!(
                fma_value(f, rm, one, one, sign | one),
                if rm == 3 { sign } else { 0 }
            );
            for x_sign in [false, true] {
                for y_sign in [false, true] {
                    for z_sign in [false, true] {
                        let product_sign = x_sign != y_sign;
                        let negative = if product_sign == z_sign {
                            product_sign
                        } else {
                            rm == 3
                        };
                        assert_eq!(
                            fma_value(
                                f,
                                rm,
                                if x_sign { sign } else { 0 },
                                one | if y_sign { sign } else { 0 },
                                if z_sign { sign } else { 0 }
                            ),
                            if negative { sign } else { 0 }
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn fp_fma_evaluator_reference_specials_and_type_checks() {
    for (e, p, _, _, _, _) in reference_formats() {
        let f = Format::new(e, p).unwrap();
        let sign = 1 << (f.width() - 1);
        let one = (f.bias() as u128) << (p - 1);
        let inf = ((1u128 << e) - 1) << (p - 1);
        let nan = inf | 1;
        for rm in 0..5 {
            for (x, y, z) in [
                (nan, one, 0),
                (one, nan, 0),
                (one, one, nan),
                (inf, 0, one),
                (0, inf, sign | inf),
                (inf, one, sign | inf),
                (sign | inf, one, inf),
            ] {
                assert!(
                    Float {
                        format: f,
                        bits: fma_value(f, rm, x, y, z)
                    }
                    .nan(),
                    "{e}/{p} {rm} {x:x} {y:x} {z:x}"
                );
            }
            for (x, y, z, expected) in [
                (inf, one, one, inf),
                (sign | inf, one, one, sign | inf),
                (inf, sign | one, sign | inf, sign | inf),
                (one, one, inf, inf),
                (one, one, sign | inf, sign | inf),
            ] {
                assert_eq!(fma_value(f, rm, x, y, z), expected);
            }
        }
        let x = Float {
            format: f,
            bits: one,
        };
        assert!(x.fma(5, x, x).is_err());
        let other = Float {
            format: Format::new(3, 3).unwrap(),
            bits: 0,
        };
        assert!(x.fma(0, other, x).is_err());
        assert!(x.fma(0, x, other).is_err());
    }
}
