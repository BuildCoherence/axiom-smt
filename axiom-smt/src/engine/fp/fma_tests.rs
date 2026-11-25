use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::session::CheckStatus;
use crate::term::floating_point::Format;

#[test]
fn fp_fma_wordblast_exhaustive_small_format() {
    let f = Format::new(2, 2).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for rm in 0..5 {
        for a in 0..16 {
            let blast = blast::Blast::default();
            let mut roots = Vec::new();
            for b in 0..16 {
                for c in 0..16 {
                    let result = blast.fma(
                        f,
                        blast.literal(rm, 3),
                        blast.literal(a, 4),
                        blast.literal(b, 4),
                        blast.literal(c, 4),
                    );
                    let expected = crate::certify::fp::fma_value(f, rm as u8, a, b, c);
                    roots.push(blast.equal(f, result, blast.literal(expected, 4), false));
                }
            }
            let (mut session, _) = blast.lower(&roots, &control).unwrap();
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat,
                "mode={rm} left={a}"
            );
        }
    }
}

#[test]
fn fp_fma_wordblast_formats_boundaries_and_symbolic_modes() {
    let control = CheckControl::new(&CheckLimits::default());
    for (e, p) in [(5, 11), (8, 24), (11, 53), (15, 113), (2, 126)] {
        let f = Format::new(e, p).unwrap();
        let sign = 1 << (f.width() - 1);
        let one = (f.bias() as u128) << (p - 1);
        let half = if f.bias() == 1 {
            1 << (p - 2)
        } else {
            ((f.bias() - 1) as u128) << (p - 1)
        };
        let two = ((f.bias() + 1) as u128) << (p - 1);
        let inf = ((1u128 << e) - 1) << (p - 1);
        let maximum = inf - 1;
        for rm in 0..5 {
            for (a, b, c) in [
                (one + 1, one - 2, sign | one),
                (maximum, two, sign | maximum),
                (1, half, 1),
                (sign | 1, half, sign | 1),
                (one, one, sign | one),
                (0, maximum, 1),
                (sign, one, sign),
                (inf, 0, one),
                (inf, one, sign | inf),
                (one, one, inf),
                (inf | 1, one, 0),
            ] {
                let blast = blast::Blast::default();
                let mode = blast.variable(0, crate::term::floating_point::Sort::Rounding);
                let mut roots = vec![blast.op(
                    crate::term::BitVectorOperator::Equal,
                    &[mode, blast.literal(rm, 3)],
                )];
                let result = blast.fma(
                    f,
                    mode,
                    blast.literal(a, f.width()),
                    blast.literal(b, f.width()),
                    blast.literal(c, f.width()),
                );
                let expected = crate::certify::fp::fma_value(f, rm as u8, a, b, c);
                roots.push(blast.equal(f, result, blast.literal(expected, f.width()), false));
                let (mut session, _) = blast.lower(&roots, &control).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    CheckStatus::Sat,
                    "{e}/{p} mode={rm} inputs={a:x},{b:x},{c:x}"
                );
            }
        }
    }
}
