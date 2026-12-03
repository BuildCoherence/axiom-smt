use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

/// The staged helper reused by FMA at product width `2 * p + 4` must match the
/// legacy `2 * p + 2` single-bit-step FMA normalization loop on every
/// (sig, exp) input, with the zero, positive-low, already-normalized-top,
/// carry-only and carry+sticky entries pinned explicitly.
#[test]
fn fma_normalization_matches_single_bit_steps_for_all_small_inputs() {
    let blast = Blast::default();
    let mut disagreements = Vec::new();
    let mut ordinal = 0usize;
    for precision in [2u32, 3, 5] {
        let width = 2 * precision + 4;
        for ew in [10u32, 13, 18] {
            let sig_in = blast.variable(ordinal, Sort::Bits(width));
            ordinal += 1;
            let exp_in = blast.variable(ordinal, Sort::Bits(ew));
            ordinal += 1;
            let carry = blast.bit(sig_in, width - 1);
            let post_carry = blast.ite(carry, blast.jam(sig_in, blast.literal(1, ew)), sig_in);
            let exp_carry = blast.ite(carry, blast.add(exp_in, blast.literal(1, ew)), exp_in);
            let mut sig = post_carry;
            let mut exp = exp_carry;
            for _ in 0..2 * precision + 2 {
                let shift = blast.and(blast.not(blast.bit(sig, width - 2)), blast.nonzero(sig));
                sig = blast.ite(
                    shift,
                    blast.op(Op::Shl, &[sig, blast.literal(1, width)]),
                    sig,
                );
                exp = blast.ite(shift, blast.sub(exp, blast.literal(1, ew)), exp);
            }
            let (staged_sig, staged_exp) =
                blast.normalize_rounded_sig(ew, width, exp_carry, post_carry);
            let pair: Vec<Id> = vec![
                blast.not(blast.eq(sig, staged_sig)),
                blast.not(blast.eq(exp, staged_exp)),
            ];
            for (s, e) in [
                (0u128, 0u128),
                (1, 1),
                (1 << (width - 2), 0),
                (1 << (width - 1), (1 << ew) - 1),
                ((1 << (width - 1)) + 1, 1),
            ] {
                let bound = blast.and(
                    blast.and(
                        blast.eq(sig_in, blast.literal(s, width)),
                        blast.eq(exp_in, blast.literal(e, ew)),
                    ),
                    blast.op(Op::Or, &pair),
                );
                disagreements.push(bound);
            }
            disagreements.extend(pair);
        }
    }
    let root = blast.op(Op::Or, &disagreements);
    let limits = CheckLimits::default();
    let (mut session, _) = blast.lower(&[root], &CheckControl::new(&limits)).unwrap();
    assert_eq!(
        session.check(&[], limits).unwrap(),
        crate::session::CheckStatus::Unsat
    );
}
