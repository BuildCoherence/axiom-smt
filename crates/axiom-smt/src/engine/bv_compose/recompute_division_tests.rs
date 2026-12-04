use super::*;
use crate::certify::bitblast_compare::{
    check_bv_op_circuit_controlled, measured_compare, DEFAULT_COMPARE_WORK,
};
use crate::query::CheckLimits;

const KINDS: [BvOp; 5] = [BvOp::Udiv, BvOp::Urem, BvOp::Sdiv, BvOp::Srem, BvOp::Smod];
const WIDTHS: [u32; 10] = [1, 2, 3, 5, 8, 16, 33, 64, 65, 100];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Version {
    Recipe,
    NoTop,
    UncomplementedBorrow,
    AscendingStages,
    NoShift,
    SwappedRemainder,
    QuotientSignA,
    RemainderSignB,
    NoNonzero,
    AbsoluteDivisorSum,
    RightNonzero,
    ComplementAddNegation,
    FourSignsQuotient,
    WiderCore,
}

fn negate(aig: &mut Aig, word: &Word, version: Version) -> Word {
    if version != Version::ComplementAddNegation {
        return circuits::negate(aig, word).unwrap();
    }
    let complement = Word::new(word_bits(word).into_iter().map(AigLit::negate).collect()).unwrap();
    let mut one = vec![AigLit::FALSE; usize::try_from(word.width()).unwrap()];
    one[0] = AigLit::TRUE;
    circuits::add(aig, &complement, &Word::new(one).unwrap()).unwrap()
}

fn core(aig: &mut Aig, a: &Word, b: &Word, version: Version) -> (Word, Word) {
    let width = usize::try_from(a.width()).unwrap();
    let extended = width + usize::from(version == Version::WiderCore);
    let mut divisor = word_bits(b);
    divisor.resize(extended, AigLit::FALSE);
    let divisor = Word::new(divisor).unwrap();
    let mut remainder = vec![AigLit::FALSE; extended];
    let mut quotient = vec![AigLit::FALSE; width];
    let mut order: Vec<_> = (0..width).rev().collect();
    if version == Version::AscendingStages {
        order.reverse();
    }
    for i in order {
        let top = remainder[width - 1];
        let shifted = if version == Version::NoShift {
            let mut shifted = remainder.clone();
            shifted[0] = a.bit(i);
            shifted
        } else {
            let mut shifted = vec![a.bit(i)];
            shifted.extend_from_slice(&remainder[..extended - 1]);
            shifted
        };
        let shifted_word = Word::new(shifted.clone()).unwrap();
        let difference = circuits::sub(aig, &shifted_word, &divisor).unwrap();
        let borrow = circuits::bvult(aig, &shifted_word, &divisor).unwrap();
        quotient[i] = match version {
            Version::NoTop => borrow.negate(),
            Version::UncomplementedBorrow => o(aig, top, borrow),
            Version::WiderCore => borrow.negate(),
            _ => o(aig, top, borrow.negate()),
        };
        for j in 0..extended {
            remainder[j] = if version == Version::SwappedRemainder {
                q(aig, quotient[i], shifted[j], difference.bit(j))
            } else {
                q(aig, quotient[i], difference.bit(j), shifted[j])
            };
        }
    }
    remainder.truncate(width);
    (Word::new(quotient).unwrap(), Word::new(remainder).unwrap())
}

fn recipe(aig: &mut Aig, kind: BvOp, operands: &[Word], version: Version) -> Vec<AigLit> {
    let a = &operands[0];
    let b = &operands[1];
    if matches!(kind, BvOp::Udiv | BvOp::Urem) {
        let (quotient, remainder) = core(aig, a, b, version);
        return word_bits(if kind == BvOp::Udiv {
            &quotient
        } else {
            &remainder
        });
    }
    let width = usize::try_from(a.width()).unwrap();
    let sa = a.bit(width - 1);
    let sb = b.bit(width - 1);
    let na = negate(aig, a, version);
    let nb = negate(aig, b, version);
    let abs_a = Word::new(
        (0..width)
            .map(|j| q(aig, sa, na.bit(j), a.bit(j)))
            .collect(),
    )
    .unwrap();
    let abs_b = Word::new(
        (0..width)
            .map(|j| q(aig, sb, nb.bit(j), b.bit(j)))
            .collect(),
    )
    .unwrap();
    let (quotient, remainder) = core(aig, &abs_a, &abs_b, version);
    let word = if kind == BvOp::Sdiv {
        &quotient
    } else {
        &remainder
    };
    let negated = negate(aig, word, version);
    if version == Version::FourSignsQuotient && kind == BvOp::Sdiv {
        return (0..width)
            .map(|j| {
                let positive = q(aig, sb, negated.bit(j), quotient.bit(j));
                let negative = q(aig, sb, quotient.bit(j), negated.bit(j));
                q(aig, sa, negative, positive)
            })
            .collect();
    }
    let sign = if kind == BvOp::Sdiv {
        if version == Version::QuotientSignA {
            sa
        } else {
            x(aig, sa, sb)
        }
    } else if version == Version::RemainderSignB {
        sb
    } else {
        sa
    };
    let base = Word::new(
        (0..width)
            .map(|j| q(aig, sign, negated.bit(j), word.bit(j)))
            .collect(),
    )
    .unwrap();
    if kind != BvOp::Smod {
        return word_bits(&base);
    }
    let nz = if version == Version::RightNonzero {
        let mut nz = remainder.bit(width - 1);
        for j in (0..width - 1).rev() {
            nz = o(aig, remainder.bit(j), nz);
        }
        nz
    } else {
        let mut nz = remainder.bit(0);
        for j in 1..width {
            nz = o(aig, nz, remainder.bit(j));
        }
        nz
    };
    let different_signs = x(aig, sa, sb);
    let adjust = if version == Version::NoNonzero {
        different_signs
    } else {
        aig.and(different_signs, nz)
    };
    let divisor = if version == Version::AbsoluteDivisorSum {
        &abs_b
    } else {
        b
    };
    let sum = circuits::add(aig, &base, divisor).unwrap();
    (0..width)
        .map(|j| q(aig, adjust, sum.bit(j), base.bit(j)))
        .collect()
}

fn accept_division(aig: &Aig, kind: BvOp, width: u32, operands: &[Word], outputs: &[AigLit]) {
    let (payload, record) = record_from_edges(aig, kind, width, operands, outputs);
    let token = compare_circuit(&payload, &record)
        .unwrap_or_else(|error| panic!("{kind:?} width={width}: {error:?}"));
    assert!(token.matches(&payload, &record));
}

#[test]
fn division_accepts_engine_cells_on_symbolic_and_seeded_records() {
    let mut accepted = 0;
    for width in WIDTHS {
        for kind in KINDS {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let outputs = recipe(&mut aig, kind, &operands, Version::Recipe);
            accept_division(&aig, kind, width, &operands, &outputs);
            accepted += 1;
            for seed in 1..=8 {
                let mut aig = Aig::new();
                let operands = seeded_pair(width, seed * 0x9e3779);
                let outputs = recipe(&mut aig, kind, &operands, Version::Recipe);
                accept_division(&aig, kind, width, &operands, &outputs);
                accepted += 1;
            }
        }
    }
    assert_eq!(accepted, 450);
    println!("division C symbolic_seeded accepted={accepted} of={accepted} widths={WIDTHS:?}");
}

#[derive(Clone, Copy, Debug)]
enum ConstantCase {
    DivisorZero,
    DivisorPowerOfTwo,
    DividendZero,
    BothConstant,
    SameWord,
}

#[test]
fn division_accepts_the_five_named_constant_cases() {
    let named = [
        ConstantCase::DivisorZero,
        ConstantCase::DivisorPowerOfTwo,
        ConstantCase::DividendZero,
        ConstantCase::BothConstant,
        ConstantCase::SameWord,
    ];
    let mut accepted = 0;
    for width in WIDTHS {
        let size = usize::try_from(width).unwrap();
        for kind in KINDS {
            let mut per_kind = 0;
            for case in named {
                let mut aig = Aig::new();
                let mut operands = symbolic(&mut aig, width);
                let zero = Word::new(vec![AigLit::FALSE; size]).unwrap();
                match case {
                    ConstantCase::DivisorZero => operands[1] = zero,
                    ConstantCase::DividendZero => operands[0] = zero,
                    ConstantCase::DivisorPowerOfTwo => {
                        let mut power = vec![AigLit::FALSE; size];
                        power[(size - 1) / 2] = AigLit::TRUE;
                        operands[1] = Word::new(power).unwrap();
                    }
                    ConstantCase::BothConstant => operands = seeded_pair(width, 0xa531),
                    ConstantCase::SameWord => operands[1] = operands[0].clone(),
                }
                let outputs = recipe(&mut aig, kind, &operands, Version::Recipe);
                accept_division(&aig, kind, width, &operands, &outputs);
                per_kind += 1;
                accepted += 1;
            }
            assert_eq!(per_kind, 5);
            println!("division C named kind={kind:?} width={width} accepted={per_kind} of=5 cases={named:?}");
        }
    }
    assert_eq!(accepted, 250);
    println!("division C named accepted={accepted} of={accepted}; combined=700 of=700");
}

#[test]
fn division_engine_cell_recipes_pass_bounded_enumeration() {
    let mut assignments = 0;
    for width in 1..=4 {
        for kind in KINDS {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let outputs = recipe(&mut aig, kind, &operands, Version::Recipe);
            let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
            let token = check_bv_op(&payload, &record).unwrap();
            assert!(token.matches(&payload, &record));
            assignments += token.assignments;
            assert!(compare_circuit(&payload, &record)
                .unwrap()
                .matches(&payload, &record));
        }
    }
    assert_eq!(assignments, 1700);
    println!("division bounded engine_cells assignments={assignments} equal={assignments}");
}

#[test]
fn planted_division_recipes_have_the_expected_verdict_and_function() {
    let versions = [
        (Version::NoTop, BvOp::Udiv, false, false),
        (Version::UncomplementedBorrow, BvOp::Udiv, true, false),
        (Version::AscendingStages, BvOp::Udiv, true, false),
        (Version::NoShift, BvOp::Urem, true, false),
        (Version::SwappedRemainder, BvOp::Urem, true, false),
        (Version::QuotientSignA, BvOp::Sdiv, true, false),
        (Version::RemainderSignB, BvOp::Srem, true, false),
        (Version::NoNonzero, BvOp::Smod, true, false),
        (Version::AbsoluteDivisorSum, BvOp::Smod, true, false),
        (Version::RightNonzero, BvOp::Smod, false, false),
        (Version::ComplementAddNegation, BvOp::Sdiv, false, true),
        (Version::FourSignsQuotient, BvOp::Sdiv, false, false),
        (Version::WiderCore, BvOp::Udiv, false, true),
    ];
    let mut as_expected = 0;
    for (version, kind, changes_function, expect_accepted) in versions {
        let width = 4;
        let mut aig = Aig::new();
        let operands = symbolic(&mut aig, width);
        let outputs = recipe(&mut aig, kind, &operands, version);
        let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
        let verdict = compare_circuit(&payload, &record);
        assert_eq!(verdict.is_ok(), expect_accepted, "{version:?}");
        let witness = semantic_witness(&payload, &record);
        assert_eq!(witness.is_some(), changes_function, "{version:?}");
        println!("division planted version={version:?} kind={kind:?} width={width} accepted={} function_changes={changes_function} witness={witness:?} refusal={:?}", verdict.is_ok(), verdict.err());
        as_expected += 1;
    }
    assert_eq!(as_expected, 13);
    println!("division D planted={as_expected} as_expected={as_expected}");
}

#[test]
fn wider_division_core_is_the_same_reachable_canonical_graph() {
    let mut accepted = 0;
    for width in WIDTHS {
        for kind in KINDS {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let regular = recipe(&mut aig, kind, &operands, Version::Recipe);
            let wider = recipe(&mut aig, kind, &operands, Version::WiderCore);
            assert_eq!(regular, wider, "kind={kind:?} width={width}");
            accept_division(&aig, kind, width, &operands, &wider);
            accepted += 1;
        }
    }
    assert_eq!(accepted, 50);
    println!("division wider_core accepted={accepted} of={accepted} all_result_edges_identical=true widths={WIDTHS:?}");
}

#[test]
fn division_compare_work_and_single_compare_seconds() {
    for width in [32, 64, 100] {
        for kind in KINDS {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let outputs = recipe(&mut aig, kind, &operands, Version::Recipe);
            let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
            // The step count, not the elapsed seconds, carries the headroom: steps do not grow
            // with the machine's load.
            let control = CheckControl::new(&CheckLimits::default());
            let start = Instant::now();
            let (token, steps) =
                measured_compare(&payload, &record, DEFAULT_COMPARE_WORK, &control).unwrap();
            let seconds = start.elapsed().as_secs_f64();
            assert!(token.matches(&payload, &record));
            assert!(steps <= DEFAULT_COMPARE_WORK * 4 / 5);
            if width == 100 {
                let exact =
                    check_bv_op_circuit_controlled(&payload, &record, steps, &control).unwrap();
                assert!(exact.matches(&payload, &record));
                assert!(matches!(
                    check_bv_op_circuit_controlled(&payload, &record, steps - 1, &control),
                    Err(CompareError::Work(_))
                ));
            }
            println!("division cost kind={kind:?} width={width} build={} steps={steps} seconds={seconds:.6} default_steps={DEFAULT_COMPARE_WORK} headroom_fifth=true", if cfg!(debug_assertions) { "debug" } else { "release" });
        }
    }
}

#[test]
fn complement_add_negation_is_the_same_canonical_graph() {
    let mut accepted = 0;
    for width in WIDTHS {
        for kind in [BvOp::Sdiv, BvOp::Srem, BvOp::Smod] {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            for operand in &operands {
                let regular = negate(&mut aig, operand, Version::Recipe);
                let complement_add = negate(&mut aig, operand, Version::ComplementAddNegation);
                assert_eq!(word_bits(&regular), word_bits(&complement_add));
            }
            let regular = recipe(&mut aig, kind, &operands, Version::Recipe);
            let complement_add = recipe(&mut aig, kind, &operands, Version::ComplementAddNegation);
            assert_eq!(regular, complement_add, "kind={kind:?} width={width}");
            accept_division(&aig, kind, width, &operands, &complement_add);
            accepted += 1;
        }
    }
    assert_eq!(accepted, 30);
    println!("division complement_add_negation accepted={accepted} of={accepted} all_result_edges_identical=true widths={WIDTHS:?}");
}
