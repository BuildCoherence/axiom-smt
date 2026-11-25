use crate::check_control::CheckControl;
use crate::engine::nfa::NfaError;
use crate::regular_language::CodePoint;

use super::driver::STAB_BUDGET;
use super::script::Declined;
use super::stab_cert_format::Certificate;
use super::RegExpr;

#[derive(Clone, Debug)]
pub(super) enum Evidence {
    Different(Vec<CodePoint>),
    Equal {
        forward: Certificate,
        backward: Certificate,
    },
}

fn declined(error: NfaError) -> Declined {
    match error {
        NfaError::Stopped(reason) => Declined::Stopped(reason),
        other => Declined::Outside(format!("regular-language relation: {other:?}")),
    }
}

pub(super) fn produce(
    left: &RegExpr,
    right: &RegExpr,
    control: &CheckControl,
) -> Result<Evidence, Declined> {
    let mut closures = Vec::new();
    for (positive, negative) in [(left, right), (right, left)] {
        let ((word, _, closure), _) = super::stab_lazy::roots_measured(
            &[(positive, true), (negative, false)],
            STAB_BUDGET,
            control,
            false,
        )
        .map_err(declined)?;
        if let Some(word) = word {
            return Ok(Evidence::Different(word));
        }
        closures.push(closure.ok_or("regular-language relation has no closure")?);
    }
    let backward = closures
        .pop()
        .ok_or("missing reverse language difference")?;
    let forward = closures
        .pop()
        .ok_or("missing forward language difference")?;
    Ok(Evidence::Equal { forward, backward })
}

pub(super) fn verify(
    left: &RegExpr,
    right: &RegExpr,
    evidence: &Evidence,
    control: &CheckControl,
) -> Result<bool, Declined> {
    match evidence {
        Evidence::Different(word) => {
            let in_left =
                super::stab_validate::membership_independent(left, word, STAB_BUDGET, control)
                    .map_err(declined)?;
            let in_right =
                super::stab_validate::membership_independent(right, word, STAB_BUDGET, control)
                    .map_err(declined)?;
            if in_left == in_right {
                return Err("regular-language witness does not distinguish the operands".into());
            }
            Ok(false)
        }
        Evidence::Equal { forward, backward } => {
            for (positive, negative, closure) in [(left, right, forward), (right, left, backward)] {
                super::stab_cert::verify_roots_with_allowance(
                    &[(positive, true), (negative, false)],
                    closure,
                    STAB_BUDGET,
                    control,
                    None,
                )
                .map_err(|error| match error {
                    super::stab_cert::Error::Construction(error) => declined(error),
                    super::stab_cert::Error::Refused(reason) => Declined::Outside(format!(
                        "regular-language relation closure refused: {reason:?}"
                    )),
                })?;
            }
            Ok(true)
        }
    }
}

pub(super) fn compare(
    left: &RegExpr,
    right: &RegExpr,
    control: &CheckControl,
) -> Result<bool, Declined> {
    let evidence = produce(left, right, control)?;
    verify(left, right, &evidence, control)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::regular_language::MAX_STRING_CODE_POINT;

    fn control() -> CheckControl {
        CheckControl::new(&CheckLimits::default())
    }

    fn point(value: u32) -> CodePoint {
        CodePoint::new(value).unwrap()
    }

    fn word(text: &str) -> RegExpr {
        RegExpr::ToRe {
            word: text.chars().map(|c| point(u32::from(c))).collect(),
        }
    }

    fn union(left: RegExpr, right: RegExpr) -> RegExpr {
        RegExpr::Union {
            e0: Box::new(left),
            e1: Box::new(right),
        }
    }

    fn difference(left: RegExpr, right: RegExpr) -> RegExpr {
        RegExpr::Diff {
            e0: Box::new(left),
            e1: Box::new(right),
        }
    }

    #[test]
    fn reglan_relation_words_reject_out_of_alphabet_points() {
        let raw = [MAX_STRING_CODE_POINT + 1];
        let word: Option<Vec<CodePoint>> = raw.into_iter().map(CodePoint::new).collect();
        assert!(word.is_none());
        let range = RegExpr::Range {
            lo: point(0),
            hi: point(MAX_STRING_CODE_POINT),
        };
        assert!(compare(&RegExpr::AllChar, &range, &control()).unwrap());
    }

    #[test]
    fn reglan_relation_checks_both_operands_of_a_distinguishing_word() {
        let left = union(word("a"), word("b"));
        let right = union(word("b"), word("a"));
        assert!(verify(
            &left,
            &right,
            &Evidence::Different(vec![point(97)]),
            &control(),
        )
        .is_err());
        assert!(compare(&left, &right, &control()).unwrap());
        assert!(!compare(&word("a"), &word("b"), &control()).unwrap());
    }

    #[test]
    fn reglan_relation_requires_both_difference_closures_in_both_orders() {
        let narrow = word("a");
        let wide = union(word("a"), word("b"));
        let ((_, _, closure), _) = super::super::stab_lazy::roots_measured(
            &[(&narrow, true), (&wide, false)],
            STAB_BUDGET,
            &control(),
            false,
        )
        .unwrap();
        let closure = closure.unwrap();
        let evidence = Evidence::Equal {
            forward: closure.clone(),
            backward: closure,
        };
        for (left, right) in [(&narrow, &wide), (&wide, &narrow)] {
            assert!(verify(left, right, &evidence, &control()).is_err());
            assert!(!compare(left, right, &control()).unwrap());
        }
    }

    #[test]
    fn reglan_relation_closures_bind_to_the_checkers_roots() {
        let evidence = produce(&word("a"), &word("a"), &control()).unwrap();
        assert!(verify(&word("a"), &word("b"), &evidence, &control()).is_err());
        let evidence = produce(&word("a"), &word("b"), &control()).unwrap();
        assert!(verify(&word("b"), &word("b"), &evidence, &control()).is_err());
    }

    #[test]
    fn reglan_relation_ranges_keep_surrogates_and_empty_reversed_bounds() {
        let reversed = RegExpr::Range {
            lo: point(98),
            hi: point(97),
        };
        assert!(compare(&reversed, &RegExpr::None, &control()).unwrap());
        let range = RegExpr::Range {
            lo: point(0xd7ff),
            hi: point(0xe000),
        };
        let ends = union(
            RegExpr::ToRe {
                word: vec![point(0xd7ff)],
            },
            RegExpr::ToRe {
                word: vec![point(0xe000)],
            },
        );
        assert!(!compare(&range, &ends, &control()).unwrap());
        assert!(verify(
            &range,
            &ends,
            &Evidence::Different(vec![point(0xd800)]),
            &control(),
        )
        .is_ok());
    }

    #[test]
    fn reglan_relation_repetition_zero_and_reversed_bounds_are_exact() {
        for expression in [
            RegExpr::Pow {
                exponent: 0,
                base: Box::new(RegExpr::None),
            },
            RegExpr::Loop {
                lower: 0,
                upper: 0,
                base: Box::new(RegExpr::None),
            },
            RegExpr::Star(Box::new(RegExpr::None)),
        ] {
            assert!(compare(&expression, &word(""), &control()).unwrap());
        }
        for expression in [
            RegExpr::Plus(Box::new(RegExpr::None)),
            RegExpr::Loop {
                lower: 2,
                upper: 1,
                base: Box::new(word("a")),
            },
        ] {
            assert!(compare(&expression, &RegExpr::None, &control()).unwrap());
        }
    }

    #[test]
    fn reglan_relation_complement_and_left_folded_difference_are_exact() {
        assert!(compare(
            &RegExpr::Comp(Box::new(RegExpr::None)),
            &RegExpr::All,
            &control(),
        )
        .unwrap());
        assert!(!compare(&RegExpr::All, &RegExpr::AllChar, &control()).unwrap());
        let three = union(union(word("a"), word("b")), word("c"));
        let folded = difference(difference(three, word("a")), word("b"));
        assert!(compare(&folded, &word("c"), &control()).unwrap());
    }

    #[test]
    fn reglan_relation_intersection_concatenation_optional_and_counted_loops() {
        let range = RegExpr::Range {
            lo: point(97),
            hi: point(98),
        };
        let intersection = RegExpr::Inter {
            e0: Box::new(range),
            e1: Box::new(word("b")),
        };
        assert!(compare(&intersection, &word("b"), &control()).unwrap());
        let concatenation = RegExpr::Concat {
            e0: Box::new(word("a")),
            e1: Box::new(word("b")),
        };
        assert!(compare(&concatenation, &word("ab"), &control()).unwrap());
        let optional = RegExpr::Opt(Box::new(word("a")));
        assert!(compare(&optional, &union(word(""), word("a")), &control()).unwrap());
        let counted = RegExpr::Loop {
            lower: 1,
            upper: 2,
            base: Box::new(word("a")),
        };
        assert!(compare(&counted, &union(word("a"), word("aa")), &control()).unwrap());
        let power = RegExpr::Pow {
            exponent: 2,
            base: Box::new(word("a")),
        };
        assert!(compare(&power, &word("aa"), &control()).unwrap());
    }
}
