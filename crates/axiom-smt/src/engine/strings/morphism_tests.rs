use super::*;
use crate::engine::strings::driver::{decide_script, ScriptAnswer};
use crate::engine::strings::script::lower_script;
use crate::query::CheckLimits;
use std::rc::Rc;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(left: [&str; 2], right: [&str; 2]) -> String {
    format!(
        r#"(set-logic QF_S)
        (declare-const x String)(declare-const a String)(declare-const b String)
        (declare-const c String)(declare-const d String)
        (assert (str.in_re x (re.+ (re.union (str.to_re "2") (str.to_re "3")))))
        (assert (= a (str.replace_all x "2" "{}")))
        (assert (= b (str.replace_all a "3" "{}")))
        (assert (= c (str.replace_all x "2" "{}")))
        (assert (= d (str.replace_all c "3" "{}")))
        (assert (= b d))(check-sat)"#,
        left[0], left[1], right[0], right[1]
    )
}

#[test]
fn incompatible_first_images_have_checked_refutations() {
    for (left, right) in [(["01", "11"], ["00", "10"]), (["0", "10"], ["11", "00"])] {
        let text = script(left, right);
        let lowered = lower_script(&text, &live()).unwrap();
        assert!(refute(&lowered, &live()).is_some());
        assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Unsat);
    }
}

#[test]
fn erasure_prefixes_and_the_empty_source_block_refutations() {
    for (left, right) in [
        (["0", "1"], ["01", "0"]),
        (["", "1"], ["0", "0"]),
        (["0", "1"], ["0", "0"]),
    ] {
        let lowered = lower_script(&script(left, right), &live()).unwrap();
        assert!(refute(&lowered, &live()).is_none());
    }
    let text = script(["0", "1"], ["1", "0"]).replace("re.+", "re.*");
    let lowered = lower_script(&text, &live()).unwrap();
    assert!(refute(&lowered, &live()).is_none());
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn replacements_compose_in_order_and_constant_aliases_are_bound() {
    let text = script(["3", "0"], ["1", "1"]);
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Unsat);
    let text = text
        .replace(
            "(declare-const a String)",
            "(declare-const p String)(declare-const a String)",
        )
        .replace("(assert (= a", "(assert (= p \"3\"))(assert (= a")
        .replace("x \"2\" \"3\"", "x \"2\" p");
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Unsat);
}

#[test]
fn checker_rejects_missing_derivations_changed_sources_and_conflicts() {
    let text = script(["0", "1"], ["1", "0"]);
    let lowered = lower_script(&text, &live()).unwrap();
    let proof = cert::Proof {
        source: 0,
        steps: vec![(1, false), (2, false), (3, false), (4, false)],
        conflict: 5,
    };
    assert!(cert::check(&lowered, &proof, &live()).is_some());
    let missing = cert::Proof {
        source: 0,
        steps: vec![(1, false), (3, false), (4, false)],
        conflict: 5,
    };
    assert!(cert::check(&lowered, &missing, &live()).is_none());
    for changed in [
        text.replace("re.+", "re.*"),
        text.replace("(assert (= b d))", "(assert (not (= b d)))"),
        text.replace(
            "(str.replace_all x \"2\" \"1\")",
            "(str.replace_all x \"2\" \"0\")",
        ),
        text.replace("(str.to_re \"2\")", "(str.to_re \"22\")"),
        text.replace("(declare-const d String)", "(declare-const d Int)"),
    ] {
        let lowered = lower_script(&changed, &live()).unwrap();
        assert!(
            cert::check(&lowered, &proof, &live()).is_none(),
            "{changed}"
        );
    }
}

#[test]
fn a_conditional_source_is_not_an_assumption() {
    let text = script(["0", "1"], ["1", "0"]).replace(
        "(assert (str.in_re x (re.+ (re.union (str.to_re \"2\") (str.to_re \"3\")))))",
        "(assert (or true (str.in_re x (re.+ (re.union (str.to_re \"2\") (str.to_re \"3\"))))))",
    );
    let lowered = lower_script(&text, &live()).unwrap();
    assert!(refute(&lowered, &live()).is_none());
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn local_work_exhaustion_keeps_the_parent_live() {
    let lowered = lower_script(&script(["0", "1"], ["1", "0"]), &live()).unwrap();
    let parent = live();
    assert!(refute(&lowered, &parent.within_work(1)).is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn changed_expansions_cannot_supply_nonempty_sources() {
    let text = script(["0", "1"], ["1", "0"]);
    let original = text.replace("re.+", "re.*");
    let mut lowered = lower_script(&original, &live()).unwrap();
    lowered.assertions = lower_script(&text, &live()).unwrap().assertions;
    assert!(matches!(
        super::super::decide_lowered(&lowered, &live()).unwrap(),
        ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn prefix_certificates_agree_with_concrete_original_evaluation() {
    use crate::engine::strings::original::{check_originals, OriginalVerdict, ORIGINAL_WORK};

    let lowered = lower_script(&script(["3", "0"], ["1", "1"]), &live()).unwrap();
    assert!(refute(&lowered, &live()).is_some());
    for length in 1..=4 {
        for bits in 0..1 << length {
            let input: String = (0..length)
                .map(|i| if bits & (1 << i) == 0 { '2' } else { '3' })
                .collect();
            let a = input.replace('2', "3");
            let b = a.replace('3', "0");
            let c = input.replace('2', "1");
            let d = c.replace('3', "1");
            let words: Vec<_> = [input, a, b, c, d]
                .iter()
                .map(|s| {
                    s.chars()
                        .map(|c| CodePoint::new(c as u32).unwrap())
                        .collect()
                })
                .collect();
            assert_eq!(
                check_originals(&lowered, &words, &live(), ORIGINAL_WORK),
                OriginalVerdict::Vetoed("the original assertion 5 is false".into())
            );
        }
    }
}
