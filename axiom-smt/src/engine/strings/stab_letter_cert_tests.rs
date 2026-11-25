//! The rewrite's checker re-reads only the cited atoms, refuses each malformed
//! citation by name, and refutes exactly the memberships it derives.

use super::super::stab::{Answer, IncompleteReason};
use super::super::stab_cert::Failure;
use super::super::stab_letter::{certify_empty, decide, LetterSystem};
use super::super::stab_letter_reader::read;
use super::*;
use crate::check_control::CheckControl;
use crate::engine::nfa::NfaBudget;
use crate::query::CheckLimits;

/// The source `y`, the chain `y -u/A-> y1 -a/T-> x`, the pin `x = target`,
/// the needle pin `z = needle` and `(str.contains y z)`: atoms 0 to 4.
fn script(target: &str, needle: &str) -> String {
    format!("(set-logic QF_S)\n(declare-const y String)\n(declare-const y1 String)\n(declare-const x String)\n(declare-const z String)\n(assert (= y1 (str.replace_all y \"u\" \"A\")))\n(assert (= x (str.replace_all y1 \"a\" \"T\")))\n(assert (= x \"{target}\"))\n(assert (= z \"{needle}\"))\n(assert (str.contains y z))\n")
}

fn letters(text: &str) -> CodePoint {
    let mut chars = text.chars();
    let c = chars.next().unwrap();
    assert!(chars.next().is_none());
    CodePoint::new(u32::from(c)).unwrap()
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn budget() -> NfaBudget {
    NfaBudget::new(200_000, 800_000, 10_000)
}

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn refused(system: &LetterSystem) -> LetterFailure {
    derive(&system.declarations, &system.assertions, &system.rewrite).unwrap_err()
}

fn literal(text: &str) -> Form {
    Form::Str(word(text))
}

/// The producer's memberships from altered chain, target or needle inputs.
fn produced(steps: &[(&str, &str)], target: &str, needle: &str) -> Vec<Membership> {
    let steps: Vec<_> = steps
        .iter()
        .map(|(from, to)| (letters(from), letters(to)))
        .collect();
    inverse_memberships(0, &steps, &word(target), &word(needle))
}

#[test]
fn the_reader_cites_the_original_atoms() {
    let system = read(&script("TTT", "u")).unwrap();
    assert_eq!(
        system.rewrite,
        LetterRewrite {
            source: 0,
            chain: vec![0, 1],
            pin: 2,
            containment: 4,
            needle_pin: Some(3),
        }
    );
}

#[test]
fn the_checker_derives_the_producers_memberships_from_the_atoms() {
    let system = read(&script("TTT", "u")).unwrap();
    let derived = derive(&system.declarations, &system.assertions, &system.rewrite).unwrap();
    assert_eq!(derived.nvars, 4);
    assert!(derived.equations.is_empty());
    let shape = |ms: &[Membership]| -> Vec<(u32, u32, bool, RegExpr)> {
        ms.iter()
            .map(|m| (m.idx, m.var, m.positive, m.expr.clone()))
            .collect()
    };
    assert_eq!(
        shape(&derived.memberships),
        shape(&produced(&[("u", "A"), ("a", "T")], "TTT", "u"))
    );
}

#[test]
fn a_preimage_class_holds_every_letter_mapped_onto_the_target_letter() {
    let memberships = produced(&[("u", "A"), ("a", "T")], "TA", "");
    let class = |letters: &[&str]| {
        letters
            .iter()
            .map(|l| RegExpr::ToRe { word: word(l) })
            .reduce(|e0, e1| RegExpr::Union {
                e0: Box::new(e0),
                e1: Box::new(e1),
            })
            .unwrap()
    };
    assert_eq!(
        memberships[0].expr,
        RegExpr::Concat {
            e0: Box::new(class(&["T", "a"])),
            e1: Box::new(class(&["A", "u"])),
        }
    );
    // A pattern letter mapped away is not its own preimage, and a letter
    // without a preimage is the empty language.
    assert_eq!(
        produced(&[("u", "A"), ("A", "T")], "A", "")[0].expr,
        RegExpr::None
    );
    assert_eq!(
        produced(&[("u", "A")], "", "")[0].expr,
        RegExpr::ToRe { word: Vec::new() }
    );
}

#[test]
fn a_long_target_nests_logarithmically() {
    fn depth(expr: &RegExpr) -> usize {
        match expr {
            RegExpr::Concat { e0, e1 } => 1 + depth(e0).max(depth(e1)),
            _ => 0,
        }
    }
    let memberships = produced(&[("u", "A")], &"T".repeat(1 << 12), "");
    assert_eq!(depth(&memberships[0].expr), 12);
}

#[test]
fn the_needle_membership_holds_the_needle_anywhere() {
    assert_eq!(
        produced(&[("u", "A")], "", "ua")[1].expr,
        RegExpr::Concat {
            e0: Box::new(RegExpr::All),
            e1: Box::new(RegExpr::Concat {
                e0: Box::new(RegExpr::ToRe { word: word("ua") }),
                e1: Box::new(RegExpr::All),
            }),
        }
    );
}

#[test]
fn atoms_in_either_orientation_are_read() {
    let text = script("TTT", "u")
        .replace(
            "(= y1 (str.replace_all y \"u\" \"A\"))",
            "(= (str.replace_all y \"u\" \"A\") y1)",
        )
        .replace("(= x \"TTT\")", "(= \"TTT\" x)")
        .replace("(= z \"u\")", "(= \"u\" z)");
    let system = read(&text).unwrap();
    let derived = derive(&system.declarations, &system.assertions, &system.rewrite).unwrap();
    let forward = read(&script("TTT", "u")).unwrap();
    let expected = derive(&forward.declarations, &forward.assertions, &forward.rewrite).unwrap();
    let exprs =
        |s: &System| -> Vec<RegExpr> { s.memberships.iter().map(|m| m.expr.clone()).collect() };
    assert_eq!(exprs(&derived), exprs(&expected));
    assert!(matches!(
        decide(&system, budget(), &live()).unwrap(),
        Answer::Unsat {
            membership_certificate: Some(_),
            ..
        }
    ));
}

#[test]
fn an_index_outside_the_assertions_is_refused() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.chain[1] = 5;
    assert_eq!(refused(&system), LetterFailure::Atom);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.containment = u32::MAX;
    assert_eq!(refused(&system), LetterFailure::Atom);
}

#[test]
fn the_source_and_every_chain_variable_are_declared_strings() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.declarations[0].sort = Form::Sym("Int".into());
    assert_eq!(refused(&system), LetterFailure::Variable);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.declarations[1].sort = Form::Sym("Int".into());
    assert_eq!(refused(&system), LetterFailure::Variable);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.source = 4;
    assert_eq!(refused(&system), LetterFailure::Variable);
}

#[test]
fn an_empty_or_longer_pattern_or_replacement_is_refused() {
    for (argument, text) in [(2, ""), (3, ""), (2, "ua"), (3, "AT")] {
        let mut system = read(&script("TTT", "u")).unwrap();
        let Form::List(atom) = &mut system.assertions[0] else {
            panic!("a chain atom");
        };
        let Form::List(replaced) = &mut atom[2] else {
            panic!("a replacement");
        };
        replaced[argument] = literal(text);
        assert_eq!(refused(&system), LetterFailure::Replacement, "{text:?}");
    }
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.chain[0] = 2;
    assert_eq!(refused(&system), LetterFailure::Replacement);
}

#[test]
fn a_broken_or_empty_chain_is_refused() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.chain.reverse();
    assert_eq!(refused(&system), LetterFailure::Chain);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.chain.clear();
    assert_eq!(refused(&system), LetterFailure::Chain);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.source = 3;
    assert_eq!(refused(&system), LetterFailure::Chain);
}

#[test]
fn a_pin_of_another_variable_or_not_a_word_is_refused() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.pin = 3;
    assert_eq!(refused(&system), LetterFailure::Pin);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.pin = 1;
    assert_eq!(refused(&system), LetterFailure::Pin);
}

#[test]
fn a_containment_not_on_the_source_is_refused() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.containment = 2;
    assert_eq!(refused(&system), LetterFailure::Containment);
    let mut system = read(&script("TTT", "u")).unwrap();
    let Form::List(atom) = &mut system.assertions[4] else {
        panic!("the containment atom");
    };
    atom.swap(1, 2);
    assert_eq!(refused(&system), LetterFailure::Containment);
}

#[test]
fn the_needle_pin_pins_the_containments_needle_variable() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.needle_pin = Some(2);
    assert_eq!(refused(&system), LetterFailure::Needle);
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.needle_pin = None;
    assert_eq!(refused(&system), LetterFailure::Needle);
    let mut system = read(&script("TTT", "u")).unwrap();
    let Form::List(atom) = &mut system.assertions[4] else {
        panic!("the containment atom");
    };
    atom[2] = literal("u");
    assert_eq!(refused(&system), LetterFailure::Needle);
    system.rewrite.needle_pin = None;
    assert!(derive(&system.declarations, &system.assertions, &system.rewrite).is_ok());
}

#[test]
fn an_empty_inverse_is_unsat_with_the_rewrite_on_its_certificate() {
    for (target, needle) in [("u", ""), ("TTT", "u"), ("A", "uu")] {
        let system = read(&script(target, needle)).unwrap();
        let Answer::Unsat {
            membership_certificate: Some(checked),
            ..
        } = decide(&system, budget(), &live()).unwrap()
        else {
            panic!("a certified UNSAT for {target} {needle}");
        };
        assert_eq!(checked.rewrite(), Some(&system.rewrite));
    }
}

#[test]
fn a_membership_certificate_carries_no_rewrite() {
    let system = super::super::stab_reader::read_text(
        "(set-logic QF_S) (declare-fun x () String) (assert (str.in_re x re.none)) (check-sat)",
    )
    .unwrap();
    let Answer::Unsat {
        membership_certificate: Some(checked),
        ..
    } = super::super::stab::decide_system(&system, budget(), &live()).unwrap()
    else {
        panic!("a certified membership UNSAT");
    };
    assert_eq!(checked.rewrite(), None);
}

/// The answer for the producer's memberships `faulty` on these inputs: the
/// checker re-derives its own, so the closure is refused, and the inputs
/// stay Incomplete.
fn planted(text: &str, faulty: Vec<Membership>) -> Answer {
    let system = read(text).unwrap();
    assert!(matches!(
        decide(&system, budget(), &live()).unwrap(),
        Answer::Unsat {
            membership_certificate: Some(_),
            ..
        }
    ));
    certify_empty(&system, faulty, budget(), &live()).unwrap()
}

#[test]
fn an_altered_letter_map_is_refused() {
    // a maps to G instead of T: the preimage of TTT loses a, and stays empty
    // of u, so the producer finds a closure for the wrong language.
    let answer = planted(
        &script("TTT", "u"),
        produced(&[("u", "A"), ("a", "G")], "TTT", "u"),
    );
    assert!(
        matches!(
            answer,
            Answer::Incomplete(IncompleteReason::CertificateRecheck(Failure::Source))
        ),
        "{answer:?}"
    );
}

#[test]
fn a_dropped_needle_is_refused() {
    let answer = planted(
        &script("u", "a"),
        produced(&[("u", "A"), ("a", "T")], "u", ""),
    );
    assert!(
        matches!(
            answer,
            Answer::Incomplete(IncompleteReason::CertificateRecheck(Failure::Source))
        ),
        "{answer:?}"
    );
    // Where the dropped needle leaves a word, no certificate is produced and
    // the closure is published as unchecked.
    let answer = planted(
        &script("TTT", "u"),
        produced(&[("u", "A"), ("a", "T")], "TTT", ""),
    );
    assert!(
        matches!(
            super::super::stab::certified_only(answer),
            Answer::Incomplete(IncompleteReason::UncheckedClosure(
                super::super::stab::ClosureKind::EmptyVariable
            ))
        ),
        "the producer's word leaves the closure unchecked"
    );
}

#[test]
fn a_wrong_target_word_is_refused() {
    let answer = planted(
        &script("TTT", "u"),
        produced(&[("u", "A"), ("a", "T")], "TTG", "u"),
    );
    assert!(
        matches!(
            answer,
            Answer::Incomplete(IncompleteReason::CertificateRecheck(Failure::Source))
        ),
        "{answer:?}"
    );
}

#[test]
fn a_refused_citation_is_an_incomplete_naming_it() {
    let mut system = read(&script("TTT", "u")).unwrap();
    system.rewrite.needle_pin = None;
    assert!(matches!(
        decide(&system, budget(), &live()).unwrap(),
        Answer::Incomplete(IncompleteReason::LetterRewrite(LetterFailure::Needle))
    ));
}

#[test]
fn every_certified_inverse_agrees_with_the_inverse_search() {
    // Over small targets and needles on the alphabet of the chain, a certified
    // UNSAT appears exactly where the kernel's inverse is empty.
    let alphabet = ["u", "a", "A", "T"];
    let mut words = vec![String::new()];
    for _ in 0..2 {
        let longer: Vec<String> = words
            .iter()
            .flat_map(|w| alphabet.iter().map(move |l| format!("{w}{l}")))
            .collect();
        words.extend(longer);
    }
    words.sort();
    words.dedup();
    for target in &words {
        for needle in &words {
            let system = read(&script(target, needle)).unwrap();
            let answer = decide(&system, budget(), &live()).unwrap();
            match answer {
                Answer::Sat { .. } => {}
                Answer::Unsat {
                    membership_certificate: Some(_),
                    ..
                } => {}
                other => panic!("{target} {needle}: {other:?}"),
            }
        }
    }
}
