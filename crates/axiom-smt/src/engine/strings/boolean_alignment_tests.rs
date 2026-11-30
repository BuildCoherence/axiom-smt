use super::*;
use crate::engine::strings::boolean::extended_skeleton;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::{CancellationToken, CheckLimits};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn refutes(assertions: &str, control: &CheckControl) -> bool {
    let source = lowered_text(&format!(
        "(declare-const x String)(declare-const y String)(declare-const z String){assertions}"
    ))
    .unwrap();
    let skeleton = extended_skeleton(&source).unwrap();
    let atoms = atoms_of(&skeleton);
    let literals = &skeleton.evidence.roots;
    let support = support(&source, &skeleton, &atoms, literals, &live());
    refuted(&source, &skeleton, &atoms, literals, &support, control)
}

const EQUATIONS: &str = "(assert (= x (str.++ y \"a\")))(assert (= x (str.++ z \"b\")))";

#[test]
fn equal_offsets_carry_distinct_letters_through_a_variable() {
    assert!(refutes(
        &format!("{EQUATIONS}(assert (= (str.len y) (str.len z)))"),
        &live(),
    ));
}

#[test]
fn omitted_alignment_or_equation_is_not_a_conflict() {
    for body in [
        "(assert (= x (str.++ y \"a\")))(assert (= (str.len y) (str.len z)))",
        "(assert (= x (str.++ z \"b\")))(assert (= (str.len y) (str.len z)))",
        "(assert (= x (str.++ y \"a\")))(assert (= x (str.++ \"b\" z)))",
    ] {
        assert!(!refutes(body, &live()), "{body}");
    }
}

#[test]
fn reversed_equations_and_negative_length_comparisons_preserve_their_meaning() {
    assert!(refutes(
        "(assert (= (str.++ y \"a\") x))(assert (= (str.++ \"b\" z) x))\
         (assert (not (> (str.len y) 0)))",
        &live(),
    ));
    assert!(!refutes(
        "(assert (= (str.++ y \"a\") x))(assert (= (str.++ \"b\" z) x))\
         (assert (not (<= (str.len y) 0)))",
        &live(),
    ));
}

#[test]
fn a_negated_equation_supplies_no_character_alignment() {
    assert!(!refutes(
        "(assert (= x (str.++ y \"a\")))(assert (not (= x (str.++ z \"b\"))))\
         (assert (= (str.len y) (str.len z)))",
        &live(),
    ));
}

#[test]
fn word_positions_and_variable_ranges_are_checked() {
    assert!(refutes(
        "(assert (= x (str.++ \"a\" y)))(assert (= x (str.++ z \"b\")))\
         (assert (= (str.len z) 0))",
        &live(),
    ));
    assert!(!refutes(
        "(assert (= x (str.++ \"a\" y)))(assert (= x (str.++ z \"b\")))\
         (assert (= (str.len z) 1))",
        &live(),
    ));
    assert!(!refutes(
        "(assert (= x (str.++ \"a\" y)))(assert (= x (str.++ z \"a\")))\
         (assert (= (str.len z) 0))",
        &live(),
    ));
}

#[test]
fn replay_follows_multiple_equations_and_unicode_positions() {
    assert!(refutes(
        "(assert (= x (str.++ \"\\u{1f600}\" y)))(assert (= z x))\
         (assert (= z (str.++ \"\\u{1f601}\" y)))",
        &live(),
    ));
}

#[test]
fn spent_and_cancelled_replays_never_certify_a_conflict() {
    let body = format!("{EQUATIONS}(assert (= (str.len y) (str.len z)))");
    for work in [0, 1, 8] {
        assert!(!refutes(&body, &live().within_work(work)));
    }
    let token = CancellationToken::new();
    token.cancel();
    assert!(!refutes(
        &body,
        &CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        }),
    ));
}

#[test]
fn large_literal_searches_refuse_within_the_work_bound() {
    let text = format!(
        "(assert (= x \"{}\"))(assert (= x \"{}b\"))",
        "a".repeat(LETTERS + 1),
        "a".repeat(LETTERS),
    );
    assert!(!refutes(&text, &live()));
}

fn extension() -> (Lowered, Skeleton, Skeleton, Vec<Lit>) {
    let source = lowered_text(
        "(declare-const x String)(declare-const y String)(declare-const z String)\
         (assert (= x (str.++ y \"a\")))(assert (= x (str.++ \"b\" z)))",
    )
    .unwrap();
    let initial = extended_skeleton(&source).unwrap();
    let mut grown = initial.clone();
    let condition = Var(grown.variables);
    grown.variables += 1;
    let parsed = lowered_text("(declare-const y String)(assert (= (str.len y) 0))").unwrap();
    let positive = parsed.assertions[0].clone();
    grown.atoms.push(Atom {
        var: condition,
        positive: positive.clone(),
        negative: Some(Form::List(vec![Form::Sym("not".into()), positive])),
        integer: true,
    });
    let clause: Vec<_> = initial
        .evidence
        .roots
        .iter()
        .map(|&l| !l)
        .chain([condition.neg()])
        .collect();
    (source, initial, grown, clause)
}

#[test]
fn extension_admits_only_fresh_integer_meanings_and_keeps_the_initial_meanings() {
    let (source, initial, grown, clause) = extension();
    let admitted = |candidate: &Skeleton| {
        justified_extension(
            &source,
            &initial,
            candidate,
            std::slice::from_ref(&clause),
            &live(),
        )
    };
    assert!(admitted(&grown));

    let mut changed = grown.clone();
    changed.atoms[0].positive = changed.atoms[1].positive.clone();
    assert!(!admitted(&changed));

    let mut changed = grown.clone();
    changed.atoms.last_mut().unwrap().var = initial.atoms[0].var;
    assert!(!admitted(&changed));

    let mut changed = grown.clone();
    changed.atoms.last_mut().unwrap().negative =
        Some(changed.atoms.last().unwrap().positive.clone());
    assert!(!admitted(&changed));

    let mut changed = grown.clone();
    changed.fresh_strings.push("unbound".into());
    assert!(!admitted(&changed));

    let mut changed = grown;
    changed.variables += 1;
    assert!(!admitted(&changed));
}
