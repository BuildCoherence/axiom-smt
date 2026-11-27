use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn script(commands: &[SExpr]) -> Script {
    super::super::term::read(&commands.iter().collect::<Vec<_>>(), false).unwrap()
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn a_modulus_candidate_is_available_without_configuration() {
    let commands = forms(
        "(declare-const x Int)(assert (= x 1))\
         (assert (= (mod (* 16 x) 16) 0))",
    );
    let original = script(&commands);
    assert!(candidate(
        &commands.iter().collect::<Vec<_>>(),
        &original,
        false,
        true,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .is_some());
}

#[test]
fn reduced_coefficients_retain_models_of_the_original_commands() {
    for (expression, value) in [
        ("(mod (+ (* 4294967296 x) y) 4294967296)", 7),
        ("(mod (+ (* 17 x) y) 16)", 2),
        ("(mod (+ (* (- 17) x) y) 16)", 12),
        ("(mod (+ (mod (* 17 x) 16) (* 16 y)) 16)", 11),
        ("(mod (* 16 x y) 16)", 0),
        ("(mod (+ (* 16 x) 7) 1)", 0),
    ] {
        let commands = forms(&format!(
            "(declare-const x Int)(declare-const y Int)\
             (assert (= x (- 5)))(assert (= y 7))\
             (assert (= {expression} {value}))"
        ));
        let original = script(&commands);
        let original_roots = original.roots.clone();
        let original_size = original.arena.len();
        let model = checked_candidate(
            &commands.iter().collect::<Vec<_>>(),
            &original,
            false,
            true,
            UnsatEvidenceLevel::Full,
            &control(),
        )
        .unwrap_or_else(|| panic!("no candidate for {expression}"));
        let printed = super::super::model::print(&original, &model).unwrap();
        super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
        assert_eq!(original.roots, original_roots);
        assert_eq!(original.arena.len(), original_size);
    }
}

#[test]
fn proposed_model_must_satisfy_the_original_commands() {
    let commands = forms(
        "(declare-const x Int)(assert (= x 1))\
         (assert (= (mod (* 16 x) 16) 0))",
    );
    let original = script(&commands);
    let different = forms(
        "(declare-const x Int)(assert (= x 2))\
         (assert (= (mod (* 16 x) 16) 0))",
    );
    assert!(checked_candidate(
        &different.iter().collect::<Vec<_>>(),
        &original,
        false,
        true,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .is_none());
}

#[test]
fn refuted_trial_is_not_a_candidate() {
    let commands = forms(
        "(declare-const x Int)(assert (= x 1))\
         (assert (= (mod (* 16 x) 16) 1))",
    );
    let original = script(&commands);
    assert!(checked_candidate(
        &commands.iter().collect::<Vec<_>>(),
        &original,
        false,
        true,
        UnsatEvidenceLevel::Full,
        &control(),
    )
    .is_none());
}

#[test]
fn unsupported_divisors_and_user_functions_are_preserved() {
    for source in [
        "(declare-const x Int)(assert (= (mod (* 16 x) 0) 0))",
        "(declare-const x Int)(assert (= (mod (* 16 x) (- 16)) 0))",
        "(declare-const x Int)(declare-const m Int)(assert (= (mod (* 16 x) m) 0))",
        "(declare-const x Int)(declare-fun |mod| (Int Int) Int)\
         (assert (= (|mod| (* 16 x) 16) 0))",
        "(declare-const x Int)(declare-fun |*| (Int Int) Int)\
         (assert (= (mod (|*| 16 x) 16) 0))",
        "(declare-const x Int)(declare-fun |-| (Int) Int)\
         (assert (= (mod (* (|-| 17) x) 16) 0))",
    ] {
        let commands = forms(source);
        let original = script(&commands);
        assert!(normalized(&original, &control()).is_none(), "{source}");
    }
}

#[test]
fn canceled_normalization_has_no_candidate() {
    let commands = forms("(declare-const x Int)(assert (= (mod (* 16 x) 16) 0))");
    let original = script(&commands);
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(normalized(&original, &control).is_none());
}
