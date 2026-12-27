use super::*;
use crate::query::{CancellationToken, CheckLimits};

/// The colour of every named term of `source`'s list colouring, by name.
fn colours(source: &str) -> FxHashMap<String, usize> {
    let (input, _) = super::super::input_for_test(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let found = colouring(&input, &control).unwrap();
    let terms: Vec<_> = found.iter().map(|&(term, _)| term).collect();
    let mut unique = terms.clone();
    unique.sort_unstable();
    unique.dedup();
    assert_eq!(unique.len(), terms.len(), "a term coloured twice");
    found
        .into_iter()
        .filter_map(|(id, colour)| {
            let Operator::Apply(declaration) = input.term(id).operator else {
                return None;
            };
            let name = input.context.declaration(declaration).unwrap().name;
            let arguments = &input.term(id).arguments;
            let name = match arguments[..] {
                [] => name.to_string(),
                [argument] => {
                    let Operator::Apply(inner) = input.term(argument).operator else {
                        return None;
                    };
                    // Constructor names carry the context's disambiguating suffix.
                    let inner = input.context.declaration(inner).unwrap().name;
                    format!("{name} {}", inner.split('!').next().unwrap())
                }
                _ => return None,
            };
            Some((name, colour))
        })
        .collect()
}

/// The colour of the named term.
fn of(found: &FxHashMap<String, usize>, name: &str) -> usize {
    *found
        .get(name)
        .unwrap_or_else(|| panic!("{name} uncoloured: {found:?}"))
}

const UNIT3: &str = "(declare-datatype Unit ((u0) (u1) (u2)))";

#[test]
fn colours_kept_apart_terms_within_their_pins_and_lists() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (declare-const c Unit) \
         (declare-const d Unit) (assert (= a u0)) (assert (or (= b u0) (= b u1))) \
         (assert (= u2 d)) (assert (distinct a b c)) (assert (not (= a d))) \
         (assert (distinct b d))"
    ));
    assert_eq!(of(&found, "a"), 0);
    assert_eq!(of(&found, "b"), 1);
    assert_eq!(of(&found, "c"), 2);
    assert_eq!(of(&found, "d"), 2);
}

#[test]
fn colours_each_term_away_from_constructors_it_is_kept_apart_from() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (assert (distinct a u0)) (assert (not (= u1 a)))"
    ));
    assert_eq!(of(&found, "a"), 2);
}

#[test]
fn colours_the_term_with_fewest_colours_left_first() {
    // A path c - a - b with b pinned to u1 and a kept to u0 or u1: a pass in order would give c
    // the first colour and leave a nothing; b and then a, with fewer colours left, go first.
    let found = colours(
        "(declare-datatype Unit ((u0) (u1))) (declare-const c Unit) (declare-const a Unit) \
         (declare-const b Unit) (assert (distinct c a)) (assert (distinct a b)) \
         (assert (= b u1)) (assert (or (= a u0) (= a u1)))",
    );
    assert_eq!(
        (of(&found, "a"), of(&found, "b"), of(&found, "c")),
        (0, 1, 1)
    );
}

#[test]
fn repairs_a_greedy_dead_end_with_three_colours() {
    // Every edge crosses residue classes modulo three. Most-constrained
    // first can still leave the last vertex adjacent to all three colours.
    let edges = [
        (4, 6),
        (2, 4),
        (2, 3),
        (1, 3),
        (3, 5),
        (5, 6),
        (0, 2),
        (4, 5),
        (1, 6),
        (0, 4),
        (0, 1),
    ];
    let mut source = String::from(UNIT3);
    for v in 0..7 {
        source.push_str(&format!(" (declare-const v{v} Unit)"));
    }
    for (a, b) in edges {
        source.push_str(&format!(" (assert (distinct v{a} v{b}))"));
    }
    let found = colours(&source);
    assert_eq!(found.len(), 7);
    for (a, b) in edges {
        assert_ne!(of(&found, &format!("v{a}")), of(&found, &format!("v{b}")));
    }
}

#[test]
fn leaves_a_sort_uncoloured_when_a_term_has_no_colour_left() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (declare-const c Unit) \
         (declare-const d Unit) (assert (distinct a b c d))"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn leaves_a_sort_uncoloured_when_a_list_is_exhausted() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (assert (distinct a b)) \
         (assert (= a u0)) (assert (or (= b u0) (= b u0)))"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn intersects_every_pin_and_list_of_a_term() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (assert (distinct a b)) \
         (assert (or (= a u0) (= a u2))) (assert (or (= a u1) (= a u2)))"
    ));
    assert_eq!(of(&found, "a"), 2);
}

#[test]
fn reads_a_list_past_its_false_cases() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (assert (distinct a b)) \
         (assert (or false (= a u2) false))"
    ));
    assert_eq!((of(&found, "a"), of(&found, "b")), (2, 0));
}

#[test]
fn colours_nothing_in_a_script_with_a_disjunction_over_two_terms() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (assert (distinct a b)) \
         (assert (or (= a u2) (= b u2)))"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn colours_nothing_in_a_script_with_another_assertion() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (declare-const p Bool) \
         (assert (distinct a b)) (assert p)"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn colours_nothing_in_a_script_with_an_equality_between_terms() {
    let found = colours(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (declare-const c Unit) \
         (assert (distinct a b)) (assert (= a c))"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn colours_no_sort_with_a_constructor_field() {
    let found = colours(
        "(declare-datatype Box ((none) (some (val Bool)))) (declare-const a Box) \
         (declare-const b Box) (assert (distinct a b))",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn colours_uninterpreted_applications_over_another_enumeration() {
    let found = colours(
        "(declare-datatype Place ((p0) (p1) (p2))) (declare-datatype Unit ((u0) (u1))) \
         (declare-fun u (Place) Unit) (assert (= (u p0) u0)) (assert (distinct (u p0) (u p1))) \
         (assert (distinct (u p1) (u p2)))",
    );
    assert_eq!(
        (of(&found, "u p0"), of(&found, "u p1"), of(&found, "u p2")),
        (0, 1, 0),
        "{found:?}"
    );
    assert!(!found.contains_key("p0"), "{found:?}");
}

#[test]
fn colours_nothing_when_one_sort_has_no_colouring() {
    let found = colours(&format!(
        "{UNIT3} (declare-datatype Two ((t0) (t1))) (declare-const a Unit) \
         (declare-const b Unit) (declare-const x Two) (declare-const y Two) \
         (declare-const z Two) (assert (distinct a b)) (assert (distinct x y z))"
    ));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn colours_every_enumeration_sort_of_the_script() {
    let found = colours(&format!(
        "{UNIT3} (declare-datatype Two ((t0) (t1))) (declare-const a Unit) \
         (declare-const b Unit) (declare-const x Two) (declare-const y Two) \
         (assert (distinct a b)) (assert (distinct x y)) (assert (= y t0))"
    ));
    assert_eq!((of(&found, "a"), of(&found, "b")), (0, 1));
    assert_eq!((of(&found, "x"), of(&found, "y")), (1, 0));
}

#[test]
fn stops_when_the_check_is_stopped() {
    let (input, _) = super::super::input_for_test(&format!(
        "{UNIT3} (declare-const a Unit) (declare-const b Unit) (assert (distinct a b))"
    ))
    .unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(colouring(&input, &control).is_err());
}
