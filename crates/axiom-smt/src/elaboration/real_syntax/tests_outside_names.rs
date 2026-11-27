use super::*;

const LOGICS: [RealSyntaxLogic; 7] = [
    RealSyntaxLogic::QfLra,
    RealSyntaxLogic::QfUflra,
    RealSyntaxLogic::QfRdl,
    RealSyntaxLogic::QfLia,
    RealSyntaxLogic::QfIdl,
    RealSyntaxLogic::QfUflia,
    RealSyntaxLogic::QfUfidl,
];
// One letter per logic, in `LOGICS` order: O OutsideLogic, U UnknownSymbol, S UnknownSort,
// A Arity, M SortMismatch, D NotDifferenceLogic, P prepared or admitted, ? anything else.
const PINNED: &[(&str, &str, &str, &str)] = &[
    ("Int", "OOOOOOO", "OOOOOOO", "PPPPPPP"),
    ("to_int", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("to_real", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("is_int", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("abs", "OOOPDPD", "OOOOOOO", "SSSSSSS"),
    ("div", "OOOAAAA", "OOOOOOO", "SSSSSSS"),
    ("mod", "OOOAAAA", "OOOOOOO", "SSSSSSS"),
    ("floor", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("ceil", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("round", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("truncate", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("int-to-real", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("forall", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("exists", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("select", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("store", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("Array", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("Float", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("BitVector", "OOOOOOO", "OOOOOOO", "SSSSSSS"),
    ("String", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("Real", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("/", "AAAOOOO", "OOOOOOO", "OOOOOOO"),
    ("^", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("pow", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("const", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("RegLan", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("FloatingPoint", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("BitVec", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("concat", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("extract", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("match", "OOOOOOO", "OOOOOOO", "OOOOOOO"),
    ("lambda", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("bv", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("bvadd", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("fp.", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("fp.add", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("str.", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
    ("str.len", "UUUOOOO", "UUUOOOO", "OOOOOOO"),
];

fn letter(outcome: Result<(), RealSyntaxErrorKind>) -> char {
    match outcome {
        Ok(()) => 'P',
        Err(RealSyntaxErrorKind::OutsideLogic { .. }) => 'O',
        Err(RealSyntaxErrorKind::UnknownSymbol) => 'U',
        Err(RealSyntaxErrorKind::UnknownSort { .. }) => 'S',
        Err(RealSyntaxErrorKind::Arity { .. }) => 'A',
        Err(RealSyntaxErrorKind::SortMismatch { .. }) => 'M',
        Err(RealSyntaxErrorKind::NotDifferenceLogic { .. }) => 'D',
        Err(_) => '?',
    }
}
fn term_letter(env: &RealSyntaxEnvironment, text: &str) -> char {
    letter(match outcome(env, text) {
        RealSyntaxOutcome::Error(error) => Err(error.kind),
        _ => Ok(()),
    })
}
fn sort_letter(env: &RealSyntaxEnvironment, name: &str) -> char {
    let sort = form(name);
    let syntax = Syntax::from_tree(&sort);
    letter(match super::super::heads::sort(syntax.root(), env) {
        Ok(_) => Ok(()),
        Err(RealSyntaxOutcome::Error(error)) => Err(error.kind),
        Err(_) => Err(RealSyntaxErrorKind::MalformedLiteral),
    })
}
fn observed(name: &str) -> (String, String, String) {
    let mut head = String::new();
    let mut atom = String::new();
    let mut sort = String::new();
    for logic in LOGICS {
        let env = environment(logic);
        head.push(term_letter(&env, &format!("({name} x)")));
        atom.push(term_letter(&env, name));
        sort.push(sort_letter(&env, name));
    }
    (head, atom, sort)
}

#[test]
fn pattern_annotations_are_outside_every_arithmetic_logic() {
    let observed: Vec<_> = LOGICS
        .into_iter()
        .map(
            |logic| match outcome(&environment(logic), "(! x :pattern ((f x)))") {
                RealSyntaxOutcome::Error(error) => Some(error.kind),
                _ => None,
            },
        )
        .collect();
    let expected: Vec<_> = LOGICS
        .into_iter()
        .map(|_| {
            Some(RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from(":pattern"),
            })
        })
        .collect();
    assert_eq!(observed, expected, "{LOGICS:?}");
}

#[test]
fn outside_names_keep_their_refusal_kind_in_every_logic() {
    for &(name, head, atom, sort) in PINNED {
        let (h, a, s) = observed(name);
        assert_eq!(
            (h.as_str(), a.as_str(), s.as_str()),
            (head, atom, sort),
            "{name}"
        );
    }
}
