use super::*;
use crate::engine::strings::original::check_values;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn source(first: &str, second: &str) -> (Lowered, Deferred) {
    let lowered = lowered_text(&format!(
        "(declare-const x String)(declare-const a String)(declare-const b String)\
         (declare-const c String)(declare-const d String)\
         (assert (= x (str.++ a \"{first}\" b)))\
         (assert (= x (str.++ c \"{second}\" d)))\
         (assert (= (str.len x) 2))"
    ))
    .unwrap();
    let index = lowered
        .declarations
        .iter()
        .enumerate()
        .map(|(i, declaration)| (declaration.name.as_str(), i as u32))
        .collect();
    let mut equations = Vec::new();
    let mut forms = Vec::new();
    for assertion in &lowered.assertions[..2] {
        let (left, right) = sides(assertion).unwrap();
        let (mut lhs, mut rhs) = (Vec::new(), Vec::new());
        pieces(left, &index, &mut lhs).unwrap();
        pieces(right, &index, &mut rhs).unwrap();
        forms.push(Form::List(vec![
            Form::Sym("=".into()),
            length_term(&lhs, &lowered.declarations),
            length_term(&rhs, &lowered.declarations),
        ]));
        equations.push((lhs, rhs));
    }
    forms.push(lowered.assertions[2].clone());
    let deferred = Deferred {
        strings: lowered.declarations.clone(),
        ints: Vec::new(),
        forms,
        equations,
        constrained: vec![false; 5],
        fresh: vec![CodePoint::new(u32::from('z')).unwrap()],
        policy: IntegerPolicy::LeastFill,
        failed: (0, 2),
    };
    (lowered, deferred)
}

#[test]
fn literal_positions_build_one_consistent_source_word() {
    for (first, second) in [("a", "b"), ("\\u{3bb}", "\\u{df}")] {
        let (lowered, deferred) = source(first, second);
        let control = live();
        let mut judged = 0;
        let result = deferred.recover(&control, |values| {
            judged += 1;
            let values = values
                .into_iter()
                .map(|(_, value)| value)
                .collect::<Vec<_>>();
            check_values(&lowered, &values, &control, super::BUDGETS.recheck)
        });
        assert_eq!(result, Some(Recovery::Sat));
        assert_eq!(judged, 1);
    }
}

#[test]
fn literal_positions_never_accept_a_vetoed_candidate() {
    let (_, deferred) = source("a", "b");
    let mut judged = 0;
    assert_eq!(
        recover(&deferred, &live(), &mut |_| {
            judged += 1;
            OriginalVerdict::Vetoed("false original assertion".into())
        }),
        None
    );
    assert!(judged > 0 && judged <= MODELS);
}

#[test]
fn literal_positions_keep_forced_letters_outside_excluded_substrings() {
    let (_, mut deferred) = source("a", "b");
    let form = lowered_text(
        "(declare-const a String)\
         (assert (not (str.in_re a (re.++ re.all (str.to_re \"b\") re.all))))",
    )
    .unwrap()
    .assertions
    .remove(0);
    deferred.forms.push(form);
    deferred.constrained[1] = true;
    let lowered = lowered_text(
        "(declare-const x String)(declare-const a String)(declare-const b String)\
         (declare-const c String)(declare-const d String)\
         (assert (= x (str.++ a \"a\" b)))\
         (assert (= x (str.++ c \"b\" d)))\
         (assert (= (str.len x) 2))(assert (not (str.contains a \"b\")))",
    )
    .unwrap();
    let control = live();
    let mut judged = 0;
    assert_eq!(
        recover(&deferred, &control, &mut |values| {
            judged += 1;
            let values = values
                .into_iter()
                .map(|(_, value)| value)
                .collect::<Vec<_>>();
            check_values(&lowered, &values, &control, super::BUDGETS.recheck)
        }),
        Some(Recovery::Sat)
    );
    assert_eq!(judged, 1);
}

#[test]
fn singleton_exclusions_allow_longer_words_containing_the_letter() {
    let (_, mut deferred) = source("c", "b");
    let lowered = lowered_text(
        "(declare-const x String)(declare-const a String)(declare-const b String)\
         (declare-const c String)(declare-const d String)\
         (assert (= x (str.++ a \"c\" b)))\
         (assert (= x (str.++ c \"b\" d)))\
         (assert (= (str.len x) 4))(assert (= (str.len a) 2))\
         (assert (= (str.len c) 0))(assert (not (str.in_re a (str.to_re \"b\"))))",
    )
    .unwrap();
    deferred.forms.truncate(2);
    deferred.forms.extend_from_slice(&lowered.assertions[2..]);
    deferred.constrained[1] = true;
    let control = live();
    assert_eq!(
        recover(&deferred, &control, &mut |values| {
            let values = values
                .into_iter()
                .map(|(_, value)| value)
                .collect::<Vec<_>>();
            check_values(&lowered, &values, &control, super::BUDGETS.recheck)
        }),
        Some(Recovery::Sat)
    );
}

#[test]
fn literal_positions_keep_one_source_coordinate_across_nested_definitions() {
    let (_, mut deferred) = source("a", "b");
    deferred.equations.push((
        vec![Piece::Var(1)],
        vec![
            Piece::Var(3),
            Piece::Word(vec![CodePoint::new(0x3bb).unwrap()]),
        ],
    ));
    let conditions = conditions(
        &deferred.strings,
        &deferred.equations,
        &deferred.forms,
        &live(),
    )
    .unwrap();
    assert_eq!(conditions, vec![Form::Sym("false".into())]);
}

#[test]
fn literal_positions_private_contradictions_produce_no_answer() {
    let (_, mut deferred) = source("a", "b");
    deferred.equations = ["a", "b"]
        .map(|text| {
            (
                vec![Piece::Var(0)],
                vec![Piece::Word(
                    text.chars()
                        .map(|c| CodePoint::new(u32::from(c)).unwrap())
                        .collect(),
                )],
            )
        })
        .into();
    let mut judged = false;
    assert_eq!(
        recover(&deferred, &live(), &mut |_| {
            judged = true;
            OriginalVerdict::True
        }),
        None
    );
    assert!(!judged);
}

#[test]
fn literal_positions_preserve_distinct_sources_and_stop_bounds() {
    let (_, mut deferred) = source("a", "b");
    deferred.equations[1].0 = vec![Piece::Var(4)];
    assert!(conditions(
        &deferred.strings,
        &deferred.equations,
        &deferred.forms,
        &live()
    )
    .unwrap()
    .is_empty());
    let parent = live();
    let stopped = Rc::new(parent.within_work(0));
    assert_eq!(
        recover(&deferred, &stopped, &mut |_| panic!("no candidate")),
        None
    );
    assert!(stopped.work_exhausted());
    assert_eq!(parent.poll(), Ok(()));
    let declaration = deferred.strings[0].clone();
    deferred.strings.resize(VARIABLES + 1, declaration);
    assert!(conditions(
        &deferred.strings,
        &deferred.equations,
        &deferred.forms,
        &parent
    )
    .is_none());
}

#[test]
fn literal_positions_stop_unfolding_cycles_and_keep_repeated_offsets() {
    let (_, mut deferred) = source("a", "b");
    deferred
        .equations
        .push((vec![Piece::Var(0)], vec![Piece::Var(0)]));
    assert!(conditions(
        &deferred.strings,
        &deferred.equations,
        &deferred.forms,
        &live()
    )
    .is_some());
    let mut offset = Offset::default();
    offset.advance(&Piece::Var(1)).unwrap();
    offset.advance(&Piece::Var(1)).unwrap();
    offset
        .advance(&Piece::Word(vec![CodePoint::new(0x3bb).unwrap()]))
        .unwrap();
    let known = known_values(
        &deferred.strings,
        &[],
        &[0, 3, 0, 0, 0].map(ExactInteger::from),
    );
    let comparison = Form::List(vec![
        Form::Sym("=".into()),
        offset.form(&deferred.strings).unwrap(),
        Form::Num("7".into()),
    ]);
    assert_eq!(comparison_value(&comparison, &known), Some(true));
}

#[test]
fn literal_positions_decline_oversized_expansions_and_condition_sets() {
    let (_, mut deferred) = source("a", "b");
    deferred.equations = vec![(
        vec![Piece::Var(0)],
        vec![Piece::Word(vec![
            CodePoint::new(97).unwrap();
            OCCURRENCES + 1
        ])],
    )];
    assert!(conditions(&deferred.strings, &deferred.equations, &[], &live()).is_none());

    deferred.strings = (0..71)
        .map(|i| Declaration {
            name: format!("x{i}"),
            sort: Form::Sym("String".into()),
        })
        .collect();
    deferred.equations = (1..71)
        .map(|i| {
            (
                vec![Piece::Var(0)],
                vec![
                    Piece::Var(i),
                    Piece::Word(vec![CodePoint::new(0x1000 + i).unwrap()]),
                ],
            )
        })
        .collect();
    assert!(conditions(&deferred.strings, &deferred.equations, &[], &live()).is_none());
}
