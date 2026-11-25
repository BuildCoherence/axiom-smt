use std::collections::{HashMap, HashSet};

use crate::command::execute;
use crate::definition::{DefinitionError, DefinitionErrorKind};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use crate::session::{InternalArrayElaborationError, Session};
use crate::term::{Declaration, Operator, Sort, Term};

use super::reference_table::{self as table, Problem};
use super::ArrayRoles;

struct Original {
    session: Session,
    sorts: Vec<(String, Sort)>,
    declarations: Vec<(String, Declaration)>,
    assertions: Vec<Term>,
}

fn text(form: &SExpr) -> &str {
    let SExprKind::Atom(token) = &form.kind else {
        panic!("an atom is required")
    };
    &token.text
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("array-reference.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return forms,
            ReadOutcome::NeedMore => panic!("the fixture is complete"),
        }
    }
}

fn original(source: &str) -> Result<Original, InternalArrayElaborationError> {
    let mut output = Original {
        session: Session::new(),
        sorts: Vec::new(),
        declarations: Vec::new(),
        assertions: Vec::new(),
    };
    for form in forms(source) {
        let SExprKind::List(items) = &form.kind else {
            panic!("the fixture contains commands")
        };
        match text(&items[0]) {
            "set-logic" | "set-info" | "check-sat" | "exit" => {}
            "declare-sort" => {
                let name = text(&items[1]).to_owned();
                execute(&mut output.session, form, CheckLimits::default()).unwrap();
                let sort = output.session.lookup_sort(&name).unwrap();
                output.sorts.push((name, sort));
            }
            "declare-const" | "declare-fun" => {
                let name = text(&items[1]).to_owned();
                let (argument_forms, result_form) = if text(&items[0]) == "declare-const" {
                    (&[][..], &items[2])
                } else {
                    let SExprKind::List(arguments) = &items[2].kind else {
                        panic!("the fixture declaration has an argument list")
                    };
                    (arguments.as_slice(), &items[3])
                };
                let arguments = argument_forms
                    .iter()
                    .map(|sort| {
                        output
                            .session
                            .elaborate_array_sort_for_test(sort.clone())
                            .unwrap()
                    })
                    .collect::<Vec<_>>();
                let result = output
                    .session
                    .elaborate_array_sort_for_test(result_form.clone())
                    .unwrap();
                let declaration = output.session.declare(&name, &arguments, result).unwrap();
                output.declarations.push((name, declaration));
            }
            "assert" => {
                let elaborated = output
                    .session
                    .elaborate_array_term_for_test(items[1].clone())?;
                output.assertions.push(elaborated.term);
            }
            command => panic!("unexpected fixture command {command}"),
        }
    }
    Ok(output)
}

fn compare_original(
    original: &Original,
    abstract_problem: &Problem,
    abstract_roles: &[ArrayRoles],
) {
    let session = &original.session;
    let context = &abstract_problem.context;
    let mut sorts = HashMap::from([(session.bool_sort(), context.bool_sort())]);
    for (name, sort) in &original.sorts {
        assert!(sorts
            .insert(*sort, *abstract_problem.sorts.get(name).unwrap())
            .is_none());
    }
    let mut declarations = HashMap::new();
    let mut pending = session.array_roles().collect::<Vec<_>>();
    assert_eq!(pending.len(), abstract_roles.len());
    while !pending.is_empty() {
        let before = pending.len();
        pending.retain(|roles| {
            let (Some(index), Some(element)) = (sorts.get(&roles.index), sorts.get(&roles.element))
            else {
                return true;
            };
            let matching = abstract_roles
                .iter()
                .filter(|reference| reference.index == *index && reference.element == *element)
                .collect::<Vec<_>>();
            assert_eq!(
                matching.len(),
                1,
                "one role per index and element sort pair"
            );
            let reference = matching[0];
            assert!(sorts.insert(roles.array, reference.array).is_none());
            assert!(declarations
                .insert(roles.select, reference.select)
                .is_none());
            assert!(declarations.insert(roles.store, reference.store).is_none());
            assert_eq!(roles.constant_array, None);
            assert_eq!(reference.constant_array, None);
            false
        });
        assert!(
            pending.len() < before,
            "every role has mapped operand sorts"
        );
    }
    for (name, declaration) in &original.declarations {
        assert!(declarations
            .insert(
                *declaration,
                *abstract_problem.declarations.get(name).unwrap()
            )
            .is_none());
    }
    assert_eq!(
        sorts.values().copied().collect::<HashSet<_>>().len(),
        sorts.len(),
        "sort mapping is bijective"
    );
    assert_eq!(
        declarations.values().copied().collect::<HashSet<_>>().len(),
        declarations.len(),
        "declaration mapping is bijective"
    );
    for (&left, &right) in &sorts {
        assert_eq!(
            session.sort_name(left).unwrap().is_some(),
            context.sort_name(right).unwrap().is_some()
        );
    }
    for (&left, &right) in &declarations {
        let left = session.declaration(left).unwrap();
        let right = context.declaration(right).unwrap();
        assert_eq!(sorts[&left.result], right.result);
        assert_eq!(
            left.arguments
                .iter()
                .map(|sort| sorts[sort])
                .collect::<Vec<_>>(),
            right.arguments
        );
    }
    assert_eq!(original.assertions.len(), abstract_problem.assertions.len());
    let mut pending = original
        .assertions
        .iter()
        .copied()
        .zip(abstract_problem.assertions.iter().copied())
        .collect::<Vec<_>>();
    let mut seen = HashSet::new();
    while let Some((left, right)) = pending.pop() {
        if !seen.insert((left, right)) {
            continue;
        }
        let left = session.term(left).unwrap();
        let right = context.term(right).unwrap();
        assert_eq!(sorts[&left.sort], right.sort);
        match (left.operator, right.operator) {
            (Operator::Apply(left), Operator::Apply(right)) => {
                assert_eq!(declarations[&left], right);
            }
            (left, right) => assert_eq!(left, right),
        }
        let left_arguments = left.arguments().collect::<Vec<_>>();
        let right_arguments = right.arguments().collect::<Vec<_>>();
        assert_eq!(left_arguments.len(), right_arguments.len());
        pending.extend(left_arguments.into_iter().zip(right_arguments));
    }
}

#[test]
fn every_array_reference_original_matches_its_abstract_with_ordered_arguments() {
    let rows = table::load_table().unwrap();
    let mut compared = 0;
    let mut refused = 0;
    for row in &rows.rows {
        let source = std::fs::read_to_string(
            table::fixture_dir()
                .join("orig")
                .join(format!("{}.smt2", row.name)),
        )
        .unwrap();
        if matches!(row.name.as_str(), "h_ref_const_plain" | "h_ref_const_store") {
            assert!(
                matches!(
                    original(&source),
                    Err(InternalArrayElaborationError::Preparation(
                        DefinitionError {
                            kind: DefinitionErrorKind::UnsupportedTerm(_),
                            ..
                        }
                    ))
                ),
                "{}: const arrays are outside ArraysEx",
                row.name
            );
            refused += 1;
            continue;
        }
        let original = original(&source).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        let loaded = table::load_row(row).unwrap();
        compare_original(&original, &loaded.problem, &loaded.roles);
        compared += 1;
    }
    assert_eq!(compared, 40);
    assert_eq!(refused, 2);
    assert_eq!(compared + refused, rows.rows.len());
}

#[test]
fn same_index_and_element_sort_preserves_store_argument_order() {
    let source = "(declare-sort U 0)
        (declare-fun a () (Array U U))
        (declare-fun i () U)
        (declare-fun value () U)
        (assert (= (select (store a i value) i) value))";
    let abstract_source = "(declare-sort U 0)
        (declare-sort A 0)
        (declare-fun a () A)
        (declare-fun i () U)
        (declare-fun value () U)
        (declare-fun read (A U) U)
        (declare-fun write (A U U) A)
        (assert (= (read (write a i value) i) value))";
    let original = original(source).unwrap();
    let abstract_problem = table::problem_from_text("same-sort", abstract_source).unwrap();
    let abstract_roles = table::parse_roles(
        &abstract_problem,
        "same-sort",
        None,
        "A\tU\tU\tread\twrite\n",
    )
    .unwrap();
    compare_original(&original, &abstract_problem, &abstract_roles);
    let roles = original.session.array_roles().next().unwrap();
    let equality = original.session.term(original.assertions[0]).unwrap();
    let select = original.session.term(equality.argument(0)).unwrap();
    let store = original.session.term(select.argument(0)).unwrap();
    assert_eq!(store.operator, Operator::Apply(roles.store));
    assert_ne!(store.argument(1), store.argument(2));
    assert_eq!(store.argument(1), select.argument(1));
    assert_eq!(store.argument(2), equality.argument(1));
}
