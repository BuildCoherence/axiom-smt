use super::*;
use crate::engine::datatype::{
    bridge,
    signature::{DatatypeSort, DeclaredConstructor, DeclaredSort, Signature},
};
use crate::query::CheckLimits;
use crate::term::Context;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn constructor(context: &mut Context, sort: Sort, name: &str, fields: &[Sort]) -> Constructor {
    let declaration = context.declare(name, fields, sort).unwrap();
    let tester = context
        .declare(format!("is-{name}"), &[sort], context.bool_sort())
        .unwrap();
    let selectors = fields
        .iter()
        .enumerate()
        .map(|(index, &field)| {
            context
                .declare(format!("{name}-field-{index}"), &[sort], field)
                .unwrap()
        })
        .collect();
    Constructor {
        declaration,
        tester,
        selectors,
        fields: fields.to_vec(),
        finite: false,
    }
}

fn literal(context: &mut Context, left: Term, right: Term, positive: bool) -> Literal {
    Literal {
        equality: context.equal(left, right).unwrap(),
        positive,
    }
}

struct Fixture {
    source: Input,
    first: Term,
    second: Term,
    other: Term,
    selector: Term,
    unreachable: Term,
    witnesses: Vec<Witness>,
}

fn fixture(kind: usize) -> Fixture {
    let mut context = Context::new();
    let sort = context.fresh_sort("D").unwrap();
    let field = match kind {
        0 => context.bool_sort(),
        1 => context.bit_vector_sort(8).unwrap(),
        2 => {
            let plan = context.plan_real_sort().unwrap();
            context.reserve_real_sort(plan).unwrap();
            context.commit_real_sort(plan)
        }
        _ => context.fresh_sort("U").unwrap(),
    };
    let constructors = vec![
        constructor(&mut context, sort, "box", &[field, field]),
        constructor(&mut context, sort, "other", &[]),
    ];
    let mut fields = Vec::new();
    for name in ["x", "y"] {
        let declaration = context.declare(name, &[], field).unwrap();
        fields.push(context.apply(declaration, &[]).unwrap());
    }
    let first = context.apply(constructors[0].declaration, &fields).unwrap();
    let second = context
        .apply(constructors[0].declaration, &[fields[1], fields[0]])
        .unwrap();
    let other = context.apply(constructors[1].declaration, &[]).unwrap();
    let selector = context
        .apply(constructors[0].selectors[0], &[first])
        .unwrap();
    let unreachable = context
        .apply(constructors[0].declaration, &[fields[0], fields[0]])
        .unwrap();
    let witnesses = vec![
        Witness {
            lemma: Lemma::Disjoint {
                first,
                second: other,
            },
            clause: vec![literal(&mut context, first, other, false)],
        },
        Witness {
            lemma: Lemma::Injective {
                first,
                second,
                field: 0,
            },
            clause: vec![
                literal(&mut context, first, second, false),
                literal(&mut context, fields[0], fields[1], true),
            ],
        },
        Witness {
            lemma: Lemma::Project {
                selector,
                constructor: first,
                field: 0,
            },
            clause: vec![literal(&mut context, selector, fields[0], true)],
        },
    ];
    let declared = vec![DeclaredSort {
        sort,
        constructors: vec![
            DeclaredConstructor {
                name: "box".into(),
                fields: 2,
            },
            DeclaredConstructor {
                name: "other".into(),
                fields: 0,
            },
        ],
    }];
    let assertions = witnesses
        .iter()
        .flat_map(|witness| witness.clause.iter().map(|literal| literal.equality))
        .collect();
    let source = Input {
        context,
        signature: Signature {
            sorts: vec![DatatypeSort {
                sort,
                constructors,
                finite: false,
            }],
        },
        declared,
        assertions,
    };
    Fixture {
        source,
        first,
        second,
        other,
        selector,
        unreachable,
        witnesses,
    }
}

#[test]
fn original_typed_fields_support_all_three_lemma_rederivations() {
    for kind in 0..4 {
        let fixture = fixture(kind);
        let binding = Binding::new(&fixture.source, &control()).unwrap();
        for witness in &fixture.witnesses {
            binding.check(witness, &control()).unwrap();
        }
    }
}

#[test]
fn parsed_originals_keep_nullary_and_recursive_constructor_identity() {
    let source =
        bridge::source("(declare-datatype D ((nil) (cons (tail D)))) (assert (= nil (cons nil)))")
            .unwrap();
    let source = Input {
        context: source.context,
        signature: source.signature,
        declared: source.declared,
        assertions: source.assertions,
    };
    let root = source.context.term(source.assertions[0]).unwrap();
    let terms: Vec<_> = root.arguments().collect();
    let witness = Witness {
        lemma: Lemma::Disjoint {
            first: terms[0],
            second: terms[1],
        },
        clause: vec![Literal {
            equality: source.assertions[0],
            positive: false,
        }],
    };
    Binding::new(&source, &control())
        .unwrap()
        .check(&witness, &control())
        .unwrap();
}

#[test]
fn clauses_reject_wrong_signs_missing_extra_reordered_and_non_equality_literals() {
    let mut fixture = fixture(0);
    let boolean = fixture.source.context.bool_const(true).unwrap();
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    for witness in &fixture.witnesses {
        for position in 0..witness.clause.len() {
            let mut clause = witness.clause.clone();
            clause[position].positive = !clause[position].positive;
            assert!(binding
                .check(
                    &Witness {
                        lemma: witness.lemma,
                        clause
                    },
                    &control()
                )
                .is_err());
            let mut clause = witness.clause.clone();
            clause[position].equality = boolean;
            assert!(binding
                .check(
                    &Witness {
                        lemma: witness.lemma,
                        clause
                    },
                    &control()
                )
                .is_err());
            let mut clause = witness.clause.clone();
            clause.remove(position);
            assert!(binding
                .check(
                    &Witness {
                        lemma: witness.lemma,
                        clause
                    },
                    &control()
                )
                .is_err());
        }
        let mut clause = witness.clause.clone();
        clause.push(witness.clause[0]);
        assert!(binding
            .check(
                &Witness {
                    lemma: witness.lemma,
                    clause
                },
                &control()
            )
            .is_err());
    }
    let witness = &fixture.witnesses[1];
    let mut clause = witness.clause.clone();
    clause.reverse();
    assert!(binding
        .check(
            &Witness {
                lemma: witness.lemma,
                clause
            },
            &control()
        )
        .is_err());
}

#[test]
fn equality_orientation_is_symmetric_but_operands_are_exact() {
    let mut fixture = fixture(0);
    let reversed = literal(
        &mut fixture.source.context,
        fixture.other,
        fixture.first,
        false,
    );
    let unrelated = literal(
        &mut fixture.source.context,
        fixture.second,
        fixture.other,
        false,
    );
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    let lemma = fixture.witnesses[0].lemma;
    binding
        .check(
            &Witness {
                lemma,
                clause: vec![reversed],
            },
            &control(),
        )
        .unwrap();
    assert!(binding
        .check(
            &Witness {
                lemma,
                clause: vec![unrelated]
            },
            &control()
        )
        .is_err());
}

#[test]
fn witnesses_reject_wrong_heads_fields_and_wrong_constructor_selectors() {
    let mut fixture = fixture(0);
    let metadata = &fixture.source.signature.sorts[0].constructors[0];
    let wrong_field = fixture
        .source
        .context
        .apply(metadata.selectors[1], &[fixture.first])
        .unwrap();
    let wrong_constructor = fixture
        .source
        .context
        .apply(metadata.selectors[0], &[fixture.other])
        .unwrap();
    fixture.source.assertions.push(
        fixture
            .source
            .context
            .equal(wrong_field, wrong_constructor)
            .unwrap(),
    );
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    for lemma in [
        Lemma::Disjoint {
            first: fixture.first,
            second: fixture.second,
        },
        Lemma::Injective {
            first: fixture.first,
            second: fixture.other,
            field: 0,
        },
        Lemma::Injective {
            first: fixture.first,
            second: fixture.second,
            field: 2,
        },
        Lemma::Project {
            selector: fixture.selector,
            constructor: fixture.first,
            field: 2,
        },
        Lemma::Project {
            selector: wrong_field,
            constructor: fixture.first,
            field: 0,
        },
        Lemma::Project {
            selector: wrong_constructor,
            constructor: fixture.other,
            field: 0,
        },
        Lemma::Project {
            selector: wrong_constructor,
            constructor: fixture.first,
            field: 0,
        },
    ] {
        assert!(binding
            .check(
                &Witness {
                    lemma,
                    clause: fixture.witnesses[2].clause.clone()
                },
                &control()
            )
            .is_err());
    }
}

#[test]
fn witnesses_reject_foreign_and_unreachable_terms_even_with_the_same_spelling() {
    let fixture = fixture(0);
    let foreign = self::fixture(0);
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    for first in [foreign.first, fixture.unreachable, fixture.selector] {
        assert!(binding
            .check(
                &Witness {
                    lemma: Lemma::Disjoint {
                        first,
                        second: fixture.other
                    },
                    clause: fixture.witnesses[0].clause.clone()
                },
                &control()
            )
            .is_err());
    }
    let mut clause = fixture.witnesses[0].clause.clone();
    clause[0].equality = foreign.witnesses[0].clause[0].equality;
    assert!(binding
        .check(
            &Witness {
                lemma: fixture.witnesses[0].lemma,
                clause
            },
            &control()
        )
        .is_err());
}

#[test]
fn declaration_validation_rejects_wrong_sorts_arity_roles_and_incomplete_lists() {
    for change in 0..12 {
        let mut fixture = fixture(1);
        let source = &mut fixture.source;
        match change {
            0 => {
                source.declared.pop();
            }
            1 => {
                source.declared[0].constructors.pop();
            }
            2 => {
                source.declared[0].constructors[0].name = "other".into();
            }
            3 => {
                source.declared[0].constructors[0].fields = 1;
            }
            4 => {
                source.signature.sorts[0].constructors[0].fields[0] = source.context.bool_sort();
            }
            5 => {
                source.signature.sorts[0].constructors[0].selectors.pop();
            }
            6 => {
                source.signature.sorts[0].constructors[0]
                    .selectors
                    .swap(0, 1);
                source.signature.sorts[0].constructors[0].selectors[0] =
                    source.signature.sorts[0].constructors[0].selectors[1];
            }
            7 => {
                source.signature.sorts[0].constructors[0].tester =
                    source.signature.sorts[0].constructors[0].selectors[0];
            }
            8 => {
                source.signature.sorts[0].sort = source.context.bool_sort();
            }
            9 => {
                source.declared[0].sort = source.context.fresh_sort("D").unwrap();
            }
            10 => {
                source.signature.sorts[0].constructors.clear();
                source.declared[0].constructors.clear();
            }
            _ => {
                source
                    .signature
                    .sorts
                    .push(source.signature.sorts[0].clone());
                source.declared.push(source.declared[0].clone());
            }
        }
        assert!(Binding::new(source, &control()).is_err(), "change {change}");
    }
}

#[test]
fn different_instances_with_identical_names_never_share_constructor_rules() {
    let mut fixture = fixture(0);
    let source = &mut fixture.source;
    let sort = source.context.fresh_sort("D").unwrap();
    let other = constructor(&mut source.context, sort, "other", &[]);
    let term = source.context.apply(other.declaration, &[]).unwrap();
    source.signature.sorts.push(DatatypeSort {
        sort,
        constructors: vec![other],
        finite: false,
    });
    source.declared.push(DeclaredSort {
        sort,
        constructors: vec![DeclaredConstructor {
            name: "other".into(),
            fields: 0,
        }],
    });
    let root = source.context.equal(term, term).unwrap();
    source.assertions.push(root);
    let binding = Binding::new(source, &control()).unwrap();
    for lemma in [
        Lemma::Disjoint {
            first: fixture.first,
            second: term,
        },
        Lemma::Injective {
            first: fixture.other,
            second: term,
            field: 0,
        },
    ] {
        assert!(binding
            .check(
                &Witness {
                    lemma,
                    clause: fixture.witnesses[0].clause.clone()
                },
                &control()
            )
            .is_err());
    }
}

#[test]
fn source_roots_must_be_boolean_and_owned_by_the_original_context() {
    let mut fixture = fixture(0);
    fixture.source.assertions.push(fixture.first);
    assert!(Binding::new(&fixture.source, &control()).is_err());
    fixture.source.assertions.pop();
    fixture
        .source
        .assertions
        .push(self::fixture(0).source.assertions[0]);
    assert!(Binding::new(&fixture.source, &control()).is_err());
}

#[test]
fn code_ranges_cover_ground_terms_and_reserve_an_unused_sort_value() {
    let mut fixture = fixture(1);
    let source = &mut fixture.source;
    let sort = source.context.fresh_sort("Unused").unwrap();
    let constructor = constructor(&mut source.context, sort, "unused", &[]);
    source.signature.sorts.push(DatatypeSort {
        sort,
        constructors: vec![constructor],
        finite: false,
    });
    source.declared.push(DeclaredSort {
        sort,
        constructors: vec![DeclaredConstructor {
            name: "unused".into(),
            fields: 0,
        }],
    });
    let binding = Binding::new(source, &control()).unwrap();
    let codes = binding.codes(&control()).unwrap();
    codes.check(&binding, &control()).unwrap();
    let range = codes.range(source.signature.sorts[0].sort).unwrap();
    assert_eq!(range.len(), 3);
    assert_eq!(codes.range(sort), Some(3..4));
    assert_eq!(codes.width(), 2);
    let mut slots = HashSet::new();
    for term in [fixture.first, fixture.second, fixture.other] {
        let slot = codes.slot(term).unwrap();
        assert!(range.contains(&slot));
        assert!(slots.insert(slot));
    }
    assert_eq!(codes.slot(fixture.unreachable), None);
    assert_eq!(codes.slot(fixture.selector), None);
}

#[test]
fn code_allocation_includes_uninterpreted_fields_without_merging_sorts() {
    let fixture = fixture(3);
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    let codes = binding.codes(&control()).unwrap();
    let datatype = fixture.source.signature.sorts[0].sort;
    let field = fixture.source.signature.sorts[0].constructors[0].fields[0];
    assert_eq!(codes.range(datatype), Some(0..3));
    assert_eq!(codes.range(field), Some(3..6));
    assert_eq!(codes.width(), 3);
    assert!(codes
        .range(field)
        .unwrap()
        .contains(&codes.slot(fixture.selector).unwrap()));
}

#[test]
fn allocation_validation_rejects_narrow_missing_extra_and_foreign_bindings() {
    let fixture = fixture(0);
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    for change in 0..6 {
        let mut codes = binding.codes(&control()).unwrap();
        match change {
            0 => codes.width = 1,
            1 => codes.ranges[0].1.end -= 1,
            2 => {
                codes.slots.remove(&fixture.first);
            }
            3 => {
                codes.slots.insert(fixture.unreachable, 0);
            }
            4 => {
                codes.slots.insert(fixture.first, usize::MAX);
            }
            _ => {
                codes.slots.insert(self::fixture(0).first, 0);
            }
        }
        assert!(
            codes.check(&binding, &control()).is_err(),
            "change {change}"
        );
    }
}

#[test]
fn code_capacity_handles_power_of_two_boundaries_without_shifting_overflow() {
    for (count, width) in [
        (0, 1),
        (1, 1),
        (2, 1),
        (3, 2),
        (4, 2),
        (5, 3),
        (8, 3),
        (9, 4),
        (usize::MAX, usize::BITS),
    ] {
        assert_eq!(code_width(count), width);
    }
}

#[test]
fn cancelled_binding_rederivation_and_allocation_return_no_result() {
    use crate::query::CancellationToken;

    let fixture = fixture(0);
    let binding = Binding::new(&fixture.source, &control()).unwrap();
    let codes = binding.codes(&control()).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(Binding::new(&fixture.source, &stopped).is_err());
    assert!(binding.check(&fixture.witnesses[0], &stopped).is_err());
    assert!(binding.codes(&stopped).is_err());
    assert!(codes.check(&binding, &stopped).is_err());
}

#[test]
fn combined_lemma_refutations_have_checked_answers_in_every_numeric_lane() {
    use crate::reader::Syntax;
    use crate::script_route::{Decision, ScriptDriver};
    use std::rc::Rc;

    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"] {
        let (sort, first, second) = if logic == "QF_UFBVDT" {
            ("(_ BitVec 4)", "#x1", "#x2")
        } else {
            ("Int", "1", "2")
        };
        for assertion in [
            format!("(= (box {first}) other)"),
            format!("(= (box {first}) (box {second}))"),
            format!("(not (= (field (box {first})) {first}))"),
        ] {
            let text =
                format!("(declare-datatype D ((box (field {sort})) (other))) (assert {assertion})");
            let mut driver = crate::script_route::ufla::Driver::new(logic).unwrap();
            let control = Rc::new(control());
            for form in super::super::parse(&text).unwrap() {
                let syntax = Syntax::from_tree(&form);
                driver.command(syntax.root(), &control).unwrap();
            }
            let answer = driver.check(control).unwrap();
            assert_eq!(answer, Decision::Unsat, "{logic}: {:?}", driver.reason());
        }
    }
}
