use super::*;
use crate::engine::ir::{
    BvComparison as Comparison, BvError as Error, BvOverflow as Overflow, BvProblem as Problem,
};
use crate::term::IdentityKind;

pub(crate) fn fixture(width: u32) -> (Context, IrArena, Sort, IrId, IrId) {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, width).unwrap();
    let x = context.declare("x", &[], sort).unwrap();
    let y = context.declare("y", &[], sort).unwrap();
    let x = arena.intern_bv_variable(&context, x).unwrap();
    let y = arena.intern_bv_variable(&context, y).unwrap();
    (context, arena, sort, x, y)
}

fn counts(arena: &IrArena) -> (usize, usize, usize, usize) {
    (
        arena.len(),
        arena.atom_len(),
        arena
            .bit_vectors
            .as_ref()
            .map_or(0, |store| store.values.len()),
        arena
            .bit_vectors
            .as_ref()
            .map_or(0, |store| store.sorts.len()),
    )
}

const COMPARISONS: [Comparison; 8] = [
    Comparison::Ult,
    Comparison::Ule,
    Comparison::Ugt,
    Comparison::Uge,
    Comparison::Slt,
    Comparison::Sle,
    Comparison::Sgt,
    Comparison::Sge,
];
const OVERFLOWS: [Overflow; 8] = [
    Overflow::Nego,
    Overflow::Uaddo,
    Overflow::Saddo,
    Overflow::Usubo,
    Overflow::Ssubo,
    Overflow::Umulo,
    Overflow::Smulo,
    Overflow::Sdivo,
];

#[test]
fn positive_widths_are_exact_lazy_and_not_prototype_limited() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let before = context.storage_stats();
    assert_eq!(arena.intern_bv_sort(&mut context, 0), Err(Error::ZeroWidth));
    assert_eq!(context.storage_stats(), before);
    assert_eq!(counts(&arena), (0, 0, 0, 0));
    for width in [1, 4, 65, u32::MAX] {
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        assert_eq!(
            context.sort_descriptor(sort),
            Ok(&SortDescriptor::BitVector(NonZeroU32::new(width).unwrap()))
        );
        assert_eq!(context.sort_name(sort), Ok(None));
        assert_eq!(arena.intern_bv_sort(&mut context, width), Ok(sort));
        assert_eq!(arena.bv_sort_width(sort).unwrap().get(), width);
    }
    assert_eq!(context.storage_stats().live_sorts, 5);
    let named = context.fresh_sort("(_ BitVec 1)").unwrap();
    assert_ne!(arena.intern_bv_sort(&mut context, 1).unwrap(), named);
}

#[test]
fn sort_registration_rejects_wrong_foreign_and_stale_sorts() {
    let (mut context, mut arena, sort, _, _) = fixture(2);
    let before = counts(&arena);
    assert_eq!(
        arena.register_bv_sort(&context, context.bool_sort()),
        Err(Error::NotBitVector(context.bool_sort()))
    );
    let named = context.fresh_sort("word").unwrap();
    assert_eq!(
        arena.register_bv_sort(&context, named),
        Err(Error::NotBitVector(named))
    );
    let foreign = Context::new();
    assert_eq!(
        arena.register_bv_sort(&foreign, sort),
        Err(Error::Term(TermError::ForeignContext))
    );
    context.reset().unwrap();
    assert_eq!(
        arena.register_bv_sort(&context, sort),
        Err(Error::Term(TermError::StaleHandle))
    );
    assert_eq!(counts(&arena), before);
}

#[test]
fn constants_check_fit_and_hash_cons_padded_values() {
    let (_, mut arena, sort, _, _) = fixture(2);
    let before = counts(&arena);
    assert_eq!(
        arena.intern_bv_constant(sort, &[false, false, true]),
        Err(Error::ValueDoesNotFit { width: 2, bits: 3 })
    );
    assert_eq!(counts(&arena), before);
    let zero = arena.intern_bv_constant(sort, &[]).unwrap();
    assert_eq!(arena.intern_bv_constant(sort, &[false, false]), Ok(zero));
    assert_eq!(arena.bv_constant_bits(zero), Ok(&[false, false][..]));
    let one = arena.intern_bv_constant(sort, &[true]).unwrap();
    assert_eq!(arena.intern_bv_constant(sort, &[true, false]), Ok(one));
    assert_eq!(arena.bv_constant_bits(one), Ok(&[true, false][..]));
    assert_ne!(one, zero);
    assert_eq!(
        arena
            .bit_vectors
            .as_ref()
            .map_or(0, |store| store.values.len()),
        2
    );
    assert_eq!(
        arena.intern_bv_constant(arena.boolean, &[]),
        Err(Error::NotBitVector(arena.boolean))
    );
}

#[test]
fn constants_preserve_bits_beyond_machine_words_and_width_identity() {
    let (mut context, mut arena, sort, _, _) = fixture(65);
    let mut value = vec![false; 65];
    value[64] = true;
    let high = arena.intern_bv_constant(sort, &value).unwrap();
    assert_eq!(arena.bv_constant_bits(high), Ok(value.as_slice()));
    assert_eq!(arena.bv_width(high).unwrap().get(), 65);
    let narrow = arena.intern_bv_sort(&mut context, 1).unwrap();
    let zero65 = arena.intern_bv_constant(sort, &[]).unwrap();
    let zero1 = arena.intern_bv_constant(narrow, &[]).unwrap();
    assert_ne!(zero65, zero1);
    assert_eq!(arena.bv_constant_bits(zero65).unwrap().len(), 65);
    assert_eq!(arena.bv_constant_bits(zero1), Ok(&[false][..]));
}

#[test]
fn variables_keep_genuine_declarations_and_redeclaration_identity() {
    let (mut context, mut arena, sort, x, _) = fixture(2);
    let IrKind::Ground(Operator::Apply(declaration)) = arena.view(x).unwrap().kind else {
        panic!("expected declaration");
    };
    assert_eq!(arena.intern_bv_variable(&context, declaration), Ok(x));
    let other = context.declare("x", &[], sort).unwrap();
    let other_node = arena.intern_bv_variable(&context, other).unwrap();
    assert_ne!(x, other_node);
    assert_eq!(
        arena.view(other_node).unwrap().kind,
        IrKind::Ground(Operator::Apply(other))
    );
    assert_eq!(context.declaration(declaration).unwrap().result, sort);
    assert_eq!(arena.signature_len(), 3);
}

#[test]
fn variable_construction_rejects_wrong_signature_and_declaration_owner() {
    let (mut context, mut arena, sort, x, _) = fixture(2);
    let function = context.declare("f", &[sort], sort).unwrap();
    let boolean = context.declare("b", &[], context.bool_sort()).unwrap();
    let foreign = Context::new();
    let IrKind::Ground(Operator::Apply(declaration)) = arena.view(x).unwrap().kind else {
        panic!("expected declaration");
    };
    let before = counts(&arena);
    assert_eq!(
        arena.intern_bv_variable(&context, function),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(0),
            actual: 1
        }))
    );
    assert_eq!(
        arena.intern_bv_variable(&context, boolean),
        Err(Error::NotBitVector(context.bool_sort()))
    );
    assert_eq!(
        arena.intern_bv_variable(&foreign, declaration),
        Err(Error::Term(TermError::ForeignContext))
    );
    context.reset().unwrap();
    assert_eq!(
        arena.intern_bv_variable(&context, declaration),
        Err(Error::Term(TermError::StaleHandle))
    );
    assert_eq!(counts(&arena), before);
}

#[test]
fn arithmetic_hash_consing_keeps_operator_and_operand_order() {
    let (_, mut arena, sort, x, y) = fixture(3);
    let add = arena.intern_bv_add(x, y).unwrap();
    let sub = arena.intern_bv_subtract(x, y).unwrap();
    let mul = arena.intern_bv_multiply(x, y).unwrap();
    assert_eq!(arena.intern_bv_add(x, y), Ok(add));
    assert_eq!(arena.intern_bv_subtract(x, y), Ok(sub));
    assert_eq!(arena.intern_bv_multiply(x, y), Ok(mul));
    assert_ne!(add, sub);
    assert_ne!(add, mul);
    assert_ne!(sub, mul);
    assert_ne!(sub, arena.intern_bv_subtract(y, x).unwrap());
    for (node, kind) in [
        (add, BvKind::Add),
        (sub, BvKind::Subtract),
        (mul, BvKind::Multiply),
    ] {
        let view = arena.view(node).unwrap();
        assert_eq!(view.kind, IrKind::BitVector(kind));
        assert_eq!(view.sort, sort);
        assert_eq!(view.arguments().collect::<Vec<_>>(), [x, y]);
    }
}

#[test]
fn comparisons_are_distinct_typed_real_boolean_atoms() {
    let (_, mut arena, _, x, y) = fixture(2);
    let mut ids = FxHashSet::default();
    for comparison in COMPARISONS {
        let node = arena.intern_bv_compare(comparison, x, y).unwrap();
        assert!(ids.insert(node));
        assert_eq!(arena.intern_bv_compare(comparison, x, y), Ok(node));
        assert_ne!(node, arena.intern_bv_compare(comparison, y, x).unwrap());
        assert_eq!(arena.view(node).unwrap().sort, arena.boolean);
        assert_eq!(
            arena.view(node).unwrap().kind,
            IrKind::BitVector(BvKind::Compare(comparison))
        );
        let atom = arena.atom_id(AtomKind::Boolean(node)).unwrap();
        assert_eq!(arena.atom(atom), Ok(AtomKind::Boolean(node)));
    }
    assert_eq!(arena.atom_len(), 16);
}

#[test]
fn overflow_signature_checks_every_arity_and_preserves_every_kind() {
    let (_, mut arena, _, x, y) = fixture(2);
    let mut ids = FxHashSet::default();
    for overflow in OVERFLOWS {
        let arguments = if overflow == Overflow::Nego {
            vec![x]
        } else {
            vec![x, y]
        };
        let before = counts(&arena);
        assert_eq!(
            arena.intern_bv_overflow(overflow, &[]),
            Err(Error::Ir(IrError::Arity {
                expected: Arity::Exact(arguments.len()),
                actual: 0
            }))
        );
        assert_eq!(counts(&arena), before);
        let node = arena.intern_bv_overflow(overflow, &arguments).unwrap();
        assert!(ids.insert(node));
        assert_eq!(arena.intern_bv_overflow(overflow, &arguments), Ok(node));
        assert_eq!(
            arena.view(node).unwrap().kind,
            IrKind::BitVector(BvKind::Overflow(overflow))
        );
        assert_eq!(arena.view(node).unwrap().sort, arena.boolean);
        assert!(arena.atom_id(AtomKind::Boolean(node)).is_some());
    }
    assert_eq!(arena.atom_len(), 8);
    assert!(arena.intern_bv_overflow(Overflow::Nego, &[x, y]).is_err());
    assert!(arena.intern_bv_overflow(Overflow::Uaddo, &[x]).is_err());
}

#[test]
fn bit_selection_checks_the_last_index_and_interns_boolean_atoms() {
    let (_, mut arena, _, x, _) = fixture(4);
    let before = counts(&arena);
    assert_eq!(
        arena.intern_bv_bit_select(x, 4),
        Err(Error::BitOutOfRange { width: 4, index: 4 })
    );
    assert_eq!(counts(&arena), before);
    let low = arena.intern_bv_bit_select(x, 0).unwrap();
    let high = arena.intern_bv_bit_select(x, 3).unwrap();
    assert_ne!(low, high);
    assert_eq!(arena.intern_bv_bit_select(x, 3), Ok(high));
    assert_eq!(
        arena.view(high).unwrap().kind,
        IrKind::BitVector(BvKind::BitSelect(3))
    );
    assert_eq!(arena.view(high).unwrap().sort, arena.boolean);
    assert_eq!(
        arena.atom(arena.atom_id(AtomKind::Boolean(high)).unwrap()),
        Ok(AtomKind::Boolean(high))
    );
}

#[test]
fn equality_and_distinct_use_existing_ground_kinds_and_atoms() {
    let (_, mut arena, _, x, y) = fixture(2);
    let equality = arena.intern_bv_equal(x, y).unwrap();
    assert_eq!(arena.intern_bv_equal(x, y), Ok(equality));
    assert_eq!(
        arena.view(equality).unwrap().kind,
        IrKind::Ground(Operator::Equal)
    );
    let atom = arena.atom_id(AtomKind::Equality(x, y)).unwrap();
    assert_eq!(arena.atom(atom), Ok(AtomKind::Equality(x, y)));
    assert_eq!(arena.intern_equality_atom(y, x), Ok(atom));
    let distinct = arena.intern_bv_distinct(&[x, y]).unwrap();
    assert_eq!(arena.intern_bv_distinct(&[x, y]), Ok(distinct));
    assert_eq!(
        arena.view(distinct).unwrap().kind,
        IrKind::Ground(Operator::Distinct)
    );
    assert!(arena.atom_id(AtomKind::Boolean(distinct)).is_some());
    assert_ne!(distinct, arena.intern_bv_distinct(&[y, x]).unwrap());
    assert_eq!(
        arena.intern_bv_distinct(&[x]),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::AtLeast(2),
            actual: 1
        }))
    );
}

#[test]
fn all_word_constructors_refuse_mixed_widths_before_mutation() {
    let (mut context, mut arena, _, x, _) = fixture(2);
    let narrow = arena.intern_bv_sort(&mut context, 1).unwrap();
    let y = arena.intern_bv_constant(narrow, &[true]).unwrap();
    let expected = Err(Error::WidthMismatch {
        expected: 2,
        actual: 1,
    });
    let before = counts(&arena);
    assert_eq!(arena.intern_bv_add(x, y), expected);
    assert_eq!(arena.intern_bv_subtract(x, y), expected);
    assert_eq!(arena.intern_bv_multiply(x, y), expected);
    assert_eq!(arena.intern_bv_equal(x, y), expected);
    assert_eq!(arena.intern_bv_distinct(&[x, y]), expected);
    for comparison in COMPARISONS {
        assert_eq!(arena.intern_bv_compare(comparison, x, y), expected);
    }
    for overflow in &OVERFLOWS[1..] {
        assert_eq!(arena.intern_bv_overflow(*overflow, &[x, y]), expected);
    }
    assert_eq!(counts(&arena), before);
}

#[test]
fn operands_refuse_boolean_wrong_sort_and_empty_lists() {
    let (_, mut arena, _, x, _) = fixture(2);
    let truth = arena
        .intern_ground(Operator::BoolConst(true), arena.boolean, &[])
        .unwrap();
    let before = counts(&arena);
    let expected = Err(Error::NotBitVector(arena.boolean));
    assert_eq!(arena.intern_bv_add(truth, x), expected);
    assert_eq!(arena.intern_bv_add(x, truth), expected);
    assert_eq!(arena.intern_bv_compare(Comparison::Ult, truth, x), expected);
    assert_eq!(arena.intern_bv_overflow(Overflow::Nego, &[truth]), expected);
    assert_eq!(arena.intern_bv_bit_select(truth, 0), expected);
    assert_eq!(
        arena.bv_operands(&[]),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::AtLeast(1),
            actual: 0
        }))
    );
    assert_eq!(counts(&arena), before);
}

#[test]
fn same_width_foreign_sort_identity_is_not_substitutable() {
    let (_, mut arena, sort, x, _) = fixture(2);
    let mut foreign = Context::new();
    let alien_sort = arena.intern_bv_sort(&mut foreign, 2).unwrap();
    let y = arena.intern_bv_constant(alien_sort, &[true]).unwrap();
    let before = counts(&arena);
    assert_eq!(
        arena.intern_bv_add(x, y),
        Err(Error::Ir(IrError::SortMismatch {
            expected: sort,
            actual: alien_sort
        }))
    );
    assert_eq!(counts(&arena), before);
}

#[test]
fn foreign_stale_and_unknown_node_ids_are_typed_refusals() {
    let (_, mut arena, _, x, y) = fixture(2);
    let (_, mut other, _, alien, _) = fixture(2);
    let before = counts(&arena);
    assert_eq!(
        arena.intern_bv_add(x, alien),
        Err(Error::Ir(IrError::ForeignEpoch))
    );
    assert_eq!(
        arena.intern_bv_bit_select(alien, 0),
        Err(Error::Ir(IrError::ForeignEpoch))
    );
    assert_eq!(
        other.intern_bv_add(x, alien),
        Err(Error::Ir(IrError::ForeignEpoch))
    );
    let unknown = IrId {
        epoch: arena.epoch(),
        index: u32::MAX,
    };
    assert_eq!(
        arena.intern_bv_add(unknown, y),
        Err(Error::Ir(IrError::UnknownId))
    );
    assert_eq!(
        arena.intern_bv_add(x, unknown),
        Err(Error::Ir(IrError::UnknownId))
    );
    assert_eq!(
        arena.bv_constant_bits(unknown),
        Err(Error::Ir(IrError::UnknownId))
    );
    assert_eq!(counts(&arena), before);
}

#[test]
fn constant_lookup_refuses_nonconstants_and_invalid_value_ids() {
    let (_, mut arena, sort, x, _) = fixture(2);
    assert_eq!(arena.bv_constant_bits(x), Err(Error::UnsupportedNode(x)));
    let invalid = arena
        .intern(
            IrKind::BitVector(BvKind::Constant(BvValueId(999))),
            sort,
            &[],
            &[],
        )
        .unwrap();
    assert_eq!(
        arena.bv_constant_bits(invalid),
        Err(Error::UnsupportedNode(invalid))
    );
    assert_eq!(
        arena.check_bv_source(invalid),
        Err(Error::UnsupportedNode(invalid))
    );
}

#[test]
fn binding_keeps_ordered_duplicate_roots_typed_closure_and_real_atoms() {
    let (_, mut arena, sort, x, y) = fixture(2);
    let less = arena.intern_bv_compare(Comparison::Ult, x, y).unwrap();
    let equal = arena.intern_bv_equal(x, y).unwrap();
    let distinct = arena.intern_bv_distinct(&[x, y]).unwrap();
    let root = arena
        .intern_ground(Operator::And, arena.boolean, &[less, equal, distinct])
        .unwrap();
    let problem: Problem = arena.freeze_bv_problem(&[root, root, less]).unwrap();
    assert_eq!(problem.epoch(), arena.epoch());
    assert_eq!(problem.check_arena(&arena), Ok(()));
    assert_eq!(
        problem.roots(),
        &[
            BvRootOccurrence {
                ordinal: 0,
                node: root
            },
            BvRootOccurrence {
                ordinal: 1,
                node: root
            },
            BvRootOccurrence {
                ordinal: 2,
                node: less
            }
        ]
    );
    assert_eq!(problem.nodes().len(), 6);
    assert_eq!(
        problem
            .nodes()
            .iter()
            .map(|node| node.id)
            .collect::<Vec<_>>(),
        [x, y, less, equal, distinct, root]
    );
    assert_eq!(problem.widths(), &[(sort, NonZeroU32::new(2).unwrap())]);
    assert_eq!(problem.atoms().len(), 3);
    assert!(problem.atoms().contains(&(
        arena.atom_id(AtomKind::Boolean(less)).unwrap(),
        AtomKind::Boolean(less)
    )));
    assert!(problem.atoms().contains(&(
        arena.atom_id(AtomKind::Equality(x, y)).unwrap(),
        AtomKind::Equality(x, y)
    )));
    assert!(problem.atoms().contains(&(
        arena.atom_id(AtomKind::Boolean(distinct)).unwrap(),
        AtomKind::Boolean(distinct)
    )));
    let mut predecessors = FxHashSet::default();
    for node in problem.nodes() {
        assert!(node.arguments.iter().all(|id| predecessors.contains(id)));
        assert!(predecessors.insert(node.id));
    }
    assert_eq!(
        arena.freeze_bv_problem(&[root, root, less]).unwrap(),
        problem
    );
    assert_ne!(
        arena.freeze_bv_problem(&[less, root, root]).unwrap(),
        problem
    );
}

#[test]
fn binding_keeps_boolean_declarations_and_constants_without_word_widths() {
    let (mut context, mut arena, _, _, _) = fixture(1);
    let declaration = context.declare("flag", &[], arena.boolean).unwrap();
    let flag = arena
        .intern_application(declaration, &[], arena.boolean, &[])
        .unwrap();
    let yes = arena
        .intern_ground(Operator::BoolConst(true), arena.boolean, &[])
        .unwrap();
    let root = arena
        .intern_ground(Operator::And, arena.boolean, &[flag, yes])
        .unwrap();
    let problem = arena.freeze_bv_problem(&[root]).unwrap();
    assert!(problem.nodes().iter().all(|node| node.width.is_none()));
    assert!(problem.widths().is_empty());
    assert_eq!(
        problem.atoms(),
        &[(
            arena.atom_id(AtomKind::Boolean(flag)).unwrap(),
            AtomKind::Boolean(flag)
        )]
    );
}

#[test]
fn binding_freezes_constant_bytes_and_survives_source_reset_and_drop() {
    let (mut context, mut arena, sort, _, _) = fixture(3);
    let word = arena
        .intern_bv_constant(sort, &[true, false, true])
        .unwrap();
    let root = arena.intern_bv_equal(word, word).unwrap();
    let problem = arena.freeze_bv_problem(&[root]).unwrap();
    let snapshot = problem.clone();
    context.reset().unwrap();
    let mut replacement = IrArena::try_new(context.bool_sort()).unwrap();
    let new_sort = replacement.intern_bv_sort(&mut context, 3).unwrap();
    let new_word = replacement
        .intern_bv_constant(new_sort, &[true, false, true])
        .unwrap();
    let new_root = replacement.intern_bv_equal(new_word, new_word).unwrap();
    let next = replacement.freeze_bv_problem(&[new_root]).unwrap();
    assert_ne!(next, problem);
    assert_eq!(
        problem.check_arena(&replacement),
        Err(Error::Ir(IrError::ForeignEpoch))
    );
    assert_eq!(replacement.view(word).err(), Some(IrError::ForeignEpoch));
    drop(arena);
    assert_eq!(problem, snapshot);
    let source = problem.nodes().iter().find(|node| node.id == word).unwrap();
    assert_eq!(source.constant.as_deref(), Some(&[true, false, true][..]));
    assert_eq!(source.width.unwrap().get(), 3);
    assert_eq!(source.sort, sort);
}

#[test]
fn binding_freezes_width_above_four() {
    let (_, mut arena, _, x, y) = fixture(5);
    let sum = arena.intern_bv_add(x, y).unwrap();
    let root = arena.intern_bv_equal(sum, x).unwrap();
    let before = counts(&arena);
    assert!(arena.freeze_bv_problem(&[root]).is_ok());
    assert_eq!(counts(&arena), before);
    assert_eq!(arena.bv_width(sum).unwrap().get(), 5);
    for width in 1..=4 {
        let (_, mut arena, _, x, y) = fixture(width);
        let root = arena.intern_bv_equal(x, y).unwrap();
        assert!(arena.freeze_bv_problem(&[root]).is_ok());
    }
}

#[test]
fn binding_rejects_nonboolean_foreign_and_unknown_roots() {
    let (_, mut arena, sort, x, _) = fixture(1);
    assert_eq!(
        arena.freeze_bv_problem(&[x]),
        Err(Error::Ir(IrError::SortMismatch {
            expected: arena.boolean,
            actual: sort
        }))
    );
    let (_, mut alien, _, a, b) = fixture(1);
    let root = alien.intern_bv_equal(a, b).unwrap();
    assert_eq!(
        arena.freeze_bv_problem(&[root]),
        Err(Error::Ir(IrError::ForeignEpoch))
    );
    let unknown = IrId {
        epoch: arena.epoch(),
        index: u32::MAX,
    };
    assert_eq!(
        arena.freeze_bv_problem(&[unknown]),
        Err(Error::Ir(IrError::UnknownId))
    );
}

#[test]
fn binding_rejects_quantified_and_string_nodes_and_accepts_word_ite() {
    let (_, mut arena, sort, x, y) = fixture(2);
    let scope = arena
        .enter_binders(&arena.root_scope(), &[arena.boolean])
        .unwrap();
    let bound = arena.intern_bound(&scope, 0).unwrap();
    assert_eq!(
        arena.freeze_bv_problem(&[bound]),
        Err(Error::UnsupportedNode(bound))
    );
    let string = arena
        .intern(
            IrKind::StringRegLan(super::super::StringRegLanKind::RegLanNone),
            arena.boolean,
            &[],
            &[],
        )
        .unwrap();
    assert_eq!(
        arena.freeze_bv_problem(&[string]),
        Err(Error::UnsupportedNode(string))
    );
    let yes = arena
        .intern_ground(Operator::BoolConst(true), arena.boolean, &[])
        .unwrap();
    let word = arena
        .intern_ground(Operator::Ite, sort, &[yes, x, y])
        .unwrap();
    let source = arena.check_bv_source(word).unwrap();
    assert_eq!(source.kind, IrKind::Ground(Operator::Ite));
    assert_eq!(source.width.unwrap().get(), 2);
    assert_eq!(source.arguments.as_ref(), &[yes, x, y]);
    let equality = arena.intern_bv_equal(word, x).unwrap();
    let problem = arena.freeze_bv_problem(&[equality]).unwrap();
    assert!(problem.nodes().iter().any(|source| source.id == word));
}

#[test]
fn binding_checks_source_operation_arity_result_and_bit_index() {
    let (_, mut arena, sort, x, y) = fixture(2);
    let bad_ground = arena
        .intern(
            IrKind::Ground(Operator::BoolConst(true)),
            arena.boolean,
            &[x],
            &[],
        )
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_ground),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(0),
            actual: 1
        }))
    );
    let bad_arity = arena
        .intern(
            IrKind::BitVector(BvKind::Compare(Comparison::Ult)),
            arena.boolean,
            &[x],
            &[],
        )
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_arity),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(2),
            actual: 1
        }))
    );
    let bad_result = arena
        .intern(IrKind::BitVector(BvKind::Add), arena.boolean, &[x, y], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_result),
        Err(Error::Ir(IrError::SortMismatch {
            expected: sort,
            actual: arena.boolean
        }))
    );
    let bad_compare = arena
        .intern(
            IrKind::BitVector(BvKind::Compare(Comparison::Ult)),
            sort,
            &[x, y],
            &[],
        )
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_compare),
        Err(Error::Ir(IrError::SortMismatch {
            expected: arena.boolean,
            actual: sort
        }))
    );
    let bad_bit = arena
        .intern(
            IrKind::BitVector(BvKind::BitSelect(2)),
            arena.boolean,
            &[x],
            &[],
        )
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_bit),
        Err(Error::BitOutOfRange { width: 2, index: 2 })
    );
    let neg = arena.intern_bv_overflow(Overflow::Nego, &[x]).unwrap();
    let select = arena.intern_bv_bit_select(x, 1).unwrap();
    assert!(arena.freeze_bv_problem(&[neg, select]).is_ok());
}

#[test]
fn binding_checks_constant_arity_and_exact_registered_width() {
    let (mut context, mut arena, sort, _, _) = fixture(1);
    let one = arena.intern_bv_constant(sort, &[true]).unwrap();
    let IrKind::BitVector(kind) = arena.view(one).unwrap().kind else {
        panic!("expected bit-vector constant");
    };
    let wide = arena.intern_bv_sort(&mut context, 2).unwrap();
    let wrong_width = arena
        .intern(IrKind::BitVector(kind), wide, &[], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(wrong_width),
        Err(Error::UnsupportedNode(wrong_width))
    );
    let wrong_arity = arena
        .intern(IrKind::BitVector(kind), sort, &[one], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(wrong_arity),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(0),
            actual: 1
        }))
    );
}

#[test]
fn binding_refuses_missing_or_inconsistent_declaration_signatures() {
    let (mut context, mut arena, sort, x, y) = fixture(2);
    let declaration = context.declare("unregistered", &[], sort).unwrap();
    let node = arena
        .intern(IrKind::Ground(Operator::Apply(declaration)), sort, &[], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(node),
        Err(Error::UnsupportedNode(node))
    );
    let IrKind::Ground(Operator::Apply(declaration)) = arena.view(x).unwrap().kind else {
        panic!("expected declaration");
    };
    arena
        .signatures
        .insert(declaration, (Box::new([]), arena.boolean));
    assert_eq!(arena.check_bv_source(x), Err(Error::UnsupportedNode(x)));
    arena
        .signatures
        .insert(declaration, (Box::new([sort]), sort));
    assert_eq!(arena.check_bv_source(x), Err(Error::UnsupportedNode(x)));
    let function = context.declare("f", &[sort], sort).unwrap();
    let call = arena
        .intern_application(function, &[sort], sort, &[y])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(call),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(0),
            actual: 1
        }))
    );
}

#[test]
fn empty_problem_has_an_epoch_and_no_fabricated_occurrences_or_atoms() {
    let (_, mut arena, _, _, _) = fixture(1);
    let problem = arena.freeze_bv_problem(&[]).unwrap();
    assert_eq!(problem.epoch(), arena.epoch());
    assert!(problem.nodes().is_empty());
    assert!(problem.widths().is_empty());
    assert!(problem.roots().is_empty());
    assert!(problem.atoms().is_empty());
}

#[test]
fn one_bit_table_formulas_build_for_all_four_operand_pairs() {
    for a in [false, true] {
        for b in [false, true] {
            let (_, mut arena, sort, _, _) = fixture(1);
            let x = arena.intern_bv_constant(sort, &[a]).unwrap();
            let y = arena.intern_bv_constant(sort, &[b]).unwrap();
            let sum = arena.intern_bv_add(x, y).unwrap();
            let difference = arena.intern_bv_subtract(x, y).unwrap();
            let product = arena.intern_bv_multiply(x, y).unwrap();
            let mut roots = Vec::new();
            for (word, expected) in [(sum, a ^ b), (difference, a ^ b), (product, a & b)] {
                let expected = arena.intern_bv_constant(sort, &[expected]).unwrap();
                roots.push(arena.intern_bv_equal(word, expected).unwrap());
            }
            for (comparison, expected) in [
                (Comparison::Ult, !a & b),
                (Comparison::Ule, !a | b),
                (Comparison::Ugt, a & !b),
                (Comparison::Uge, a | !b),
                (Comparison::Slt, a & !b),
                (Comparison::Sle, a | !b),
                (Comparison::Sgt, !a & b),
                (Comparison::Sge, !a | b),
            ] {
                let node = arena.intern_bv_compare(comparison, x, y).unwrap();
                roots.push(if expected {
                    node
                } else {
                    arena
                        .intern_ground(Operator::Not, arena.boolean, &[node])
                        .unwrap()
                });
            }
            for (overflow, expected) in [
                (Overflow::Nego, a),
                (Overflow::Uaddo, a & b),
                (Overflow::Saddo, a & b),
                (Overflow::Usubo, !a & b),
                (Overflow::Ssubo, !a & b),
                (Overflow::Umulo, false),
                (Overflow::Smulo, a & b),
                (Overflow::Sdivo, a & b),
            ] {
                let arguments = if overflow == Overflow::Nego {
                    vec![x]
                } else {
                    vec![x, y]
                };
                let node = arena.intern_bv_overflow(overflow, &arguments).unwrap();
                roots.push(if expected {
                    node
                } else {
                    arena
                        .intern_ground(Operator::Not, arena.boolean, &[node])
                        .unwrap()
                });
            }
            let binding = arena.freeze_bv_problem(&roots).unwrap();
            assert_eq!(binding.roots().len(), 19);
            assert_eq!(binding.widths(), &[(sort, NonZeroU32::new(1).unwrap())]);
            for kind in [BvKind::Add, BvKind::Subtract, BvKind::Multiply] {
                assert!(binding
                    .nodes()
                    .iter()
                    .any(|node| node.kind == IrKind::BitVector(kind)));
            }
        }
    }
}

#[test]
fn three_distinct_words_build_at_width_one_and_two() {
    for width in [1, 2] {
        let (mut context, mut arena, sort, x, y) = fixture(width);
        let declaration = context.declare("z", &[], sort).unwrap();
        let z = arena.intern_bv_variable(&context, declaration).unwrap();
        let distinct = arena.intern_bv_distinct(&[x, y, z]).unwrap();
        let roots = [[x, y], [x, z], [y, z]].map(|pair| arena.intern_bv_distinct(&pair).unwrap());
        let root = arena
            .intern_ground(Operator::And, arena.boolean, &roots)
            .unwrap();
        let problem = arena.freeze_bv_problem(&[distinct, root]).unwrap();
        assert_eq!(problem.widths(), &[(sort, NonZeroU32::new(width).unwrap())]);
        assert_eq!(
            problem
                .nodes()
                .iter()
                .filter(|node| matches!(node.kind, IrKind::Ground(Operator::Apply(_))))
                .count(),
            3
        );
        assert_eq!(problem.atoms().len(), 4);
    }
}

#[test]
fn sort_plans_refuse_context_mutations_before_reserve_or_commit() {
    let mut context = Context::new();
    let width = NonZeroU32::new(2).unwrap();
    let plan = context.plan_bit_vector_sort(width).unwrap();
    context.fresh_sort("intervening").unwrap();
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
        || context.reserve_bit_vector_sort(plan)
    ))
    .is_err());
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
        || context.commit_bit_vector_sort(plan)
    ))
    .is_err());
    let mut other = Context::new();
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
        || other.reserve_bit_vector_sort(plan)
    ))
    .is_err());
    let unknown = Sort::from_identity_key((context.identity(), 0, u32::MAX));
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    assert_eq!(
        arena.register_bv_sort(&context, unknown),
        Err(Error::Term(TermError::UnknownHandle(IdentityKind::Sort)))
    );
}

#[test]
fn binding_deduplicates_atoms_without_merging_equality_source_nodes() {
    let (_, mut arena, _, x, y) = fixture(2);
    let equality = arena.intern_bv_equal(x, y).unwrap();
    let reversed = arena.intern_bv_equal(y, x).unwrap();
    assert_ne!(equality, reversed);
    let problem = arena.freeze_bv_problem(&[equality, reversed]).unwrap();
    assert_eq!(problem.nodes().len(), 4);
    assert_eq!(problem.roots().len(), 2);
    assert_eq!(problem.atoms().len(), 1);
}

#[test]
fn binding_keeps_each_width_registration_in_stable_sort_order() {
    let (mut context, mut arena, sort2, x, y) = fixture(2);
    let sort1 = arena.intern_bv_sort(&mut context, 1).unwrap();
    let one = arena.intern_bv_constant(sort1, &[true]).unwrap();
    let narrow = arena.intern_bv_equal(one, one).unwrap();
    let wide = arena.intern_bv_equal(x, y).unwrap();
    let problem = arena.freeze_bv_problem(&[narrow, wide]).unwrap();
    assert_eq!(
        problem.widths(),
        &[
            (sort2, NonZeroU32::new(2).unwrap()),
            (sort1, NonZeroU32::new(1).unwrap())
        ]
    );
    let source = problem.nodes().iter().find(|node| node.id == x).unwrap();
    assert_eq!(source.sort, sort2);
    assert_eq!(source.width, NonZeroU32::new(2));
    assert_eq!(source.kind, arena.view(x).unwrap().kind);
    assert!(source.arguments.is_empty());
}
