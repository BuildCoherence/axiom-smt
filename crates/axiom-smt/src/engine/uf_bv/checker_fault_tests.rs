use super::checker_tests::Env;
use crate::certify::uf_bv::{CheckError, Coverage};
use crate::engine::ir::{IrArena, IrError, IrKind};
use crate::term::Operator;

#[test]
fn rejects_missing_extra_and_duplicate_mapping_entries() {
    let mut env = Env::new(4, 1, false);
    let removed = env.mapping.remove(0);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::MissingMapping(removed.0))
    );
    env.mapping.push(removed);
    env.mapping.push(removed);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::DuplicateMapping(removed.0))
    );
    env.mapping.pop();
    let unrelated = env
        .arena
        .intern_ground(Operator::BoolConst(true), env.context.bool_sort(), &[])
        .unwrap();
    env.mapping.push((unrelated, unrelated));
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::ExtraMapping(unrelated))
    );
}

#[test]
fn rejects_original_symbol_reuse_even_when_unused() {
    let mut env = Env::new(4, 1, false);
    let unused = *env.declarations.last().unwrap();
    let sort = env.context.declaration(unused).unwrap().result;
    let replacement = env
        .arena
        .intern_application(unused, &[], sort, &[])
        .unwrap();
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.applications[0])
        .unwrap()
        .1 = replacement;
    let reduced = env.equal([replacement, env.outputs[1]]);
    env.reduced_roots[0] = reduced;
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.roots[0])
        .unwrap()
        .1 = reduced;
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::OriginalDeclarationReused(unused))
    );
}

#[test]
fn rejects_shared_and_non_variable_replacements() {
    let mut env = Env::new(4, 1, false);
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.applications[1])
        .unwrap()
        .1 = env.outputs[0];
    let reduced = env.equal([env.outputs[0], env.outputs[0]]);
    env.reduced_roots[0] = reduced;
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.roots[0])
        .unwrap()
        .1 = reduced;
    assert!(matches!(
        env.run(Coverage::Eager),
        Err(CheckError::SharedResult(_))
    ));
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let constant = env.arena.intern_bv_constant(sort, &[true]).unwrap();
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.applications[1])
        .unwrap()
        .1 = constant;
    let reduced = env.equal([env.outputs[0], constant]);
    env.reduced_roots[0] = reduced;
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.roots[0])
        .unwrap()
        .1 = reduced;
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::FreshResultRequired(env.applications[1]))
    );
}

#[test]
fn rejects_wrong_width_result_and_changed_constant_payload() {
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.intern_bv_sort(&mut env.context, 5).unwrap();
    let declaration = env.context.declare("wrong_width", &[], sort).unwrap();
    let output = env
        .arena
        .intern_application(declaration, &[], sort, &[])
        .unwrap();
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.applications[0])
        .unwrap()
        .1 = output;
    assert!(matches!(
        env.run(Coverage::Eager),
        Err(CheckError::ChangedNode(_))
    ));
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let original = env.arena.intern_bv_constant(sort, &[false]).unwrap();
    let wrong = env.arena.intern_bv_constant(sort, &[true]).unwrap();
    let root = env.equal([env.applications[0], original]);
    let reduced = env.equal([env.outputs[0], wrong]);
    env.roots.push(root);
    env.reduced_roots.push(reduced);
    env.mapping.extend([(original, wrong), (root, reduced)]);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::ChangedNode(original))
    );
}

#[test]
fn rejects_mutated_nullary_declaration_and_ordinary_operand_order() {
    let mut env = Env::new(4, 1, false);
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.arguments[0][0])
        .unwrap()
        .1 = env.arguments[1][0];
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::ChangedNode(env.arguments[0][0]))
    );
    let mut env = Env::new(4, 1, false);
    let original = env
        .arena
        .intern_bv_subtract(env.applications[0], env.applications[1])
        .unwrap();
    let wrong = env
        .arena
        .intern_bv_subtract(env.outputs[1], env.outputs[0])
        .unwrap();
    let root = env.equal([original, env.arguments[0][0]]);
    let reduced = env.equal([wrong, env.arguments[0][0]]);
    env.roots.push(root);
    env.reduced_roots.push(reduced);
    env.mapping.extend([(original, wrong), (root, reduced)]);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::ChangedNode(original))
    );
}

#[test]
fn rejects_missing_and_reordered_argument_premises() {
    let mut env = Env::new(4, 3, false);
    let premises: Vec<_> = (0..3)
        .map(|position| env.equal([env.arguments[0][position], env.arguments[1][position]]))
        .collect();
    env.lemmas[0] = env.implication(&premises[..2], env.outputs);
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::WrongPremise(0)));
    env.lemmas[0] = env.implication(&[premises[2], premises[1], premises[0]], env.outputs);
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::WrongPremise(0)));
}

#[test]
fn rejects_wrong_connective_and_duplicate_pairs() {
    let mut env = Env::new(4, 1, false);
    env.lemmas.push(env.lemmas[0]);
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::DuplicatePair(1)));
    env.lemmas.pop();
    let premise = env.equal([env.arguments[0][0], env.arguments[1][0]]);
    let conclusion = env.equal(env.outputs);
    env.lemmas[0] = env
        .arena
        .intern_ground(
            Operator::Or,
            env.context.bool_sort(),
            &[premise, conclusion],
        )
        .unwrap();
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::MalformedLemma(0)));
}

#[test]
fn rejects_cross_function_conclusion_without_pair_metadata() {
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let declaration = env
        .context
        .declare("different_function", &[sort], sort)
        .unwrap();
    env.declarations.push(declaration);
    let application = env
        .arena
        .intern_application(declaration, &[sort], sort, &[env.arguments[1][0]])
        .unwrap();
    let declaration = env.context.declare("different_output", &[], sort).unwrap();
    let output = env
        .arena
        .intern_application(declaration, &[], sort, &[])
        .unwrap();
    let root = env.equal([env.applications[0], application]);
    let reduced = env.equal([env.outputs[0], output]);
    env.roots.push(root);
    env.reduced_roots.push(reduced);
    env.mapping.extend([(application, output), (root, reduced)]);
    let premise = env.equal([env.arguments[0][0], env.arguments[1][0]]);
    env.lemmas[0] = env.implication(&[premise], [env.outputs[0], output]);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::DifferentFunction(0))
    );
}

#[test]
fn rejects_foreign_replacement_handles_and_wrong_root_occurrence() {
    let mut env = Env::new(4, 1, false);
    let mut foreign = IrArena::try_new(env.context.bool_sort()).unwrap();
    let replacement = foreign
        .intern_ground(Operator::BoolConst(true), env.context.bool_sort(), &[])
        .unwrap();
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == env.roots[0])
        .unwrap()
        .1 = replacement;
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::InvalidIr(IrError::ForeignEpoch))
    );
    let mut env = Env::new(4, 1, false);
    env.reduced_roots[0] = env.lemmas[0];
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::WrongRoots));
}

#[test]
fn rejects_declaration_inventory_duplicates_and_missing_functions() {
    let mut env = Env::new(4, 1, false);
    let declaration = env.declarations[0];
    env.declarations.push(declaration);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::DuplicateOriginalDeclaration(declaration))
    );
    env.declarations.pop();
    let IrKind::Ground(Operator::Apply(function)) =
        env.arena.view(env.applications[0]).unwrap().kind
    else {
        panic!()
    };
    env.declarations
        .retain(|declaration| *declaration != function);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::MissingOriginalDeclaration(function))
    );
}

#[test]
fn checks_true_context_signature_instead_of_arena_supplied_signature() {
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let declaration = env
        .context
        .declare("signature_probe", &[sort], sort)
        .unwrap();
    env.declarations.push(declaration);
    let boolean = env.context.bool_sort();
    let argument = env
        .arena
        .intern_ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    let application = env
        .arena
        .intern_application(declaration, &[boolean], sort, &[argument])
        .unwrap();
    let root = env.equal([application, env.arguments[0][0]]);
    env.roots.push(root);
    assert_eq!(
        env.run(Coverage::Partial),
        Err(CheckError::DeclarationMismatch(application))
    );
}

#[test]
fn rejects_first_arena_application_with_wrong_context_arity() {
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.view(env.arguments[0][0]).unwrap().sort;
    let declaration = env
        .context
        .declare("arity_probe", &[sort, sort], sort)
        .unwrap();
    env.declarations.push(declaration);
    let application = env
        .arena
        .intern_application(declaration, &[sort], sort, &[env.arguments[0][0]])
        .unwrap();
    let result = env.context.declare("arity_output", &[], sort).unwrap();
    let output = env
        .arena
        .intern_application(result, &[], sort, &[])
        .unwrap();
    let root = env.equal([application, env.arguments[0][0]]);
    let reduced = env.equal([output, env.arguments[0][0]]);
    env.roots.push(root);
    env.reduced_roots.push(reduced);
    env.mapping.extend([(application, output), (root, reduced)]);
    assert_eq!(
        env.run(Coverage::Partial),
        Err(CheckError::DeclarationMismatch(application))
    );
}

#[test]
fn rejects_mapping_node_with_changed_result_sort() {
    let mut env = Env::new(4, 1, false);
    let wrong_sort = env.arena.intern_bv_sort(&mut env.context, 5).unwrap();
    let declaration = env
        .context
        .declare("wrong_result_sort", &[], wrong_sort)
        .unwrap();
    let output = env
        .arena
        .intern_application(declaration, &[], wrong_sort, &[])
        .unwrap();
    let application = env.applications[0];
    let argument = env.arguments[0][0];
    let root = env.equal([application, application]);
    let reduced = env.equal([output, output]);
    env.roots = vec![root];
    env.reduced_roots = vec![reduced];
    env.mapping = vec![(argument, argument), (application, output), (root, reduced)];
    env.lemmas.clear();
    assert_eq!(
        env.run(Coverage::Partial),
        Err(CheckError::ChangedNode(application))
    );
}

#[test]
fn stop_inside_shared_model_validator_reaches_one_engine_stop() {
    use std::cell::Cell;
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;
    use std::time::Duration;

    use crate::certify::bv_eval::uf::{UfModel, UfNode, UfQuery};
    use crate::certify::bv_eval::{BvKind, BvNode, BvPayload, BvSort};
    use crate::check_control::{CheckControl, StopReason};
    use crate::query::CheckLimits;

    let mut nodes = vec![UfNode::Boolean(true); 2048];
    nodes[2047] = UfNode::Bv(BvNode::op(
        BvKind::Constant,
        BvSort::BitVec { width: 1 },
        &[],
        BvPayload::None,
    ));
    let source = super::Source {
        originals: vec![],
        positions: HashMap::new(),
        variables: HashSet::new(),
        variable_positions: HashSet::new(),
        functions: vec![],
        query: UfQuery {
            nodes,
            assertions: vec![],
            assumptions: vec![],
            signatures: vec![],
        },
        arrays: Vec::new(),
    };
    let model = UfModel {
        values: vec![None; source.query.nodes.len()],
        functions: vec![],
    };
    let calls = Rc::new(Cell::new(0u64));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(4)),
            ..CheckLimits::default()
        },
        {
            let calls = Rc::clone(&calls);
            move || {
                let call = calls.get();
                calls.set(call + 1);
                Duration::from_secs(call)
            }
        },
    );
    assert!(matches!(
        super::check_model(&source, &model, &control, &super::Limits::default()),
        Err(super::Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 5);
}
