use super::*;
use crate::command::{execute_node, CommandOutcomeKind, CommandRequest, SourceRecords};
use crate::elaboration::{elaborate_assertion_node, elaborate_assertion_term};
use crate::query::{Logic, SessionConfig};
use crate::reader::{FormReader, ReadOutcome};

pub(super) fn mapped_arguments(kind: &Kind, mapped: &[usize]) -> Vec<usize> {
    let arguments: &[usize] = match kind {
        Kind::Call { arguments, .. }
        | Kind::Apply { arguments, .. }
        | Kind::Array { arguments, .. }
        | Kind::Function { arguments, .. } => arguments,
        _ => &[],
    };
    arguments.iter().map(|&id| mapped[id]).collect()
}

fn compare_prepared(session: &mut Session, root: Node<'_>) {
    let original = root.to_sexpr();
    let syntax = Syntax::from_tree(&original);
    let owned = prepare(session, syntax.root(), || original);
    let borrowed = prepare(session, root, || root.to_sexpr());
    match (owned, borrowed) {
        (Ok(owned), Ok(borrowed)) => {
            assert_eq!(borrowed.owner, owned.owner);
            assert_eq!(borrowed.generation, owned.generation);
            assert_eq!(borrowed.name, owned.name);
            assert_eq!(borrowed.name_source, owned.name_source);
            assert_eq!(borrowed.original, owned.original);
            assert_eq!(borrowed.parameters, owned.parameters);
            assert_eq!(borrowed.result, owned.result);
            assert_eq!(borrowed.template, owned.template);
        }
        (Err(owned), Err(borrowed)) => assert_eq!(borrowed, owned),
        _ => panic!("definition preparation differs"),
    }
}

#[test]
fn borrowed_definitions_preserve_templates_sources_and_errors() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..Default::default()
    })
    .unwrap();
    for text in [
        "(define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x #x01 #x02))",
        "(define-fun |spaced name| () Bool (= #x01 #x01 #x02))",
        "(define-fun f ((x Bool) (y Bool)) Bool (=> x y (not x)))",
        "(define-fun f ((x (_ BitVec 8))) (_ BitVec 4) (let ((y (bvnot x))) ((_ extract 5 2) y)))",
        "(define-fun f ((x Bool) (x Bool)) Bool x)",
        "(define-fun f () (_ BitVec 8) missing)",
        "(define-fun f () (_ BitVec 8) #x001)",
        "(define-fun f () Bool (bvadd #x01 #x02))",
    ] {
        let mut reader = FormReader::new("definition.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(root) = reader.next_form().unwrap() else {
            panic!("definition");
        };
        compare_prepared(&mut session, root);
    }
}

#[test]
fn borrowed_definition_dispatch_preserves_each_logic_path() {
    for logic in [
        Logic::QfBv,
        Logic::QfAbv,
        Logic::QfUfBv,
        Logic::Bv,
        Logic::QfUf,
    ] {
        let mut session = Session::try_with_config(SessionConfig {
            logic,
            ..Default::default()
        })
        .unwrap();
        let mut reader = FormReader::new("definition.smt2");
        reader
            .feed(b"(define-fun f ((x Bool)) Bool (not x))")
            .unwrap();
        reader.finish();
        let ReadOutcome::Item(root) = reader.next_form().unwrap() else {
            panic!("definition");
        };
        session.push(1).unwrap();
        let id = define_fun(&mut session, root.to_sexpr()).unwrap();
        let owned = session.definition(id).unwrap();
        session.pop(1).unwrap();
        session.push(1).unwrap();
        let id = super::super::define_fun_node(&mut session, root).unwrap();
        let borrowed = session.definition(id).unwrap();
        assert_eq!(borrowed.name, owned.name);
        assert_eq!(borrowed.name_source, owned.name_source);
        assert_eq!(borrowed.original, owned.original);
        assert_eq!(borrowed.parameters, owned.parameters);
        assert_eq!(borrowed.result, owned.result);
        assert_eq!(borrowed.template, owned.template);
        session.pop(1).unwrap();
    }
}

#[test]
fn remapped_arguments_preserve_nary_definition_answers() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..Default::default()
    })
    .unwrap();
    let mut reader = FormReader::new("definition.smt2");
    reader
        .feed(
            b"(define-fun f ((p Bool) (q Bool) (r Bool)) Bool (xor (= p q r) (=> p q r)))
              (assert (not (f false true false)))",
        )
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(root) = reader.next_form().unwrap() {
        let config = session.config();
        execute_node(
            &mut session,
            root,
            CheckLimits::default(),
            config,
            SourceRecords::Omitted,
        )
        .unwrap();
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        crate::session::CheckStatus::Unsat
    );
    let crate::definition::FunctionSymbol::Definition(id) = session.function_symbol("f").unwrap()
    else {
        panic!("definition");
    };
    let definition = session.definition(id).unwrap();
    assert_eq!(definition.template.root, 8);
    assert_eq!(definition.template.nodes[8].arguments, [5, 7]);
    assert_eq!(definition.template.nodes[5].arguments, [3, 4]);
    assert_eq!(definition.template.nodes[6].arguments, [1, 2]);
    assert_eq!(definition.template.nodes[7].arguments, [0, 6]);
}

#[test]
#[ignore]
fn streamed_bit_vector_preparation_matches_owned_forms() {
    use std::io::Read;

    let path = std::env::var("AXIOM_SETUP_INPUT").expect("input path");
    let mut input = std::fs::File::open(&path).unwrap();
    let mut reader = FormReader::new(path);
    let mut session = Session::new();
    let mut bytes = [0; 65536];
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(root) => {
                if let NodeKind::List(items) = root.kind() {
                    if let Some(NodeKind::Atom(head)) = items.first().map(Node::kind) {
                        match head.text() {
                            "define-fun"
                                if session.config().logic.is_bit_vector()
                                    && !session.config().logic.is_quantified_bit_vector() =>
                            {
                                compare_prepared(&mut session, root);
                            }
                            "assert" => {
                                crate::elaboration::bv_syntax::public::assert_memoization_equivalent(
                                    &mut session,
                                    items.get(1),
                                );
                                let owned = elaborate_assertion_node(&mut session, items.get(1));
                                let borrowed = elaborate_assertion_term(&mut session, items.get(1));
                                match (owned, borrowed) {
                                    (Ok((owned, name)), Ok(borrowed)) => {
                                        assert_eq!(borrowed, (owned.term, name));
                                    }
                                    (Err(owned), Err(borrowed)) => assert_eq!(borrowed, owned),
                                    _ => panic!("assertion elaboration differs"),
                                }
                            }
                            _ => {}
                        }
                    }
                }
                let config = session.config();
                let outcome = execute_node(
                    &mut session,
                    root,
                    CheckLimits::default(),
                    config,
                    SourceRecords::Omitted,
                )
                .unwrap();
                if let CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) = outcome {
                    session.set_logic(logic).unwrap();
                }
            }
            ReadOutcome::NeedMore => {
                let count = input.read(&mut bytes).unwrap();
                if count == 0 {
                    reader.finish();
                } else {
                    reader.feed(&bytes[..count]).unwrap();
                }
            }
            ReadOutcome::Eof => break,
        }
    }
}
