use super::*;
use crate::certify::quantified::{ClaimNode, QuantifiedStep};
use crate::command::{CommandOutcomeKind, CommandRequest};
use crate::query::quantified::smtlib_reader;
use crate::term::quantified::{OriginalBinderLocation, OriginalFormulaRef, OriginalKind};

#[test]
fn native_quantified_bv_is_evaluated_before_its_scope_is_popped() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Bv,
        ..SessionConfig::default()
    })
    .unwrap();
    let sort = session.bit_vector_sort(4).unwrap();
    let x = session.bound_variable(0, sort).unwrap();
    let equal = session.construct(Operator::Equal, &[x, x]).unwrap();
    let quantified = session.forall(sort, equal).unwrap();
    session.push(1).unwrap();
    session.assert(quantified, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert!(session.current_model_handle().is_some());
    session.pop(1).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(snapshot.config().logic, Logic::QfBv);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn opaque_bv_assertion_keeps_its_command_memory_stop() {
    use crate::__runtime::{AccountingScope, MemoryGovernor};
    use std::sync::atomic::Ordering;

    let governor =
        MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::ProcessOnly, || {
            Ok(false)
        });
    let resources = governor.resources();
    let mut session = Session::try_with_runtime(
        SessionConfig {
            logic: Logic::Bv,
            ..SessionConfig::default()
        },
        resources.clone(),
    )
    .unwrap();
    resources.pressure_flag().store(1, Ordering::Relaxed);
    run(&mut session, "(assert (forall ((p Bool)) p))");
    resources.pressure_flag().store(0, Ordering::Relaxed);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        )))
    );
}

macro_rules! fixture {
    ($name:literal) => {
        include_str!(concat!(
            "../../../tests/fixtures/quantified-certification/",
            $name
        ))
    };
}

/// The quantified operator `term` applies, when it applies a reserved
/// declaration.
fn quantified(session: &Session, term: Term) -> Option<QuantifiedOperator> {
    match session.term(term).unwrap().operator {
        Operator::Apply(declaration) => session.quantified_operator(declaration),
        _ => None,
    }
}

fn uf_session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::Uf,
        ..SessionConfig::default()
    })
    .unwrap()
}

/// Runs `script` on `session`; returns the prepared check of its last
/// `check-sat`, when it has one.
fn run(session: &mut Session, script: &str) -> Option<PreparedCheck> {
    let mut reader = SExprReader::new("quantified.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut prepared = None;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(check)) = outcome.kind {
            prepared = Some(check);
        }
    }
    prepared
}

fn check_script(script: &str) -> (Session, CheckStatus) {
    let mut session = uf_session();
    let prepared = run(&mut session, script).expect("a check-sat");
    let status = session.check_prepared(prepared).unwrap();
    (session, status)
}

struct Signature {
    session: Session,
    u: Sort,
    v: Sort,
    p: Declaration,
    f: Declaration,
    a: Term,
}

fn signature(logic: Logic) -> Signature {
    let mut session = Session::try_with_config(SessionConfig {
        logic,
        ..SessionConfig::default()
    })
    .unwrap();
    let u = session.declare_sort("U").unwrap();
    let v = session.declare_sort("V").unwrap();
    let boolean = session.bool_sort();
    let p = session.declare("p", &[u], boolean).unwrap();
    let f = session.declare("f", &[u], u).unwrap();
    let a = session.declare("a", &[], u).unwrap();
    let a = session.apply(a, &[]).unwrap();
    Signature {
        session,
        u,
        v,
        p,
        f,
        a,
    }
}

#[test]
fn binder_builders_make_quantified_terms_and_views() {
    let Signature {
        mut session, u, p, ..
    } = signature(Logic::Uf);
    let x = session.bound_variable(0, u).unwrap();
    let px = session.apply(p, &[x]).unwrap();
    let triggered = session.pattern(px, &[px]).unwrap();
    let all = session.forall(u, triggered).unwrap();
    let some = session.exists(u, px).unwrap();
    assert_eq!(
        quantified(&session, x),
        Some(QuantifiedOperator::Bound { index: 0, sort: u })
    );
    assert_eq!(session.term(x).unwrap().sort, u);
    assert_eq!(
        quantified(&session, triggered),
        Some(QuantifiedOperator::Pattern)
    );
    let view = session.term(triggered).unwrap();
    assert_eq!(view.arguments().collect::<Vec<_>>(), vec![px, px]);
    assert_eq!(
        quantified(&session, all),
        Some(QuantifiedOperator::Forall(u))
    );
    let view = session.term(all).unwrap();
    assert_eq!(view.sort, session.bool_sort());
    assert_eq!(view.arguments().collect::<Vec<_>>(), vec![triggered]);
    assert_eq!(
        quantified(&session, some),
        Some(QuantifiedOperator::Exists(u))
    );
    // An application of a declared function is no quantified operator.
    assert_eq!(quantified(&session, px), None);
    // One reserved declaration per operator: the same builder call is the same term.
    assert_eq!(session.forall(u, triggered).unwrap(), all);
    // A quantifier's body is Boolean, and so is an annotated body.
    assert!(matches!(
        session.forall(u, x),
        Err(SessionError::Term(TermError::SortMismatch { .. }))
    ));
    assert!(matches!(
        session.pattern(x, &[px]),
        Err(SessionError::Term(TermError::SortMismatch { .. }))
    ));
    // A trigger group has at least one term.
    assert!(matches!(
        session.pattern(px, &[]),
        Err(SessionError::Term(TermError::Arity { .. }))
    ));
    let deepest = session.bound_variable(u32::MAX, u).unwrap();
    assert_eq!(
        quantified(&session, deepest),
        Some(QuantifiedOperator::Bound {
            index: u32::MAX,
            sort: u
        })
    );
}

#[test]
fn reserved_declarations_stay_live_and_spell_no_assumption() {
    let Signature { mut session, u, .. } = signature(Logic::Uf);
    let boolean = session.bool_sort();
    session.push(1).unwrap();
    let b = session.bound_variable(0, boolean).unwrap();
    session.pop(1).unwrap();
    // Made inside a popped scope, the variable stays live: a later builder
    // call returns it, and a quantifier over it is admitted.
    assert_eq!(session.bound_variable(0, boolean).unwrap(), b);
    let all = session.forall(boolean, b).unwrap();
    session.assert(all, None).unwrap();
    // A Boolean bound variable is a nullary Boolean application, never an
    // assumption literal.
    assert_eq!(
        session.check(&[b], CheckLimits::default()).map(|_| ()),
        Err(CheckError::Input(SessionError::InvalidAssumption(b)))
    );
    let _ = u;
}

#[test]
fn a_closed_quantified_assertion_is_admitted_with_its_own_term() {
    let Signature {
        mut session, u, p, ..
    } = signature(Logic::Uf);
    let x = session.bound_variable(0, u).unwrap();
    let px = session.apply(p, &[x]).unwrap();
    let all = session.forall(u, px).unwrap();
    let id = session.assert(all, None).unwrap();
    assert_eq!(session.assertion(id).unwrap().term, all);
}

#[test]
fn an_open_assertion_is_refused_and_the_session_is_unchanged() {
    let Signature {
        mut session,
        u,
        p,
        a,
        ..
    } = signature(Logic::Uf);
    let x = session.bound_variable(0, u).unwrap();
    let px = session.apply(p, &[x]).unwrap();
    let generation = session.query_generation();
    assert_eq!(session.assert(px, None), Err(SessionError::OpenAssertion));
    // An index past the one enclosing quantifier is as open.
    let y = session.bound_variable(1, u).unwrap();
    let py = session.apply(p, &[y]).unwrap();
    let wrong = session.forall(u, py).unwrap();
    assert_eq!(
        session.assert(wrong, None),
        Err(SessionError::OpenAssertion)
    );
    assert_eq!(session.assertions().count(), 0);
    assert_eq!(session.query_generation(), generation);
    // The session goes on: a closed formula is admitted and checked.
    let all = session.forall(u, px).unwrap();
    session.assert(all, None).unwrap();
    let pa = session.apply(p, &[a]).unwrap();
    let not_pa = session.construct(Operator::Not, &[pa]).unwrap();
    session.assert(not_pa, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
}

#[test]
fn a_variable_of_another_sort_than_its_binder_is_refused() {
    let Signature {
        mut session, u, v, ..
    } = signature(Logic::Uf);
    let x = session.bound_variable(0, v).unwrap();
    let y = session.bound_variable(0, v).unwrap();
    let equal = session.construct(Operator::Equal, &[x, y]).unwrap();
    let all = session.forall(u, equal).unwrap();
    assert_eq!(
        session.assert(all, None),
        Err(SessionError::Term(TermError::SortMismatch {
            expected: u,
            actual: v
        }))
    );
    assert_eq!(session.assertions().count(), 0);
}

#[test]
fn quantified_syntax_is_refused_under_a_quantifier_free_logic() {
    let Signature {
        mut session, u, p, ..
    } = signature(Logic::QfUf);
    let x = session.bound_variable(0, u).unwrap();
    let px = session.apply(p, &[x]).unwrap();
    let all = session.forall(u, px).unwrap();
    assert_eq!(
        session.assert(all, None),
        Err(SessionError::QuantifierOutsideLogic(Logic::QfUf))
    );
    assert_eq!(session.assertions().count(), 0);
}

#[test]
fn the_ground_capture_of_a_textual_quantified_assertion_holds_no_quantified_syntax() {
    let mut session = uf_session();
    run(
        &mut session,
        "(declare-sort U 0)(declare-fun P (U) Bool)(assert (forall ((x U)) (P x)))",
    );
    let assertion = session.assertions().next().unwrap();
    let (term, has_record) = (assertion.term, assertion.source().is_some());
    assert!(has_record);
    let body = session.term(term).unwrap().argument(0);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    // The snapshot keeps the assertion's term and lowering record ...
    assert_eq!(snapshot.assertions()[0].term, term);
    assert!(snapshot.assertions()[0].source().is_some());
    // ... and its ground capture holds no quantified term: neither the root
    // nor what the record's support would have brought in.
    let table = snapshot.term_table();
    assert_eq!(table.find(term), None);
    assert_eq!(table.find(body), None);
}

#[test]
fn prepare_query_captures_the_originals_of_quantified_assertions() {
    let Signature {
        mut session,
        u,
        p,
        f,
        a,
        ..
    } = signature(Logic::Uf);
    let pa = session.apply(p, &[a]).unwrap();
    let ground = session.assert(pa, None).unwrap();
    // forall x y. (! (p (f y)) :pattern ((f y))) over x outermost.
    let y = session.bound_variable(0, u).unwrap();
    let fy = session.apply(f, &[y]).unwrap();
    let pfy = session.apply(p, &[fy]).unwrap();
    let triggered = session.pattern(pfy, &[fy]).unwrap();
    let inner = session.forall(u, triggered).unwrap();
    let all = session.forall(u, inner).unwrap();
    let quantified = session.assert(all, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    // The assertions keep their own terms; the ground capture holds `true`
    // for the quantified one.
    assert_eq!(snapshot.assertions()[1].term, all);
    let truth = session.bool_const(true).unwrap();
    let table = snapshot.term_table();
    assert_eq!(table.node(table.assertion_nodes()[1]).term, truth);
    assert_eq!(table.node(table.assertion_nodes()[0]).term, pa);
    let view = snapshot.original_view().unwrap();
    assert_eq!(
        view.assertion(ground).unwrap().root,
        OriginalFormulaRef::Ground(pa)
    );
    let original = view.assertion(quantified).unwrap();
    let OriginalFormulaRef::Syntax(root) = original.root else {
        panic!("a quantified assertion's root is syntax");
    };
    // The nest of two universals is one block over both variables.
    let block = view.node(root).unwrap();
    assert_eq!(block.kind, OriginalKind::Forall);
    assert_eq!(block.binders, &[u, u]);
    let body = view.node(block.arguments[0]).unwrap();
    assert_eq!(body.kind, OriginalKind::Ground(Operator::Apply(p)));
    let fy_node = view.node(body.arguments[0]).unwrap();
    assert_eq!(fy_node.kind, OriginalKind::Ground(Operator::Apply(f)));
    assert_eq!(
        view.node(fy_node.arguments[0]).unwrap().kind,
        OriginalKind::Bound(0)
    );
    let location = OriginalBinderLocation {
        root: original.source.unwrap(),
        path: Box::new([]),
    };
    let patterns: Vec<_> = view.patterns(&location).unwrap().collect();
    assert_eq!(patterns.len(), 1);
    assert_eq!(patterns[0].terms, &[body.arguments[0]]);
}

#[test]
fn an_uncontrolled_capture_takes_the_originals_under_a_cancelled_limit() {
    let mut session = uf_session();
    run(
        &mut session,
        "(declare-sort U 0)(declare-fun P (U) Bool)(assert (forall ((x U)) (P x)))",
    );
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let snapshot = session
        .prepare_query(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(cancellation),
            },
        )
        .unwrap();
    assert!(snapshot.quantified_originals().is_some());
}

/// The text of a formula of `session`, nested quantifiers of one kind as one
/// block, so two readers that split binder lists differently agree.
fn render_term(session: &Session, term: Term) -> String {
    let view = session.term(term).unwrap();
    let children: Vec<String> = view
        .arguments()
        .map(|child| render_term(session, child))
        .collect();
    let head = quantified(session, term).map_or(Head::Ground(view.operator), Head::Quantified);
    render(session, head, view.sort, &children, &[])
}

/// The head of a rendered node: a ground operator, or a quantified one.
#[derive(Clone, Copy)]
enum Head {
    Ground(Operator),
    Quantified(QuantifiedOperator),
}

fn render_node(
    session: &Session,
    view: &crate::query::quantified::OriginalQueryView<'_>,
    formula: OriginalFormulaRef,
) -> String {
    let id = match formula {
        OriginalFormulaRef::Ground(term) => return render_term(session, term),
        OriginalFormulaRef::Syntax(id) => id,
    };
    let node = view.node(id).unwrap();
    let children: Vec<String> = node
        .arguments
        .iter()
        .map(|&child| render_node(session, view, OriginalFormulaRef::Syntax(child)))
        .collect();
    let head = match node.kind {
        OriginalKind::Ground(operator) => Head::Ground(operator),
        OriginalKind::Bound(index) => return format!("#{index}:{}", sort_text(session, node.sort)),
        OriginalKind::Forall => Head::Quantified(QuantifiedOperator::Forall(node.sort)),
        OriginalKind::Exists => Head::Quantified(QuantifiedOperator::Exists(node.sort)),
    };
    render(session, head, node.sort, &children, node.binders)
}

fn sort_text(session: &Session, sort: Sort) -> String {
    session
        .sort_name(sort)
        .unwrap()
        .unwrap_or("Bool")
        .to_owned()
}

fn render(
    session: &Session,
    head: Head,
    sort: Sort,
    children: &[String],
    binders: &[Sort],
) -> String {
    let operator = match head {
        Head::Quantified(
            operator @ (QuantifiedOperator::Forall(single) | QuantifiedOperator::Exists(single)),
        ) => {
            let kind = if matches!(operator, QuantifiedOperator::Forall(_)) {
                "forall"
            } else {
                "exists"
            };
            let mut sorts: Vec<String> = if binders.is_empty() {
                vec![sort_text(session, single)]
            } else {
                binders.iter().map(|&s| sort_text(session, s)).collect()
            };
            let mut body = children[0].clone();
            let prefix = format!("({kind} [");
            while let Some(rest) = body.strip_prefix(&prefix) {
                let (inner, rest) = rest.split_once("] ").unwrap();
                sorts.extend(inner.split(' ').map(str::to_owned));
                body = rest.strip_suffix(')').unwrap().to_owned();
            }
            return format!("({kind} [{}] {body})", sorts.join(" "));
        }
        Head::Quantified(QuantifiedOperator::Bound { index, sort }) => {
            return format!("#{index}:{}", sort_text(session, sort))
        }
        Head::Quantified(QuantifiedOperator::Pattern) => return children[0].clone(),
        Head::Ground(Operator::Apply(declaration)) => {
            session.declaration(declaration).unwrap().name.to_owned()
        }
        Head::Ground(Operator::BoolConst(value)) => return value.to_string(),
        Head::Ground(other) => format!("{other:?}"),
    };
    let head = operator;
    let _ = sort;
    if children.is_empty() {
        head
    } else {
        format!("({head} {})", children.join(" "))
    }
}

/// Each assertion's text and its root trigger groups' texts.
fn rendered(session: &Session, snapshot: &QuerySnapshot) -> Vec<(String, Vec<String>)> {
    let view = snapshot.original_view().unwrap();
    view.assertions()
        .map(|assertion| {
            let text = render_node(session, &view, assertion.root);
            let groups = assertion.source.map_or_else(Vec::new, |root| {
                let location = OriginalBinderLocation {
                    root,
                    path: Box::new([]),
                };
                view.patterns(&location).map_or_else(
                    |_| Vec::new(),
                    |patterns| {
                        patterns
                            .map(|pattern| {
                                pattern
                                    .terms
                                    .iter()
                                    .map(|&term| {
                                        render_node(
                                            session,
                                            &view,
                                            OriginalFormulaRef::Syntax(term),
                                        )
                                    })
                                    .collect::<Vec<_>>()
                                    .join(" ")
                            })
                            .collect()
                    },
                )
            });
            (text, groups)
        })
        .collect()
}

#[test]
fn elaborated_quantifiers_capture_what_the_independent_reader_captures() {
    let scripts = [
        fixture!("check-constant-witness-unsat.smt2"),
        fixture!("check-dependent-witness-sat.smt2"),
        fixture!("check-instance-unsat.smt2"),
        fixture!("check-multipattern-unsat.smt2"),
        fixture!("check-negative-forall-unsat.smt2"),
        fixture!("check-witness-sat.smt2"),
        fixture!("eval-alternation-sat.smt2"),
        fixture!("eval-alternation-unsat.smt2"),
        fixture!("eval-finite-sat.smt2"),
        fixture!("eval-finite-unsat.smt2"),
        fixture!("eval-shadowing-sat.smt2"),
        fixture!("eval-shadowing-unsat.smt2"),
        // A let under binders, used under a deeper one, and a variable that
        // shadows a declared constant.
        "(set-logic UF)(declare-sort U 0)(declare-fun x () U)(declare-fun f (U) U)\
         (declare-fun r (U U) Bool)\
         (assert (forall ((x U)) (let ((y (f x))) (exists ((z U)) (r y z)))))\
         (assert (r x x))(check-sat)",
        "(set-logic UF)(declare-sort U 0)(declare-fun f (U) U)(declare-fun r (U U) Bool)\
         (assert (forall ((x U)) (let ((x (f x))) (and (r x x) (forall ((y U)) (! (r x y) :qid q :pattern ((r x y))))))))\
         (check-sat)",
        // A let whose value holds a quantifier, used under a deeper binder.
        "(set-logic UF)(declare-sort U 0)(declare-fun r (U U) Bool)\
         (assert (forall ((x U)) (let ((y (forall ((z U)) (r x z)))) (forall ((w U)) (and y (r w x))))))\
         (check-sat)",
        // Variables of two sorts in one list, and two trigger groups.
        "(set-logic UF)(declare-sort U 0)(declare-sort V 0)(declare-fun g (U V) U)\
         (declare-fun P (U) Bool)(declare-fun Q (V) Bool)\
         (assert (forall ((x U) (b Bool) (y V)) (! (or b (and (P (g x y)) (Q y))) :pattern ((g x y)) :pattern ((P x) (Q y)))))\
         (check-sat)",
        // A let made after an inner quantifier closes, at the outer depth.
        "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)(declare-fun Q (U) Bool)\
         (assert (forall ((x U)) (and (forall ((y U)) (P y)) (let ((z x)) (Q z)))))\
         (check-sat)",
    ];
    for script in scripts {
        let reference = smtlib_reader::read(script, false).unwrap();
        let mut session = uf_session();
        run(&mut session, script);
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            rendered(&session, &snapshot),
            rendered(&reference.session, &reference.snapshot),
            "{script}"
        );
    }
}

#[test]
fn a_let_under_binders_is_shifted_where_it_is_used() {
    let mut session = uf_session();
    run(
        &mut session,
        "(declare-sort U 0)(declare-fun f (U) U)(declare-fun r (U U) Bool)\
         (assert (forall ((x U)) (let ((y (f x))) (forall ((z U)) (r y z)))))",
    );
    let term = session.assertions().next().unwrap().term;
    let outer = session.term(term).unwrap();
    let inner = session.term(outer.argument(0)).unwrap();
    let body = session.term(inner.argument(0)).unwrap();
    let u = session.lookup_sort("U").unwrap();
    let y = session.term(body.argument(0)).unwrap();
    // `y` is `(f x)` one quantifier deeper: x is index one there.
    assert_eq!(
        quantified(&session, y.argument(0)),
        Some(QuantifiedOperator::Bound { index: 1, sort: u })
    );
    assert_eq!(
        quantified(&session, body.argument(1)),
        Some(QuantifiedOperator::Bound { index: 0, sort: u })
    );
}

#[test]
fn a_model_query_of_quantified_syntax_is_refused_and_the_model_stays() {
    let Signature {
        mut session,
        u,
        p,
        a,
        ..
    } = signature(Logic::Uf);
    let pa = session.apply(p, &[a]).unwrap();
    session.assert(pa, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let handle = session.current_model_handle().unwrap();
    let x = session.bound_variable(0, u).unwrap();
    let px = session.apply(p, &[x]).unwrap();
    let all = session.forall(u, px).unwrap();
    assert_eq!(
        session.get_value(handle, all),
        Err(ModelAccessError::Input(SessionError::UnsupportedModelQuery))
    );
    assert_eq!(
        session.get_value(handle, px),
        Err(ModelAccessError::Input(SessionError::UnsupportedModelQuery))
    );
    assert_eq!(session.get_value(handle, pa).unwrap().as_bool(), Some(true));
}

#[test]
fn proof_mode_refuses_the_quantified_logic() {
    let refused = Session::try_with_config(SessionConfig {
        logic: Logic::Uf,
        proof_mode: ProofMode::Enabled,
    });
    // The logic is refused before the build's proof support is asked.
    assert_eq!(
        refused.err(),
        Some(SessionError::UnsupportedProofLogic(Logic::Uf))
    );
}

#[test]
fn a_quantified_unsat_is_the_checked_refutation_and_a_quantified_sat_unknown() {
    let (session, status) = check_script(fixture!("check-instance-unsat.smt2"));
    assert_eq!(status, CheckStatus::Unsat);
    assert!(matches!(
        session.current_result().unwrap().kind,
        ResultKind::QuantifiedUnsat(_)
    ));
    assert!(session.current_model_handle().is_none());
    let (session, status) = check_script(fixture!("check-witness-sat.smt2"));
    assert_eq!(
        status,
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
    assert!(session.current_model_handle().is_none());
}

#[test]
fn a_quantified_unsat_needs_its_check_assumptions() {
    let script = "(declare-sort U 0)(declare-fun a () U)(declare-fun P (U) Bool)\
                  (declare-fun q () Bool)\
                  (assert (forall ((x U)) (=> q (P x))))(assert (not (P a)))\
                  (check-sat-assuming (q))";
    let (_, status) = check_script(script);
    assert_eq!(status, CheckStatus::Unsat);
    let mut session = uf_session();
    run(&mut session, script);
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
    );
}

/// Negates the first claim of `kind` whose claimed formula is ground.
fn negate_claim(steps: &mut [QuantifiedStep], assumption: bool) -> bool {
    let Some(claim) = steps.iter_mut().find_map(|step| match step {
        QuantifiedStep::Original(claim) if !assumption => {
            matches!(claim.claimed, ClaimNode::Ground { .. }).then_some(claim)
        }
        QuantifiedStep::Assumption(claim) if assumption => Some(claim),
        _ => None,
    }) else {
        return false;
    };
    let ClaimNode::Ground { sort, .. } = claim.claimed else {
        return false;
    };
    let claimed = std::mem::replace(
        &mut claim.claimed,
        ClaimNode::Ground {
            operator: Operator::BoolConst(true),
            sort,
            arguments: Box::new([]),
        },
    );
    claim.claimed = ClaimNode::Ground {
        operator: Operator::Not,
        sort,
        arguments: Box::new([claimed]),
    };
    true
}

#[test]
fn a_false_original_vetoes_the_unsat_and_the_next_check_recovers() {
    let mut session = uf_session();
    let prepared = run(&mut session, fixture!("check-instance-unsat.smt2")).unwrap();
    session.quantified_fault = Some(|steps| negate_claim(steps, false));
    assert_eq!(
        session.check_prepared(prepared),
        Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    assert!(matches!(session.backend_health, BackendHealth::Rebuild));
    assert!(session.current_model_handle().is_none());
    session.quantified_fault = None;
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
}

#[test]
fn a_false_assumption_vetoes_the_unsat() {
    let mut session = uf_session();
    let prepared = run(
        &mut session,
        "(declare-sort U 0)(declare-fun a () U)(declare-fun P (U) Bool)\
         (declare-fun q () Bool)\
         (assert (forall ((x U)) (=> q (P x))))(assert (not (P a)))\
         (check-sat-assuming (q))",
    )
    .unwrap();
    session.quantified_fault = Some(|steps| negate_claim(steps, true));
    assert_eq!(
        session.check_prepared(prepared),
        Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
}

#[test]
fn a_name_below_the_root_of_a_quantified_assertion_is_refused() {
    let mut session = uf_session();
    run(&mut session, "(declare-sort U 0)(declare-fun P (U) Bool)");
    let mut reader = SExprReader::new("named.smt2");
    reader
        .feed(b"(assert (forall ((x U)) (! (P x) :named n)))")
        .unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form");
    };
    let error = execute(&mut session, form, CheckLimits::default()).unwrap_err();
    assert!(
        matches!(
            &error.kind,
            crate::command::CommandErrorKind::Elaborate(error)
                if error.kind == crate::elaboration::ElaborateErrorKind::Unsupported(
                    crate::elaboration::UnsupportedTerm::Annotation
                )
        ),
        "{error:?}"
    );
    assert_eq!(session.assertions().count(), 0);
}
