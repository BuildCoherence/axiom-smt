use super::lemma::{canonical, Token};
use super::Meter;
use super::{
    ClaimNode, FactId, FreshSymbol, InstanceBudget, LemmaClaim, OriginalClaim, QuantifiedChecker,
    QuantifiedStep, Refusal, StreamOutcome, Verdict,
};
use crate::certify::handoff::CertificateBuilder;
use crate::certify::CertificateChecker;
use crate::check_control::{CheckControl, StopReason};
use crate::query::quantified::smtlib_reader::{read, ReadQuery};
use crate::query::{CancellationToken, CheckLimits};
use crate::term::{Operator, Sort};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// `(declare-sort U 0)(declare-sort V 0)`, constants `a`, `b` of U and `c` of
/// V, `p` on U, `r` on U × U, `s` on U × V, and the assertions given.
fn with_assertions(assertions: &str) -> ReadQuery {
    let source = format!(
        "(declare-sort U 0)(declare-sort V 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun c () V)(declare-fun p (U) Bool)(declare-fun r (U U) Bool)
        (declare-fun s (U V) Bool){assertions}"
    );
    read(&source, false).unwrap()
}

struct Terms<'q> {
    query: &'q ReadQuery,
}

impl Terms<'_> {
    fn sort(&self, name: &str) -> Sort {
        self.query.sorts[name]
    }

    fn apply(&self, name: &str, arguments: Vec<ClaimNode>) -> ClaimNode {
        let declaration = self.query.declarations[name];
        let result = self.query.snapshot.declaration(declaration).unwrap().result;
        ClaimNode::Ground {
            operator: Operator::Apply(declaration),
            sort: result,
            arguments: arguments.into(),
        }
    }

    fn constant(&self, name: &str) -> ClaimNode {
        self.apply(name, Vec::new())
    }

    fn bound(&self, index: u32, sort: &str) -> ClaimNode {
        ClaimNode::Bound {
            index,
            sort: self.sort(sort),
        }
    }

    fn fresh(&self, symbol: u32, sort: &str) -> ClaimNode {
        ClaimNode::Fresh {
            symbol: FreshSymbol(symbol),
            sort: self.sort(sort),
            arguments: Box::new([]),
        }
    }

    fn connective(&self, operator: Operator, arguments: Vec<ClaimNode>) -> ClaimNode {
        ClaimNode::Ground {
            operator,
            sort: self.sort("Bool"),
            arguments: arguments.into(),
        }
    }

    fn not(&self, node: ClaimNode) -> ClaimNode {
        self.connective(Operator::Not, vec![node])
    }

    fn or(&self, left: ClaimNode, right: ClaimNode) -> ClaimNode {
        self.connective(Operator::Or, vec![left, right])
    }

    fn forall(&self, sorts: &[&str], body: ClaimNode) -> ClaimNode {
        ClaimNode::Forall {
            binders: sorts.iter().map(|sort| self.sort(sort)).collect(),
            body: Box::new(body),
        }
    }

    /// forall x:U. p(x)
    fn all_p(&self) -> ClaimNode {
        self.forall(&["U"], self.apply("p", vec![self.bound(0, "U")]))
    }

    fn instance(
        &self,
        quantified: ClaimNode,
        vector: Vec<ClaimNode>,
        instance: ClaimNode,
    ) -> QuantifiedStep {
        let clause = self.or(self.not(quantified.clone()), instance);
        QuantifiedStep::InstanceLemma(LemmaClaim {
            quantified,
            vector: vector.into(),
            clause,
        })
    }

    fn skolem(
        &self,
        quantified: ClaimNode,
        vector: Vec<ClaimNode>,
        instance: ClaimNode,
    ) -> QuantifiedStep {
        let clause = self.or(quantified.clone(), instance);
        QuantifiedStep::SkolemLemma(LemmaClaim {
            quantified,
            vector: vector.into(),
            clause,
        })
    }
}

fn run(
    checker: &mut QuantifiedChecker<'_>,
    step: QuantifiedStep,
) -> Result<Option<FactId>, Verdict> {
    checker.step(step, &InstanceBudget::default(), &control())
}

fn refused(query: &ReadQuery, steps: Vec<QuantifiedStep>) -> Refusal {
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    for step in steps {
        if let Err(verdict) = run(&mut checker, step) {
            assert_eq!(checker.finish(), StreamOutcome::Rejected);
            match verdict {
                Verdict::Refused(refusal) => return refusal,
                verdict => panic!("not a refusal: {verdict:?}"),
            }
        }
    }
    panic!("every step was accepted")
}

#[test]
fn an_instance_lemma_needs_no_premise_and_yields_its_clause() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let step = t.instance(
        t.all_p(),
        vec![t.constant("a")],
        t.apply("p", vec![t.constant("a")]),
    );
    assert!(run(&mut checker, step).unwrap().is_some());
    assert_eq!(checker.finish(), StreamOutcome::Open);
}

#[test]
fn an_instance_whose_substitution_differs_from_its_clause_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let step = t.instance(
        t.all_p(),
        vec![t.constant("a")],
        t.apply("p", vec![t.constant("b")]),
    );
    assert!(matches!(
        refused(&query, vec![step]),
        Refusal::ConclusionDiffers { .. }
    ));
}

#[test]
fn an_instance_term_of_another_sort_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let wrong = t.instance(
        t.all_p(),
        vec![t.constant("c")],
        t.apply("p", vec![t.constant("a")]),
    );
    assert_eq!(
        refused(&query, vec![wrong]),
        Refusal::SortMismatch { position: 0 }
    );
    // A label that lies about a term's sort is refused too.
    let lying = ClaimNode::Ground {
        operator: Operator::Apply(query.declarations["c"]),
        sort: t.sort("U"),
        arguments: Box::new([]),
    };
    let step = t.instance(t.all_p(), vec![lying.clone()], t.apply("p", vec![lying]));
    assert_eq!(
        refused(&query, vec![step]),
        Refusal::SortMismatch { position: 0 }
    );
}

#[test]
fn a_skolem_lemma_takes_the_next_fresh_constant_and_registers_it() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let first = t.skolem(
        t.all_p(),
        vec![t.fresh(0, "U")],
        t.not(t.apply("p", vec![t.fresh(0, "U")])),
    );
    assert!(run(&mut checker, first).unwrap().is_some());
    // The registered constant is a closed term of an instance now.
    let instance = t.instance(
        t.all_p(),
        vec![t.fresh(0, "U")],
        t.apply("p", vec![t.fresh(0, "U")]),
    );
    assert!(run(&mut checker, instance).unwrap().is_some());
}

#[test]
fn a_skolem_witness_that_is_not_fresh_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let lemma = |symbol| {
        t.skolem(
            t.all_p(),
            vec![t.fresh(symbol, "U")],
            t.not(t.apply("p", vec![t.fresh(symbol, "U")])),
        )
    };
    // An identity that skips the next one.
    assert_eq!(
        refused(&query, vec![lemma(1)]),
        Refusal::NotFresh { position: 0 }
    );
    // An original constant.
    let original = t.skolem(
        t.all_p(),
        vec![t.constant("a")],
        t.not(t.apply("p", vec![t.constant("a")])),
    );
    assert_eq!(
        refused(&query, vec![original]),
        Refusal::NotFresh { position: 0 }
    );
    // An applied symbol.
    let applied = ClaimNode::Fresh {
        symbol: FreshSymbol(0),
        sort: t.sort("U"),
        arguments: Box::new([t.constant("a")]),
    };
    let step = t.skolem(
        t.all_p(),
        vec![applied.clone()],
        t.not(t.apply("p", vec![applied])),
    );
    assert_eq!(
        refused(&query, vec![step]),
        Refusal::NotFresh { position: 0 }
    );
}

#[test]
fn a_skolem_witness_reused_across_two_claims_or_two_variables_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let first = t.skolem(
        t.all_p(),
        vec![t.fresh(0, "U")],
        t.not(t.apply("p", vec![t.fresh(0, "U")])),
    );
    let all_q = t.forall(&["U"], t.not(t.apply("p", vec![t.bound(0, "U")])));
    let second = t.skolem(
        all_q,
        vec![t.fresh(0, "U")],
        t.apply("p", vec![t.fresh(0, "U")]),
    );
    assert_eq!(
        refused(&query, vec![first, second]),
        Refusal::NotFresh { position: 0 }
    );
    // forall x y. r(x, y): one witness per variable, never the same twice.
    let all_r = t.forall(
        &["U", "U"],
        t.apply("r", vec![t.bound(1, "U"), t.bound(0, "U")]),
    );
    let twice = t.skolem(
        all_r.clone(),
        vec![t.fresh(0, "U"), t.fresh(0, "U")],
        t.not(t.apply("r", vec![t.fresh(0, "U"), t.fresh(0, "U")])),
    );
    assert_eq!(
        refused(&query, vec![twice]),
        Refusal::NotFresh { position: 0 }
    );
    // Binder order: x takes 0 and y takes 1, so position 0 (y) is 1.
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let ordered = t.skolem(
        all_r,
        vec![t.fresh(1, "U"), t.fresh(0, "U")],
        t.not(t.apply("r", vec![t.fresh(0, "U"), t.fresh(1, "U")])),
    );
    assert!(run(&mut checker, ordered).unwrap().is_some());
}

#[test]
fn a_lemma_vector_of_the_wrong_length_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let p_a = t.apply("p", vec![t.constant("a")]);
    let step = t.instance(t.all_p(), vec![t.constant("a"), t.constant("b")], p_a);
    assert_eq!(
        refused(&query, vec![step]),
        Refusal::WrongLength {
            expected: 1,
            found: 2
        }
    );
}

#[test]
fn an_instance_term_with_a_free_variable_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let open = t.bound(0, "U");
    let step = t.instance(t.all_p(), vec![open.clone()], t.apply("p", vec![open]));
    assert_eq!(
        refused(&query, vec![step]),
        Refusal::OpenSubstitution { position: 0 }
    );
}

#[test]
fn a_skolem_witness_of_another_sort_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let wrong = t.fresh(0, "V");
    let step = t.skolem(
        t.all_p(),
        vec![wrong.clone()],
        t.not(t.apply("p", vec![wrong])),
    );
    assert_eq!(
        refused(&query, vec![step]),
        Refusal::SortMismatch { position: 0 }
    );
}

#[test]
fn skolem_witnesses_of_two_sorts_are_registered_in_binder_order() {
    // forall x:U y:V. s(x, y): x takes 0 (of U) and y takes 1 (of V); each
    // is then a closed term of its own sort only.
    let query = with_assertions("");
    let t = Terms { query: &query };
    let all_s = t.forall(
        &["U", "V"],
        t.apply("s", vec![t.bound(1, "U"), t.bound(0, "V")]),
    );
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let step = t.skolem(
        all_s,
        vec![t.fresh(1, "V"), t.fresh(0, "U")],
        t.not(t.apply("s", vec![t.fresh(0, "U"), t.fresh(1, "V")])),
    );
    assert!(run(&mut checker, step).unwrap().is_some());
    let k0 = t.fresh(0, "U");
    let instance = t.instance(t.all_p(), vec![k0.clone()], t.apply("p", vec![k0]));
    assert!(run(&mut checker, instance).unwrap().is_some());
}

#[test]
fn a_lemma_for_a_claim_that_is_not_closed_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let open = t.forall(&["U"], t.apply("r", vec![t.bound(0, "U"), t.bound(1, "U")]));
    let step = t.instance(
        open,
        vec![t.constant("a")],
        t.apply("r", vec![t.constant("a"), t.bound(0, "U")]),
    );
    assert_eq!(refused(&query, vec![step]), Refusal::OpenClaim);
    // A ground formula is no quantified claim.
    let ground = t.apply("p", vec![t.constant("a")]);
    let step = t.instance(ground.clone(), vec![], ground);
    assert_eq!(refused(&query, vec![step]), Refusal::OpenClaim);
}

#[test]
fn a_lemma_with_its_polarity_flipped_is_refused() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let p_a = t.apply("p", vec![t.constant("a")]);
    // An instance lemma written as a Skolem one: Q or p(a).
    let flipped = QuantifiedStep::InstanceLemma(LemmaClaim {
        quantified: t.all_p(),
        vector: Box::new([t.constant("a")]),
        clause: t.or(t.all_p(), p_a.clone()),
    });
    assert_eq!(refused(&query, vec![flipped]), Refusal::LemmaPolarity);
    // A Skolem lemma written as an instance: not Q or not p(k).
    let flipped = QuantifiedStep::SkolemLemma(LemmaClaim {
        quantified: t.all_p(),
        vector: Box::new([t.fresh(0, "U")]),
        clause: t.or(t.not(t.all_p()), t.not(t.apply("p", vec![t.fresh(0, "U")]))),
    });
    assert_eq!(refused(&query, vec![flipped]), Refusal::LemmaPolarity);
    // The instance of the claim, but the clause names another claim.
    let other = t.forall(&["U"], t.apply("r", vec![t.bound(0, "U"), t.bound(0, "U")]));
    let mismatched = QuantifiedStep::InstanceLemma(LemmaClaim {
        quantified: t.all_p(),
        vector: Box::new([t.constant("a")]),
        clause: t.or(t.not(other), p_a),
    });
    assert_eq!(refused(&query, vec![mismatched]), Refusal::LemmaPolarity);
}

#[test]
fn a_skolem_lemma_over_a_negated_body_drops_the_double_negation() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let all_not_p = t.forall(&["U"], t.not(t.apply("p", vec![t.bound(0, "U")])));
    let p_k = t.apply("p", vec![t.fresh(0, "U")]);
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let step = t.skolem(all_not_p.clone(), vec![t.fresh(0, "U")], p_k.clone());
    assert!(run(&mut checker, step).unwrap().is_some());
    let doubled = t.skolem(all_not_p, vec![t.fresh(0, "U")], t.not(t.not(p_k)));
    assert!(matches!(
        refused(&query, vec![doubled]),
        Refusal::ConclusionDiffers { .. }
    ));
}

/// The instance-unsat refutation by hand: forall x. p(x) and not p(a).
fn refutation_steps(query: &ReadQuery) -> Vec<QuantifiedStep> {
    let t = Terms { query };
    vec![
        QuantifiedStep::Original(OriginalClaim {
            root: query.roots[0],
            claimed: t.all_p(),
        }),
        QuantifiedStep::Original(OriginalClaim {
            root: query.roots[1],
            claimed: t.not(t.apply("p", vec![t.constant("a")])),
        }),
        t.instance(
            t.all_p(),
            vec![t.constant("a")],
            t.apply("p", vec![t.constant("a")]),
        ),
    ]
}

const INSTANCE_UNSAT: &str = "(assert (forall ((x U)) (p x)))(assert (not (p a)))";

/// The facts the steps yield.
fn accepted(checker: &mut QuantifiedChecker<'_>, steps: Vec<QuantifiedStep>) -> Vec<FactId> {
    steps
        .into_iter()
        .map(|step| run(checker, step).unwrap().unwrap())
        .collect()
}

#[test]
fn a_ground_query_without_certification_is_not_refuted() {
    // A certificate checker of the query that certified nothing.
    let query = with_assertions(INSTANCE_UNSAT);
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let facts = accepted(&mut checker, refutation_steps(&query));
    let ground = checker
        .ground_query(&facts, &InstanceBudget::default(), &control())
        .unwrap();
    let binding = CertificateBuilder::new(ground.snapshot())
        .unwrap()
        .binding()
        .clone();
    let idle = CertificateChecker::new_lemma(ground.snapshot(), binding).unwrap();
    assert_eq!(
        checker.ground_refuted(&ground, &idle),
        Err(Verdict::Refused(Refusal::GroundNotRefuted))
    );
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Rejected));
}

#[test]
fn a_ground_query_of_another_stream_is_refused() {
    let query = with_assertions(INSTANCE_UNSAT);
    let mut other = QuantifiedChecker::new(&query.snapshot);
    let facts = accepted(&mut other, refutation_steps(&query));
    let ground = other
        .ground_query(&facts, &InstanceBudget::default(), &control())
        .unwrap();
    let binding = CertificateBuilder::new(ground.snapshot())
        .unwrap()
        .binding()
        .clone();
    let idle = CertificateChecker::new_lemma(ground.snapshot(), binding).unwrap();
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    accepted(&mut checker, refutation_steps(&query));
    assert_eq!(
        checker.ground_refuted(&ground, &idle),
        Err(Verdict::Refused(Refusal::ForeignCapture))
    );
}

#[test]
fn a_fact_retired_after_its_ground_query_was_built_refutes_nothing() {
    let query = with_assertions(INSTANCE_UNSAT);
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    checker.push();
    let facts = accepted(&mut checker, refutation_steps(&query));
    let ground = checker
        .ground_query(&facts, &InstanceBudget::default(), &control())
        .unwrap();
    checker.pop().unwrap();
    let binding = CertificateBuilder::new(ground.snapshot())
        .unwrap()
        .binding()
        .clone();
    let idle = CertificateChecker::new_lemma(ground.snapshot(), binding).unwrap();
    assert_eq!(
        checker.ground_refuted(&ground, &idle),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
}

#[test]
fn a_lemma_from_a_retired_scope_supports_nothing() {
    // A lemma accepted in a stream scope is no fact after its pop.
    let query = with_assertions(INSTANCE_UNSAT);
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let mut facts = Vec::new();
    let mut steps = refutation_steps(&query).into_iter();
    for step in steps.by_ref().take(2) {
        facts.extend(run(&mut checker, step).unwrap());
    }
    checker.push();
    facts.extend(run(&mut checker, steps.next().unwrap()).unwrap());
    checker.pop().unwrap();
    assert_eq!(
        checker
            .ground_query(&facts, &InstanceBudget::default(), &control())
            .err(),
        Some(Verdict::Refused(Refusal::UnknownFact))
    );
    // A Skolem constant of a popped lemma is retired: a later lemma cannot
    // use it.
    let t = Terms { query: &query };
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    checker.push();
    let skolem = t.skolem(
        t.all_p(),
        vec![t.fresh(0, "U")],
        t.not(t.apply("p", vec![t.fresh(0, "U")])),
    );
    run(&mut checker, skolem).unwrap();
    checker.pop().unwrap();
    let instance = t.instance(
        t.all_p(),
        vec![t.fresh(0, "U")],
        t.apply("p", vec![t.fresh(0, "U")]),
    );
    assert_eq!(
        run(&mut checker, instance),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
}

#[test]
fn a_stop_while_building_the_ground_query_is_stopped() {
    let query = with_assertions(INSTANCE_UNSAT);
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let facts = accepted(&mut checker, refutation_steps(&query));
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert_eq!(
        checker
            .ground_query(&facts, &InstanceBudget::default(), &stopped)
            .err(),
        Some(Verdict::Stopped(StopReason::Cancelled))
    );
}

/// The canonical key that binds a claim to its atom in the ground query.
fn key(query: &ReadQuery, claim: &ClaimNode) -> (bool, Vec<Token>) {
    let budget = InstanceBudget::default();
    let control = control();
    let mut meter = Meter::new(&budget, &control);
    canonical(claim, query.snapshot.bool_sort(), &mut meter).unwrap()
}

#[test]
fn claims_differing_only_in_a_binder_sort_get_different_atoms() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let truth = || t.connective(Operator::BoolConst(true), Vec::new());
    assert_ne!(
        key(&query, &t.forall(&["U"], truth())),
        key(&query, &t.forall(&["V"], truth()))
    );
}

#[test]
fn claims_differing_only_in_a_bound_variable_sort_get_different_atoms() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let equal = |sort| t.connective(Operator::Equal, vec![t.bound(0, sort), t.bound(0, sort)]);
    assert_ne!(
        key(&query, &t.forall(&["U"], equal("U"))),
        key(&query, &t.forall(&["U"], equal("V")))
    );
}

#[test]
fn claims_differing_only_in_a_redeclared_symbol_get_different_atoms() {
    // A name popped and declared again is another symbol.
    let mut query = with_assertions("");
    let (u, bool_sort) = (query.sorts["U"], query.snapshot.bool_sort());
    query.session.push(1).unwrap();
    let first = query.session.declare("t", &[u], bool_sort).unwrap();
    query.session.pop(1).unwrap();
    let second = query.session.declare("t", &[u], bool_sort).unwrap();
    assert_ne!(first, second);
    let t = Terms { query: &query };
    let applied = |declaration| ClaimNode::Ground {
        operator: Operator::Apply(declaration),
        sort: bool_sort,
        arguments: Box::new([t.bound(0, "U")]),
    };
    assert_ne!(
        key(&query, &t.forall(&["U"], applied(first))),
        key(&query, &t.forall(&["U"], applied(second)))
    );
}

#[test]
fn claims_differing_only_in_a_fresh_or_user_symbol_get_different_atoms() {
    let query = with_assertions("");
    let t = Terms { query: &query };
    let related = |other| t.apply("r", vec![t.bound(0, "U"), other]);
    assert_ne!(
        key(&query, &t.forall(&["U"], related(t.constant("a")))),
        key(&query, &t.forall(&["U"], related(t.fresh(0, "U"))))
    );
}
