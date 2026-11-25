use super::{
    ClaimNode, FactId, FreshSymbol, InstanceBudget, LaterFamily, QuantifiedChecker, QuantifiedStep,
    Refusal, SkolemClaim, StreamOutcome, UniversalInstanceClaim, Verdict, Witness,
};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CheckLimits, QuerySnapshot};
use crate::session::{AssertionId, Session};
use crate::term::quantified::{OriginalBinderLocation, OriginalKind, OriginalRootId};
use crate::term::{Declaration, Operator, Sort};

fn control() -> crate::check_control::CheckControl {
    crate::check_control::CheckControl::new(&CheckLimits::default())
}

/// Sorts U and V, constants a and b of sort U, c of sort V, predicates p (U),
/// q (U U) and r (U V), and three assertion slots.
struct Fixture {
    seed: QuerySnapshot,
    u: Sort,
    v: Sort,
    a: Declaration,
    b: Declaration,
    p: Declaration,
    q: Declaration,
    r: Declaration,
}

impl Fixture {
    fn new() -> Self {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let a = session.declare("a", &[], u).unwrap();
        let b = session.declare("b", &[], u).unwrap();
        session.declare("c", &[], v).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let q = session.declare("q", &[u, u], session.bool_sort()).unwrap();
        let r = session.declare("r", &[u, v], session.bool_sort()).unwrap();
        let yes = session.bool_const(true).unwrap();
        for _ in 0..3 {
            session.assert(yes, None).unwrap();
        }
        let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Self {
            seed,
            u,
            v,
            a,
            b,
            p,
            q,
            r,
        }
    }

    fn bool(&self) -> Sort {
        self.seed.bool_sort()
    }

    fn id(&self, slot: usize) -> AssertionId {
        self.seed.assertions()[slot].id
    }

    /// Capture each built formula as the assertion in its slot; returns the
    /// snapshot and each slot's root identity.
    fn capture(
        &self,
        builds: &[&dyn Fn(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode],
    ) -> (QuerySnapshot, Vec<OriginalRootId>) {
        let mut builder = QuantifiedFixtureBuilder::new(&self.seed).unwrap();
        for (slot, build) in builds.iter().enumerate() {
            let root = build(&mut builder);
            builder.assertion(self.id(slot), root).unwrap();
        }
        let snapshot = builder.finish(&control()).unwrap();
        let roots = (0..builds.len())
            .map(|slot| {
                snapshot
                    .original_view()
                    .unwrap()
                    .assertion(self.id(slot))
                    .unwrap()
                    .source
                    .unwrap()
            })
            .collect();
        (snapshot, roots)
    }

    /// `p(x)` over the binder environment `environment`, x at `index`.
    fn p_of_bound(
        &self,
        b: &mut QuantifiedFixtureBuilder<'_>,
        environment: &[Sort],
        index: u32,
    ) -> FixtureNode {
        let x = b.bound(environment, index).unwrap();
        b.ground(Operator::Apply(self.p), self.bool(), &[x])
            .unwrap()
    }

    fn constant(&self, declaration: Declaration) -> ClaimNode {
        ClaimNode::Ground {
            operator: Operator::Apply(declaration),
            sort: self.u,
            arguments: Box::new([]),
        }
    }

    fn apply(&self, declaration: Declaration, arguments: Vec<ClaimNode>) -> ClaimNode {
        ClaimNode::Ground {
            operator: Operator::Apply(declaration),
            sort: self.bool(),
            arguments: arguments.into_boxed_slice(),
        }
    }

    fn connect(&self, operator: Operator, arguments: Vec<ClaimNode>) -> ClaimNode {
        ClaimNode::Ground {
            operator,
            sort: self.bool(),
            arguments: arguments.into_boxed_slice(),
        }
    }
}

fn location(root: OriginalRootId, path: &[u32]) -> OriginalBinderLocation {
    OriginalBinderLocation {
        root,
        path: path.into(),
    }
}

fn fresh(symbol: u32, sort: Sort, arguments: Vec<ClaimNode>) -> ClaimNode {
    ClaimNode::Fresh {
        symbol: FreshSymbol(symbol),
        sort,
        arguments: arguments.into_boxed_slice(),
    }
}

fn bound(index: u32, sort: Sort) -> ClaimNode {
    ClaimNode::Bound { index, sort }
}

fn witness(symbol: u32, dependencies: &[u32], arguments: &[Sort], result: Sort) -> Witness {
    Witness {
        symbol: FreshSymbol(symbol),
        dependencies: dependencies.into(),
        arguments: arguments.into(),
        result,
    }
}

fn skolem(
    assertion_id: AssertionId,
    block: OriginalBinderLocation,
    witnesses: Vec<Witness>,
    claimed: ClaimNode,
) -> QuantifiedStep {
    QuantifiedStep::SkolemWitness(SkolemClaim {
        assertion_id,
        block,
        witnesses: witnesses.into_boxed_slice(),
        claimed,
    })
}

fn run(
    checker: &mut QuantifiedChecker<'_>,
    step: QuantifiedStep,
) -> Result<Option<FactId>, Verdict> {
    checker.step(step, &InstanceBudget::default(), &control())
}

/// One Skolem step on a fresh stream.
fn skolem_verdict(
    snapshot: &QuerySnapshot,
    step: QuantifiedStep,
) -> Result<Option<FactId>, Verdict> {
    run(&mut QuantifiedChecker::new(snapshot), step)
}

fn exists_p(fixture: &Fixture) -> impl Fn(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode + '_ {
    move |b| {
        let body = fixture.p_of_bound(b, &[fixture.u], 0);
        b.quantifier(&[], OriginalKind::Exists, &[fixture.u], body)
            .unwrap()
    }
}

fn forall_p(fixture: &Fixture) -> impl Fn(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode + '_ {
    move |b| {
        let body = fixture.p_of_bound(b, &[fixture.u], 0);
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    }
}

#[test]
fn positive_exists_is_accepted() {
    let fixture = Fixture::new();
    let (snapshot, roots) = fixture.capture(&[&exists_p(&fixture)]);
    let claimed = fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]);
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[]),
        vec![witness(0, &[], &[], fixture.u)],
        claimed,
    );
    assert_eq!(skolem_verdict(&snapshot, step), Ok(Some(FactId(0))));
}

#[test]
fn positive_exists_under_a_conjunction_is_accepted() {
    let fixture = Fixture::new();
    // q(a, a) and exists x. p(x)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let a = b
            .ground(Operator::Apply(fixture.a), fixture.u, &[])
            .unwrap();
        let left = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[a, a])
            .unwrap();
        let right = exists_p(&fixture)(b);
        b.ground(Operator::And, fixture.bool(), &[left, right])
            .unwrap()
    }]);
    let left = fixture.apply(
        fixture.q,
        vec![fixture.constant(fixture.a), fixture.constant(fixture.a)],
    );
    let claimed = fixture.connect(
        Operator::And,
        vec![
            left.clone(),
            fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]),
        ],
    );
    let step = |claimed| {
        skolem(
            fixture.id(0),
            location(roots[0], &[1]),
            vec![witness(0, &[], &[], fixture.u)],
            claimed,
        )
    };
    assert_eq!(
        skolem_verdict(&snapshot, step(claimed)),
        Ok(Some(FactId(0)))
    );
    // The conjunct beside the block is kept exactly.
    let changed = fixture.connect(
        Operator::And,
        vec![
            fixture.apply(
                fixture.q,
                vec![fixture.constant(fixture.a), fixture.constant(fixture.b)],
            ),
            fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]),
        ],
    );
    assert_eq!(
        skolem_verdict(&snapshot, step(changed)),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0, 1])
        }))
    );
    // A disjunction where the original has the conjunction.
    let disjunction = fixture.connect(
        Operator::Or,
        vec![
            left,
            fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]),
        ],
    );
    assert_eq!(
        skolem_verdict(&snapshot, step(disjunction)),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([])
        }))
    );
}

#[test]
fn negative_forall_is_accepted() {
    let fixture = Fixture::new();
    // not (forall x. p(x))
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let block = forall_p(&fixture)(b);
        b.ground(Operator::Not, fixture.bool(), &[block]).unwrap()
    }]);
    let claimed = fixture.connect(
        Operator::Not,
        vec![fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])])],
    );
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[0]),
        vec![witness(0, &[], &[], fixture.u)],
        claimed,
    );
    assert_eq!(skolem_verdict(&snapshot, step), Ok(Some(FactId(0))));
}

#[test]
fn forall_in_an_antecedent_is_negative_and_accepted() {
    let fixture = Fixture::new();
    // (forall x. p(x)) => p(a)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let block = forall_p(&fixture)(b);
        let a = b
            .ground(Operator::Apply(fixture.a), fixture.u, &[])
            .unwrap();
        let pa = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[a])
            .unwrap();
        b.ground(Operator::Implies, fixture.bool(), &[block, pa])
            .unwrap()
    }]);
    let claimed = fixture.connect(
        Operator::Implies,
        vec![
            fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]),
            fixture.apply(fixture.p, vec![fixture.constant(fixture.a)]),
        ],
    );
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[0]),
        vec![witness(0, &[], &[], fixture.u)],
        claimed,
    );
    assert_eq!(skolem_verdict(&snapshot, step), Ok(Some(FactId(0))));
}

#[test]
fn polarity_reversal_is_refused() {
    let fixture = Fixture::new();
    let not_exists = |b: &mut QuantifiedFixtureBuilder<'_>| {
        let block = exists_p(&fixture)(b);
        b.ground(Operator::Not, fixture.bool(), &[block]).unwrap()
    };
    let (snapshot, roots) = fixture.capture(&[&forall_p(&fixture), &not_exists]);
    let p_witness = fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]);
    // A positive universal.
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[]),
        vec![witness(0, &[], &[], fixture.u)],
        p_witness.clone(),
    );
    assert_eq!(
        skolem_verdict(&snapshot, step),
        Err(Verdict::Refused(Refusal::PolarityMismatch))
    );
    // A negative existential.
    let step = skolem(
        fixture.id(1),
        location(roots[1], &[0]),
        vec![witness(0, &[], &[], fixture.u)],
        fixture.connect(Operator::Not, vec![p_witness]),
    );
    assert_eq!(
        skolem_verdict(&snapshot, step),
        Err(Verdict::Refused(Refusal::PolarityMismatch))
    );
}

#[test]
fn a_connective_without_polarity_is_refused() {
    let fixture = Fixture::new();
    // (exists x. p(x)) = p(a)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let block = exists_p(&fixture)(b);
        let a = b
            .ground(Operator::Apply(fixture.a), fixture.u, &[])
            .unwrap();
        let pa = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[a])
            .unwrap();
        b.ground(Operator::Equal, fixture.bool(), &[block, pa])
            .unwrap()
    }]);
    let claimed = fixture.connect(
        Operator::Equal,
        vec![
            fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]),
            fixture.apply(fixture.p, vec![fixture.constant(fixture.a)]),
        ],
    );
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[0]),
        vec![witness(0, &[], &[], fixture.u)],
        claimed,
    );
    assert_eq!(
        skolem_verdict(&snapshot, step),
        Err(Verdict::Refused(Refusal::NoPolarity))
    );
}

/// forall y:U. exists x:U. q(y, x)
fn forall_exists_q(
    fixture: &Fixture,
) -> impl Fn(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode + '_ {
    move |b| {
        let y = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let x = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[y, x])
            .unwrap();
        let inner = b
            .quantifier(&[fixture.u], OriginalKind::Exists, &[fixture.u], body)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], inner)
            .unwrap()
    }
}

#[test]
fn a_witness_depends_on_the_enclosing_universal() {
    let fixture = Fixture::new();
    let (snapshot, roots) = fixture.capture(&[&forall_exists_q(&fixture)]);
    let u = fixture.u;
    let step = |witness: Witness, application: ClaimNode| {
        skolem(
            fixture.id(0),
            location(roots[0], &[0]),
            vec![witness],
            ClaimNode::Forall {
                binders: Box::new([u]),
                body: Box::new(fixture.apply(fixture.q, vec![bound(0, u), application])),
            },
        )
    };
    // forall y. q(y, k(y))
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(witness(0, &[0], &[u], u), fresh(0, u, vec![bound(0, u)]))
        ),
        Ok(Some(FactId(0)))
    );
    // A constant witness drops the dependency: forall y. q(y, k) can make a
    // satisfiable input unsatisfiable.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(witness(0, &[], &[], u), fresh(0, u, vec![]))
        ),
        Err(Verdict::Refused(Refusal::WrongDependencies { position: 0 }))
    );
    // A declared argument sort with no dependency to go with it.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(witness(0, &[], &[u], u), fresh(0, u, vec![]))
        ),
        Err(Verdict::Refused(Refusal::WrongDependencies { position: 0 }))
    );
    // An extra dependency on a variable that is not in scope.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(
                witness(0, &[0, 1], &[u, u], u),
                fresh(0, u, vec![bound(0, u), bound(1, u)])
            )
        ),
        Err(Verdict::Refused(Refusal::WrongDependencies { position: 0 }))
    );
    // A dependency of another sort than its variable.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(
                witness(0, &[0], &[fixture.v], u),
                fresh(0, u, vec![bound(0, u)])
            )
        ),
        Err(Verdict::Refused(Refusal::WrongDependencies { position: 0 }))
    );
    // The enclosing universal claimed as an existential.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            skolem(
                fixture.id(0),
                location(roots[0], &[0]),
                vec![witness(0, &[0], &[u], u)],
                ClaimNode::Exists {
                    binders: Box::new([u]),
                    body: Box::new(
                        fixture.apply(fixture.q, vec![bound(0, u), fresh(0, u, vec![bound(0, u)])])
                    ),
                },
            )
        ),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([])
        }))
    );
    // The declared dependency, but the conclusion applies the witness to
    // nothing.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(witness(0, &[0], &[u], u), fresh(0, u, vec![]))
        ),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0, 1])
        }))
    );
}

#[test]
fn an_enclosing_existential_must_be_skolemized_first() {
    let fixture = Fixture::new();
    // exists y. exists x. q(y, x)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let y = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let x = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[y, x])
            .unwrap();
        let inner = b
            .quantifier(&[fixture.u], OriginalKind::Exists, &[fixture.u], body)
            .unwrap();
        b.quantifier(&[], OriginalKind::Exists, &[fixture.u], inner)
            .unwrap()
    }]);
    let u = fixture.u;
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[0]),
        vec![witness(0, &[0], &[u], u)],
        ClaimNode::Exists {
            binders: Box::new([u]),
            body: Box::new(
                fixture.apply(fixture.q, vec![bound(0, u), fresh(0, u, vec![bound(0, u)])]),
            ),
        },
    );
    assert_eq!(
        skolem_verdict(&snapshot, step),
        Err(Verdict::Refused(Refusal::OuterExistential))
    );
}

#[test]
fn a_mixed_block_takes_one_witness_per_variable_innermost_first() {
    let fixture = Fixture::new();
    // exists x:U, z:V. r(x, z)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let z = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, z])
            .unwrap();
        b.quantifier(&[], OriginalKind::Exists, &[fixture.u, fixture.v], body)
            .unwrap()
    }]);
    let (u, v) = (fixture.u, fixture.v);
    let claimed = fixture.apply(fixture.r, vec![fresh(1, u, vec![]), fresh(0, v, vec![])]);
    let step = |witnesses| {
        skolem(
            fixture.id(0),
            location(roots[0], &[]),
            witnesses,
            claimed.clone(),
        )
    };
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(vec![witness(0, &[], &[], v), witness(1, &[], &[], u)])
        ),
        Ok(Some(FactId(0)))
    );
    // The witnesses in declaration order give each the other variable's sort.
    assert_eq!(
        skolem_verdict(
            &snapshot,
            step(vec![witness(0, &[], &[], u), witness(1, &[], &[], v)])
        ),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
    // One witness for two variables.
    assert_eq!(
        skolem_verdict(&snapshot, step(vec![witness(0, &[], &[], v)])),
        Err(Verdict::Refused(Refusal::WrongLength {
            expected: 2,
            found: 1
        }))
    );
}

#[test]
fn fresh_identities_are_new_and_in_order() {
    let fixture = Fixture::new();
    let (snapshot, roots) = fixture.capture(&[&exists_p(&fixture), &exists_p(&fixture)]);
    let u = fixture.u;
    let step = |slot: usize, symbol: u32| {
        skolem(
            fixture.id(slot),
            location(roots[slot], &[]),
            vec![witness(symbol, &[], &[], u)],
            fixture.apply(fixture.p, vec![fresh(symbol, u, vec![])]),
        )
    };
    // An identity that skips the next one.
    assert_eq!(
        skolem_verdict(&snapshot, step(0, 1)),
        Err(Verdict::Refused(Refusal::SymbolOutOfOrder { position: 0 }))
    );
    // The same identity for a second source is a collision; for the same
    // source it names the same symbol again.
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(run(&mut checker, step(0, 0)), Ok(Some(FactId(0))));
    assert_eq!(run(&mut checker, step(0, 0)), Ok(Some(FactId(1))));
    assert_eq!(
        run(&mut checker, step(1, 0)),
        Err(Verdict::Refused(Refusal::SourceCollision { position: 0 }))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(run(&mut checker, step(0, 0)), Ok(Some(FactId(0))));
    assert_eq!(run(&mut checker, step(1, 1)), Ok(Some(FactId(1))));
}

#[test]
fn one_identity_for_two_variables_of_a_step_is_a_collision() {
    let fixture = Fixture::new();
    // exists x:U, y:U. q(x, y)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let x = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Exists, &[fixture.u, fixture.u], body)
            .unwrap()
    }]);
    let u = fixture.u;
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[]),
        vec![witness(0, &[], &[], u), witness(0, &[], &[], u)],
        fixture.apply(fixture.q, vec![fresh(0, u, vec![]), fresh(0, u, vec![])]),
    );
    assert_eq!(
        skolem_verdict(&snapshot, step),
        Err(Verdict::Refused(Refusal::SourceCollision { position: 1 }))
    );
}

#[test]
fn an_original_symbol_is_not_a_witness() {
    let fixture = Fixture::new();
    let (snapshot, roots) = fixture.capture(&[&exists_p(&fixture)]);
    // The conclusion puts the original constant a where the witness goes.
    let step = skolem(
        fixture.id(0),
        location(roots[0], &[]),
        vec![witness(0, &[], &[], fixture.u)],
        fixture.apply(fixture.p, vec![fixture.constant(fixture.a)]),
    );
    assert_eq!(
        skolem_verdict(&snapshot, step),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0])
        }))
    );
}

#[test]
fn retiring_a_scope_retires_its_symbols_and_facts() {
    let fixture = Fixture::new();
    let (snapshot, roots) = fixture.capture(&[&exists_p(&fixture), &|b| {
        let body = fixture.p_of_bound(b, &[fixture.u], 0);
        let negated = b.ground(Operator::Not, fixture.bool(), &[body]).unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], negated)
            .unwrap()
    }]);
    let u = fixture.u;
    let skolem_step = || {
        skolem(
            fixture.id(0),
            location(roots[0], &[]),
            vec![witness(0, &[], &[], u)],
            fixture.apply(fixture.p, vec![fresh(0, u, vec![])]),
        )
    };
    let instance_step = || {
        QuantifiedStep::UniversalInstance(UniversalInstanceClaim {
            assertion_id: fixture.id(1),
            block: location(roots[1], &[]),
            vector: Box::new([fresh(0, u, vec![])]),
            claimed: fixture.connect(
                Operator::Not,
                vec![fixture.apply(fixture.p, vec![fresh(0, u, vec![])])],
            ),
        })
    };
    // A fact of a retired scope is not live.
    let mut checker = QuantifiedChecker::new(&snapshot);
    checker.push();
    let fact = run(&mut checker, skolem_step()).unwrap().unwrap();
    let negation = run(&mut checker, instance_step()).unwrap().unwrap();
    checker.pop().unwrap();
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction { fact, negation }
        ),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
    // A retired symbol is no term of an instance.
    let mut checker = QuantifiedChecker::new(&snapshot);
    checker.push();
    run(&mut checker, skolem_step()).unwrap();
    checker.pop().unwrap();
    assert_eq!(
        run(&mut checker, instance_step()),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
    // A retired identity is not introduced again, even for its own source.
    let mut checker = QuantifiedChecker::new(&snapshot);
    checker.push();
    run(&mut checker, skolem_step()).unwrap();
    checker.pop().unwrap();
    assert_eq!(
        run(&mut checker, skolem_step()),
        Err(Verdict::Refused(Refusal::SymbolRetired { position: 0 }))
    );
    // A scope that was never opened.
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        checker.pop(),
        Err(Verdict::Refused(Refusal::ScopeUnderflow))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
}

/// exists x. p(x), and forall y. not p(y)
fn refutable(fixture: &Fixture) -> (QuerySnapshot, Vec<OriginalRootId>) {
    fixture.capture(&[&exists_p(fixture), &|b| {
        let body = fixture.p_of_bound(b, &[fixture.u], 0);
        let negated = b.ground(Operator::Not, fixture.bool(), &[body]).unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], negated)
            .unwrap()
    }])
}

#[test]
fn a_ground_refutation_through_a_skolem_step_is_accepted() {
    let fixture = Fixture::new();
    let (snapshot, roots) = refutable(&fixture);
    let u = fixture.u;
    let mut checker = QuantifiedChecker::new(&snapshot);
    let witness_fact = run(
        &mut checker,
        skolem(
            fixture.id(0),
            location(roots[0], &[]),
            vec![witness(0, &[], &[], u)],
            fixture.apply(fixture.p, vec![fresh(0, u, vec![])]),
        ),
    )
    .unwrap()
    .unwrap();
    assert_eq!(checker.finish(), StreamOutcome::Open);
    let instance_fact = run(
        &mut checker,
        QuantifiedStep::UniversalInstance(UniversalInstanceClaim {
            assertion_id: fixture.id(1),
            block: location(roots[1], &[]),
            vector: Box::new([fresh(0, u, vec![])]),
            claimed: fixture.connect(
                Operator::Not,
                vec![fixture.apply(fixture.p, vec![fresh(0, u, vec![])])],
            ),
        }),
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction {
                fact: witness_fact,
                negation: instance_fact
            }
        ),
        Ok(None)
    );
    assert_eq!(checker.finish(), StreamOutcome::Unsat);
    // A stream that derived nothing has no fact to refute with.
    let mut empty = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(
            &mut empty,
            QuantifiedStep::Contradiction {
                fact: FactId(0),
                negation: FactId(0)
            }
        ),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
}

#[test]
fn facts_that_are_not_complementary_refute_nothing() {
    let fixture = Fixture::new();
    let (snapshot, roots) = refutable(&fixture);
    let u = fixture.u;
    // p(k) by a Skolem step, then not p(a): an instance, but not the negation
    // of p(k).
    let derive = |checker: &mut QuantifiedChecker<'_>| {
        let fact = run(
            checker,
            skolem(
                fixture.id(0),
                location(roots[0], &[]),
                vec![witness(0, &[], &[], u)],
                fixture.apply(fixture.p, vec![fresh(0, u, vec![])]),
            ),
        )
        .unwrap()
        .unwrap();
        let negation = run(
            checker,
            QuantifiedStep::UniversalInstance(UniversalInstanceClaim {
                assertion_id: fixture.id(1),
                block: location(roots[1], &[]),
                vector: Box::new([fixture.constant(fixture.a)]),
                claimed: fixture.connect(
                    Operator::Not,
                    vec![fixture.apply(fixture.p, vec![fixture.constant(fixture.a)])],
                ),
            }),
        )
        .unwrap()
        .unwrap();
        (fact, negation)
    };
    let mut checker = QuantifiedChecker::new(&snapshot);
    let (fact, negation) = derive(&mut checker);
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction { fact, negation }
        ),
        Err(Verdict::Refused(Refusal::NotComplementary))
    );
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction { fact, negation }
        ),
        Err(Verdict::Refused(Refusal::Poisoned))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
    // The other way round, the second fact is no negation at all.
    let mut checker = QuantifiedChecker::new(&snapshot);
    let (fact, negation) = derive(&mut checker);
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction {
                fact: negation,
                negation: fact
            }
        ),
        Err(Verdict::Refused(Refusal::NotComplementary))
    );
}

#[test]
fn a_later_family_fails_closed() {
    let fixture = Fixture::new();
    let (snapshot, _) = refutable(&fixture);
    for family in [
        LaterFamily::ConflictInstance,
        LaterFamily::Enumerative,
        LaterFamily::ModelFinite,
        LaterFamily::Projection,
        LaterFamily::Abstraction,
    ] {
        let mut checker = QuantifiedChecker::new(&snapshot);
        let claimed = fixture.apply(fixture.p, vec![fixture.constant(fixture.a)]);
        assert_eq!(
            run(
                &mut checker,
                QuantifiedStep::Later {
                    family,
                    version: 1,
                    claimed
                }
            ),
            Err(Verdict::Refused(Refusal::UnsupportedRule(family)))
        );
        assert_eq!(checker.finish(), StreamOutcome::Rejected);
    }
}

#[test]
fn a_skolem_clause_is_never_taken_unchecked() {
    let fixture = Fixture::new();
    let (snapshot, roots) = refutable(&fixture);
    let u = fixture.u;
    let instance = || {
        QuantifiedStep::UniversalInstance(UniversalInstanceClaim {
            assertion_id: fixture.id(1),
            block: location(roots[1], &[]),
            vector: Box::new([fresh(0, u, vec![])]),
            claimed: fixture.connect(
                Operator::Not,
                vec![fixture.apply(fixture.p, vec![fresh(0, u, vec![])])],
            ),
        })
    };
    // Offered as a lemma of a later family, the witness clause p(k) is refused
    // and poisons the stream, so the refutation it would enable never counts.
    let mut checker = QuantifiedChecker::new(&snapshot);
    let lemma = fixture.apply(fixture.p, vec![fresh(0, u, vec![])]);
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Later {
                family: LaterFamily::ConflictInstance,
                version: 1,
                claimed: lemma
            }
        ),
        Err(Verdict::Refused(Refusal::UnsupportedRule(
            LaterFamily::ConflictInstance
        )))
    );
    assert_eq!(
        run(&mut checker, instance()),
        Err(Verdict::Refused(Refusal::Poisoned))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
    // Without its Skolem step, the symbol is unknown to an instance.
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(&mut checker, instance()),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
    // A standalone instance check knows no fresh symbol at all.
    let QuantifiedStep::UniversalInstance(claim) = instance() else {
        unreachable!("an instance step")
    };
    assert_eq!(
        super::check_universal_instance(&snapshot, &claim, &InstanceBudget::default(), &control()),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn a_skolem_step_is_charged_and_polled() {
    let fixture = Fixture::new();
    let (snapshot, roots) = fixture.capture(&[&exists_p(&fixture)]);
    let step = || {
        skolem(
            fixture.id(0),
            location(roots[0], &[]),
            vec![witness(0, &[], &[], fixture.u)],
            fixture.apply(fixture.p, vec![fresh(0, fixture.u, vec![])]),
        )
    };
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        checker.step(step(), &InstanceBudget { nodes: 1 }, &control()),
        Err(Verdict::Incomplete {
            bound: super::InstanceBound::Nodes,
            operation: super::InstanceOperation::ReconstructBody,
        })
    );
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = crate::check_control::CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        checker.step(step(), &InstanceBudget::default(), &stopped),
        Err(Verdict::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
}

#[test]
fn dependencies_follow_the_enclosing_variables_outermost_first() {
    let fixture = Fixture::new();
    let u = fixture.u;
    // forall y. forall z. exists x. q(x, y)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let x = b.bound(&[u, u, u], 0).unwrap();
        let y = b.bound(&[u, u, u], 2).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, y])
            .unwrap();
        let inner = b
            .quantifier(&[u, u], OriginalKind::Exists, &[u], body)
            .unwrap();
        let middle = b
            .quantifier(&[u], OriginalKind::Forall, &[u], inner)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[u], middle)
            .unwrap()
    }]);
    let step = |dependencies: &[u32], arguments: Vec<ClaimNode>| {
        let body = fixture.apply(fixture.q, vec![fresh(0, u, arguments), bound(1, u)]);
        skolem(
            fixture.id(0),
            location(roots[0], &[0, 0]),
            vec![witness(0, dependencies, &[u, u], u)],
            ClaimNode::Forall {
                binders: Box::new([u]),
                body: Box::new(ClaimNode::Forall {
                    binders: Box::new([u]),
                    body: Box::new(body),
                }),
            },
        )
    };
    // forall y. forall z. q(k(y, z), y): y is index 1 and z index 0.
    assert_eq!(
        skolem_verdict(&snapshot, step(&[1, 0], vec![bound(1, u), bound(0, u)])),
        Ok(Some(FactId(0)))
    );
    assert_eq!(
        skolem_verdict(&snapshot, step(&[0, 1], vec![bound(0, u), bound(1, u)])),
        Err(Verdict::Refused(Refusal::WrongDependencies { position: 0 }))
    );
    // The right dependencies, but the conclusion applies k(z, y).
    assert_eq!(
        skolem_verdict(&snapshot, step(&[1, 0], vec![bound(0, u), bound(1, u)])),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0, 0, 0])
        }))
    );
}

#[test]
fn witness_identities_follow_the_variables() {
    let fixture = Fixture::new();
    let u = fixture.u;
    // exists x:U, y:U. q(x, y)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let x = b.bound(&[u, u], 1).unwrap();
        let y = b.bound(&[u, u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Exists, &[u, u], body)
            .unwrap()
    }]);
    let step = |claimed| {
        skolem(
            fixture.id(0),
            location(roots[0], &[]),
            vec![witness(0, &[], &[], u), witness(1, &[], &[], u)],
            claimed,
        )
    };
    // y is index 0, so its witness is identity 0: q(k1, k0).
    let claimed = fixture.apply(fixture.q, vec![fresh(1, u, vec![]), fresh(0, u, vec![])]);
    assert_eq!(
        skolem_verdict(&snapshot, step(claimed)),
        Ok(Some(FactId(0)))
    );
    let swapped = fixture.apply(fixture.q, vec![fresh(0, u, vec![]), fresh(1, u, vec![])]);
    assert_eq!(
        skolem_verdict(&snapshot, step(swapped)),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([1])
        }))
    );
}

#[test]
fn a_term_beside_the_block_keeps_its_variables() {
    let fixture = Fixture::new();
    let u = fixture.u;
    // forall y. q(y, a) and exists x. p(x)
    let (snapshot, roots) = fixture.capture(&[&|b| {
        let y = b.bound(&[u], 0).unwrap();
        let a = b.ground(Operator::Apply(fixture.a), u, &[]).unwrap();
        let left = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[y, a])
            .unwrap();
        let body = fixture.p_of_bound(b, &[u, u], 0);
        let right = b
            .quantifier(&[u], OriginalKind::Exists, &[u], body)
            .unwrap();
        let both = b
            .ground(Operator::And, fixture.bool(), &[left, right])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[u], both).unwrap()
    }]);
    let step = |beside: ClaimNode| {
        let both = fixture.connect(
            Operator::And,
            vec![
                fixture.apply(fixture.q, vec![beside, fixture.constant(fixture.a)]),
                fixture.apply(fixture.p, vec![fresh(0, u, vec![bound(0, u)])]),
            ],
        );
        skolem(
            fixture.id(0),
            location(roots[0], &[0, 1]),
            vec![witness(0, &[0], &[u], u)],
            ClaimNode::Forall {
                binders: Box::new([u]),
                body: Box::new(both),
            },
        )
    };
    assert_eq!(
        skolem_verdict(&snapshot, step(bound(0, u))),
        Ok(Some(FactId(0)))
    );
    assert_eq!(
        skolem_verdict(&snapshot, step(bound(1, u))),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0, 0, 0])
        }))
    );
}

#[test]
fn a_fresh_symbol_has_its_registered_signature() {
    let fixture = Fixture::new();
    let (u, v) = (fixture.u, fixture.v);
    let forall_r = |b: &mut QuantifiedFixtureBuilder<'_>| {
        let a = b.ground(Operator::Apply(fixture.a), u, &[]).unwrap();
        let z = b.bound(&[v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[a, z])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[v], body).unwrap()
    };
    let forall_not_p = |b: &mut QuantifiedFixtureBuilder<'_>| {
        let body = fixture.p_of_bound(b, &[u], 0);
        let negated = b.ground(Operator::Not, fixture.bool(), &[body]).unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[u], negated)
            .unwrap()
    };
    let (snapshot, roots) = fixture.capture(&[&exists_p(&fixture), &forall_r, &forall_not_p]);
    let introduce = |checker: &mut QuantifiedChecker<'_>| {
        run(
            checker,
            skolem(
                fixture.id(0),
                location(roots[0], &[]),
                vec![witness(0, &[], &[], u)],
                fixture.apply(fixture.p, vec![fresh(0, u, vec![])]),
            ),
        )
        .unwrap();
    };
    let instance = |slot: usize, term: ClaimNode, claimed: ClaimNode| {
        let mut checker = QuantifiedChecker::new(&snapshot);
        introduce(&mut checker);
        run(
            &mut checker,
            QuantifiedStep::UniversalInstance(UniversalInstanceClaim {
                assertion_id: fixture.id(slot),
                block: location(roots[slot], &[]),
                vector: Box::new([term]),
                claimed,
            }),
        )
    };
    // k is of sort U; labelled V it would stand for the V variable z.
    let as_v = fresh(0, v, vec![]);
    assert_eq!(
        instance(
            1,
            as_v.clone(),
            fixture.apply(fixture.r, vec![fixture.constant(fixture.a), as_v])
        ),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
    // k is a constant; applied to a it is no term of the signature.
    let applied = fresh(0, u, vec![fixture.constant(fixture.a)]);
    assert_eq!(
        instance(
            2,
            applied.clone(),
            fixture.connect(Operator::Not, vec![fixture.apply(fixture.p, vec![applied])])
        ),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
}
