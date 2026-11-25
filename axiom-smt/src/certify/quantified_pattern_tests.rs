use super::{
    ClaimNode, FactId, FreshSymbol, InstanceBudget, LaterFamily, PatternInstanceClaim,
    QuantifiedChecker, QuantifiedRefutation, QuantifiedStep, Refusal, SkolemClaim, StreamOutcome,
    UniversalInstanceClaim, Verdict, Witness,
};
use crate::check_control::{CheckControl, StopReason};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CancellationToken, CheckLimits, QuerySnapshot};
use crate::session::{AssertionId, Session};
use crate::term::quantified::{
    OriginalBinderLocation, OriginalKind, OriginalPatternId, OriginalRootId,
};
use crate::term::{Declaration, Operator, Sort};

const SLOTS: usize = 4;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// Sort U, constants a, b, c and k of sort U, functions f and g (U to U),
/// predicates p (U) and r (U U), and four assertion slots. The session is
/// kept, with the slots in an opened scope when `scoped`, so a test can retire
/// the query by closing it.
struct Fixture {
    session: Session,
    seed: QuerySnapshot,
    u: Sort,
    a: Declaration,
    b: Declaration,
    c: Declaration,
    k: Declaration,
    f: Declaration,
    g: Declaration,
    p: Declaration,
    r: Declaration,
}

impl Fixture {
    fn new(scoped: bool) -> Self {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], u).unwrap();
        let b = session.declare("b", &[], u).unwrap();
        let c = session.declare("c", &[], u).unwrap();
        let k = session.declare("k", &[], u).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let g = session.declare("g", &[u], u).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let r = session.declare("r", &[u, u], session.bool_sort()).unwrap();
        if scoped {
            session.push(1).unwrap();
        }
        let yes = session.bool_const(true).unwrap();
        for _ in 0..SLOTS {
            session.assert(yes, None).unwrap();
        }
        let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Self {
            session,
            seed,
            u,
            a,
            b,
            c,
            k,
            f,
            g,
            p,
            r,
        }
    }

    fn bool(&self) -> Sort {
        self.seed.bool_sort()
    }

    fn id(&self, slot: usize) -> AssertionId {
        self.seed.assertions()[slot].id
    }

    /// Capture what `build` asserts and declares as triggers; returns the
    /// snapshot and every slot's root identity.
    fn capture(
        &self,
        build: impl FnOnce(&mut QuantifiedFixtureBuilder<'_>),
    ) -> (QuerySnapshot, Vec<OriginalRootId>) {
        let mut builder = QuantifiedFixtureBuilder::new(&self.seed).unwrap();
        build(&mut builder);
        let snapshot = builder.finish(&control()).unwrap();
        let roots = (0..SLOTS)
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

    /// An application in the original syntax.
    fn node(
        &self,
        b: &mut QuantifiedFixtureBuilder<'_>,
        declaration: Declaration,
        arguments: &[FixtureNode],
    ) -> FixtureNode {
        let sort = if declaration == self.p || declaration == self.r {
            self.bool()
        } else {
            self.u
        };
        b.ground(Operator::Apply(declaration), sort, arguments)
            .unwrap()
    }

    fn forall(
        &self,
        b: &mut QuantifiedFixtureBuilder<'_>,
        binders: &[Sort],
        body: FixtureNode,
    ) -> FixtureNode {
        b.quantifier(&[], OriginalKind::Forall, binders, body)
            .unwrap()
    }

    fn constant(&self, declaration: Declaration) -> ClaimNode {
        self.term(declaration, vec![])
    }

    /// An application of sort U.
    fn term(&self, declaration: Declaration, arguments: Vec<ClaimNode>) -> ClaimNode {
        ClaimNode::Ground {
            operator: Operator::Apply(declaration),
            sort: self.u,
            arguments: arguments.into_boxed_slice(),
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

    /// The four trigger formulas:
    /// - slot 0: forall x. p(f(x)), trigger {f(x)};
    /// - slot 1: forall x y. r(f(x), g(y)), triggers {f(x), g(y)} and {f(x)};
    /// - slot 2: forall x. g(x) = c, no trigger;
    /// - slot 3: forall y. p(f(g(y))), trigger {f(g(y))}.
    fn triggers(&self) -> (QuerySnapshot, Vec<OriginalRootId>) {
        let u = self.u;
        self.capture(|b| {
            let x = b.bound(&[u], 0).unwrap();
            let fx = self.node(b, self.f, &[x]);
            let body = self.node(b, self.p, &[fx]);
            let root = self.forall(b, &[u], body);
            b.assertion(self.id(0), root).unwrap();
            b.pattern(0, &[], &[fx]);

            let x = b.bound(&[u, u], 1).unwrap();
            let y = b.bound(&[u, u], 0).unwrap();
            let fx = self.node(b, self.f, &[x]);
            let gy = self.node(b, self.g, &[y]);
            let body = self.node(b, self.r, &[fx, gy]);
            let root = self.forall(b, &[u, u], body);
            b.assertion(self.id(1), root).unwrap();
            b.pattern(1, &[], &[fx, gy]);
            b.pattern(1, &[], &[fx]);

            let x = b.bound(&[u], 0).unwrap();
            let gx = self.node(b, self.g, &[x]);
            let c = self.node(b, self.c, &[]);
            let body = b.ground(Operator::Equal, self.bool(), &[gx, c]).unwrap();
            let root = self.forall(b, &[u], body);
            b.assertion(self.id(2), root).unwrap();

            let y = b.bound(&[u], 0).unwrap();
            let gy = self.node(b, self.g, &[y]);
            let fgy = self.node(b, self.f, &[gy]);
            let body = self.node(b, self.p, &[fgy]);
            let root = self.forall(b, &[u], body);
            b.assertion(self.id(3), root).unwrap();
            b.pattern(3, &[], &[fgy]);
        })
    }

    /// Slot 0: not (forall x. p(x)); slot 1: forall x. p(x).
    fn refutable(&self) -> (QuerySnapshot, Vec<OriginalRootId>) {
        let u = self.u;
        self.capture(|b| {
            for slot in 0..2 {
                let x = b.bound(&[u], 0).unwrap();
                let body = self.node(b, self.p, &[x]);
                let mut root = self.forall(b, &[u], body);
                if slot == 0 {
                    root = b.ground(Operator::Not, self.bool(), &[root]).unwrap();
                }
                b.assertion(self.id(slot), root).unwrap();
            }
        })
    }

    /// The equation `left = right`.
    fn equal(&self, left: ClaimNode, right: ClaimNode) -> ClaimNode {
        self.connect(Operator::Equal, vec![left, right])
    }
}

/// The trigger groups declared on the root block of `root`.
fn groups(snapshot: &QuerySnapshot, root: OriginalRootId) -> Vec<OriginalPatternId> {
    snapshot
        .original_view()
        .unwrap()
        .patterns(&location(root, &[]))
        .unwrap()
        .map(|group| group.id)
        .collect()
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

fn instance(
    assertion_id: AssertionId,
    root: OriginalRootId,
    vector: Vec<ClaimNode>,
    claimed: ClaimNode,
) -> UniversalInstanceClaim {
    UniversalInstanceClaim {
        assertion_id,
        block: location(root, &[]),
        vector: vector.into_boxed_slice(),
        claimed,
    }
}

fn pattern(
    instance: UniversalInstanceClaim,
    trigger: OriginalPatternId,
    matches: Vec<ClaimNode>,
    equalities: &[FactId],
) -> QuantifiedStep {
    QuantifiedStep::PatternInstance(PatternInstanceClaim {
        instance,
        trigger,
        matches: matches.into_boxed_slice(),
        equalities: equalities.into(),
    })
}

fn run(
    checker: &mut QuantifiedChecker<'_>,
    step: QuantifiedStep,
) -> Result<Option<FactId>, Verdict> {
    checker.step(step, &InstanceBudget::default(), &control())
}

/// The slot 0 trigger step instantiated at `x` and matched by `matched`.
fn p_of_f(
    fixture: &Fixture,
    snapshot: &QuerySnapshot,
    roots: &[OriginalRootId],
    x: ClaimNode,
    matched: ClaimNode,
    equalities: &[FactId],
) -> QuantifiedStep {
    let claimed = fixture.apply(fixture.p, vec![fixture.term(fixture.f, vec![x.clone()])]);
    pattern(
        instance(fixture.id(0), roots[0], vec![x], claimed),
        groups(snapshot, roots[0])[0],
        vec![matched],
        equalities,
    )
}

/// The slot 2 instance g(x) = c, an equality fact.
fn g_is_c(fixture: &Fixture, roots: &[OriginalRootId], x: Declaration) -> QuantifiedStep {
    let claimed = fixture.equal(
        fixture.term(fixture.g, vec![fixture.constant(x)]),
        fixture.constant(fixture.c),
    );
    QuantifiedStep::UniversalInstance(instance(
        fixture.id(2),
        roots[2],
        vec![fixture.constant(x)],
        claimed,
    ))
}

/// The slot 3 trigger step at a, p(f(g(a))), matched by f(c).
fn p_of_f_of_g(
    fixture: &Fixture,
    snapshot: &QuerySnapshot,
    roots: &[OriginalRootId],
    equalities: &[FactId],
) -> QuantifiedStep {
    let ga = fixture.term(fixture.g, vec![fixture.constant(fixture.a)]);
    let claimed = fixture.apply(fixture.p, vec![fixture.term(fixture.f, vec![ga])]);
    pattern(
        instance(
            fixture.id(3),
            roots[3],
            vec![fixture.constant(fixture.a)],
            claimed,
        ),
        groups(snapshot, roots[3])[0],
        vec![fixture.term(fixture.f, vec![fixture.constant(fixture.c)])],
        equalities,
    )
}

/// The slot 1 multi-pattern step at x := `x`, y := `y`.
fn r_of_f_g(
    fixture: &Fixture,
    snapshot: &QuerySnapshot,
    roots: &[OriginalRootId],
    (x, y): (Declaration, Declaration),
    group: usize,
    matches: Vec<ClaimNode>,
) -> QuantifiedStep {
    let claimed = fixture.apply(
        fixture.r,
        vec![
            fixture.term(fixture.f, vec![fixture.constant(x)]),
            fixture.term(fixture.g, vec![fixture.constant(y)]),
        ],
    );
    pattern(
        instance(
            fixture.id(1),
            roots[1],
            vec![fixture.constant(y), fixture.constant(x)],
            claimed,
        ),
        groups(snapshot, roots[1])[group],
        matches,
        &[],
    )
}

#[test]
fn a_checked_trigger_is_accepted() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let a = fixture.constant(fixture.a);
    let fa = fixture.term(fixture.f, vec![a.clone()]);
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(
            &mut checker,
            p_of_f(&fixture, &snapshot, &roots, a, fa, &[])
        ),
        Ok(Some(FactId(0)))
    );
    assert_eq!(checker.finish(), StreamOutcome::Open);
}

#[test]
fn a_multi_pattern_is_accepted() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let (a, b) = (fixture.a, fixture.b);
    let fa = fixture.term(fixture.f, vec![fixture.constant(a)]);
    let gb = fixture.term(fixture.g, vec![fixture.constant(b)]);
    let mut checker = QuantifiedChecker::new(&snapshot);
    let step = r_of_f_g(
        &fixture,
        &snapshot,
        &roots,
        (a, b),
        0,
        vec![fa.clone(), gb.clone()],
    );
    assert_eq!(run(&mut checker, step), Ok(Some(FactId(0))));
    // The matches follow the group's order.
    let step = r_of_f_g(
        &fixture,
        &snapshot,
        &roots,
        (a, b),
        0,
        vec![gb.clone(), fa.clone()],
    );
    assert_eq!(
        run(&mut QuantifiedChecker::new(&snapshot), step),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
    // A valid instance at x := b, y := a is not what f(a), g(b) matched.
    let step = r_of_f_g(&fixture, &snapshot, &roots, (b, a), 0, vec![fa, gb]);
    assert_eq!(
        run(&mut QuantifiedChecker::new(&snapshot), step),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
}

#[test]
fn a_missing_trigger_is_refused() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let a = fixture.constant(fixture.a);
    // Slot 2 declares no trigger: its valid instance is accepted unlabelled,
    // and refused as a pattern instance under another block's group.
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(&mut checker, g_is_c(&fixture, &roots, fixture.a)),
        Ok(Some(FactId(0)))
    );
    let QuantifiedStep::UniversalInstance(claim) = g_is_c(&fixture, &roots, fixture.a) else {
        unreachable!("an instance step")
    };
    let ga = fixture.term(fixture.g, vec![a.clone()]);
    let step = pattern(claim, groups(&snapshot, roots[0])[0], vec![ga], &[]);
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(&mut checker, step),
        Err(Verdict::Refused(Refusal::UnknownTrigger))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
    // Slot 0 under the group of slot 1.
    let fa = fixture.term(fixture.f, vec![a.clone()]);
    let QuantifiedStep::PatternInstance(mut claim) =
        p_of_f(&fixture, &snapshot, &roots, a, fa, &[])
    else {
        unreachable!("a pattern step")
    };
    claim.trigger = groups(&snapshot, roots[1])[0];
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::PatternInstance(claim)
        ),
        Err(Verdict::Refused(Refusal::UnknownTrigger))
    );
}

#[test]
fn a_missing_substitution_is_refused() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let (a, b) = (fixture.a, fixture.b);
    let fa = fixture.term(fixture.f, vec![fixture.constant(a)]);
    let gb = fixture.term(fixture.g, vec![fixture.constant(b)]);
    // The group {f(x)} binds no y, the innermost variable.
    let step = r_of_f_g(&fixture, &snapshot, &roots, (a, b), 1, vec![fa.clone()]);
    assert_eq!(
        run(&mut QuantifiedChecker::new(&snapshot), step),
        Err(Verdict::Refused(Refusal::UncoveredVariable { position: 0 }))
    );
    // A match missing from the group.
    let step = r_of_f_g(&fixture, &snapshot, &roots, (a, b), 0, vec![fa.clone()]);
    assert_eq!(
        run(&mut QuantifiedChecker::new(&snapshot), step),
        Err(Verdict::Refused(Refusal::MatchCount {
            expected: 2,
            found: 1
        }))
    );
    // A binding missing from the vector.
    let QuantifiedStep::PatternInstance(mut claim) =
        r_of_f_g(&fixture, &snapshot, &roots, (a, b), 0, vec![fa, gb])
    else {
        unreachable!("a pattern step")
    };
    claim.instance.vector = Box::new([fixture.constant(b)]);
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::PatternInstance(claim)
        ),
        Err(Verdict::Refused(Refusal::WrongLength {
            expected: 2,
            found: 1
        }))
    );
}

#[test]
fn a_match_must_be_the_instantiated_pattern() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let a = fixture.constant(fixture.a);
    let b = fixture.constant(fixture.b);
    let fb = fixture.term(fixture.f, vec![b.clone()]);
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(
            &mut checker,
            p_of_f(&fixture, &snapshot, &roots, a.clone(), fb.clone(), &[])
        ),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
    // The stream accepts nothing more.
    assert_eq!(
        run(
            &mut checker,
            p_of_f(&fixture, &snapshot, &roots, b.clone(), fb.clone(), &[])
        ),
        Err(Verdict::Refused(Refusal::Poisoned))
    );
    // A whole pattern-shaped term, another function of the same shape, or a
    // bound variable is not the match of f(a).
    let pfa = fixture.apply(fixture.p, vec![fixture.term(fixture.f, vec![a.clone()])]);
    let ga = fixture.term(fixture.g, vec![a.clone()]);
    let variable = ClaimNode::Bound {
        index: 0,
        sort: fixture.u,
    };
    for matched in [pfa, ga, variable] {
        assert_eq!(
            run(
                &mut QuantifiedChecker::new(&snapshot),
                p_of_f(&fixture, &snapshot, &roots, a.clone(), matched, &[])
            ),
            Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
        );
    }
    // A matched trigger does not excuse a wrong conclusion.
    let QuantifiedStep::PatternInstance(mut claim) = p_of_f(
        &fixture,
        &snapshot,
        &roots,
        a.clone(),
        fixture.term(fixture.f, vec![a]),
        &[],
    ) else {
        unreachable!("a pattern step")
    };
    claim.instance.claimed = fixture.apply(fixture.p, vec![fb]);
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::PatternInstance(claim)
        ),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0, 0])
        }))
    );
}

#[test]
fn equality_support_from_an_earlier_checked_premise_is_accepted() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let mut checker = QuantifiedChecker::new(&snapshot);
    let equality = run(&mut checker, g_is_c(&fixture, &roots, fixture.a))
        .unwrap()
        .unwrap();
    // f(g(y)) at y := a matches f(c) through g(a) = c.
    assert_eq!(
        run(
            &mut checker,
            p_of_f_of_g(&fixture, &snapshot, &roots, &[equality])
        ),
        Ok(Some(FactId(1)))
    );
    // The other orientation: f(x) at x := c matches f(g(a)).
    let fga = fixture.term(
        fixture.f,
        vec![fixture.term(fixture.g, vec![fixture.constant(fixture.a)])],
    );
    let c = fixture.constant(fixture.c);
    assert_eq!(
        run(
            &mut checker,
            p_of_f(
                &fixture,
                &snapshot,
                &roots,
                c.clone(),
                fga.clone(),
                &[equality]
            )
        ),
        Ok(Some(FactId(2)))
    );
    // The premise joins exactly g(a) and c: it does not make f(b) a match.
    let QuantifiedStep::PatternInstance(mut claim) =
        p_of_f_of_g(&fixture, &snapshot, &roots, &[equality])
    else {
        unreachable!("a pattern step")
    };
    claim.matches = Box::new([fixture.term(fixture.f, vec![fixture.constant(fixture.b)])]);
    assert_eq!(
        run(&mut checker, QuantifiedStep::PatternInstance(claim)),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
    // Without the premise neither matches.
    let mut checker = QuantifiedChecker::new(&snapshot);
    run(&mut checker, g_is_c(&fixture, &roots, fixture.a)).unwrap();
    assert_eq!(
        run(&mut checker, p_of_f_of_g(&fixture, &snapshot, &roots, &[])),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
    let mut checker = QuantifiedChecker::new(&snapshot);
    run(&mut checker, g_is_c(&fixture, &roots, fixture.a)).unwrap();
    assert_eq!(
        run(
            &mut checker,
            p_of_f(&fixture, &snapshot, &roots, c, fga, &[])
        ),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
}

#[test]
fn a_stale_equality_guard_is_refused() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    // An equality from a closed scope.
    let mut checker = QuantifiedChecker::new(&snapshot);
    checker.push();
    let equality = run(&mut checker, g_is_c(&fixture, &roots, fixture.a))
        .unwrap()
        .unwrap();
    checker.pop().unwrap();
    assert_eq!(
        run(
            &mut checker,
            p_of_f_of_g(&fixture, &snapshot, &roots, &[equality])
        ),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
    // An equality of an earlier stream, or one never derived.
    for cited in [equality, FactId(7)] {
        assert_eq!(
            run(
                &mut QuantifiedChecker::new(&snapshot),
                p_of_f_of_g(&fixture, &snapshot, &roots, &[cited])
            ),
            Err(Verdict::Refused(Refusal::UnknownFact))
        );
    }
    // A live fact that is no equation.
    let mut checker = QuantifiedChecker::new(&snapshot);
    let a = fixture.constant(fixture.a);
    let fa = fixture.term(fixture.f, vec![a.clone()]);
    let fact = run(
        &mut checker,
        p_of_f(&fixture, &snapshot, &roots, a, fa, &[]),
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        run(
            &mut checker,
            p_of_f_of_g(&fixture, &snapshot, &roots, &[fact])
        ),
        Err(Verdict::Refused(Refusal::NotAnEquality { position: 0 }))
    );
    // A live equation of other terms: g(b) = c.
    let mut checker = QuantifiedChecker::new(&snapshot);
    let other = run(&mut checker, g_is_c(&fixture, &roots, fixture.b))
        .unwrap()
        .unwrap();
    assert_eq!(
        run(
            &mut checker,
            p_of_f_of_g(&fixture, &snapshot, &roots, &[other])
        ),
        Err(Verdict::Refused(Refusal::MatchDiffers { term: 0 }))
    );
}

#[test]
fn a_pattern_instance_is_charged_and_polled() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let (a, b) = (fixture.a, fixture.b);
    let step = || {
        r_of_f_g(
            &fixture,
            &snapshot,
            &roots,
            (a, b),
            0,
            vec![
                fixture.term(fixture.f, vec![fixture.constant(a)]),
                fixture.term(fixture.g, vec![fixture.constant(b)]),
            ],
        )
    };
    let unlabelled = || {
        let QuantifiedStep::PatternInstance(claim) = step() else {
            unreachable!("a pattern step")
        };
        QuantifiedStep::UniversalInstance(claim.instance)
    };
    // The smallest budget that accepts each step; every smaller one is
    // incomplete.
    let least = |step: &dyn Fn() -> QuantifiedStep| {
        (0..256)
            .find(|&nodes| {
                let verdict = QuantifiedChecker::new(&snapshot).step(
                    step(),
                    &InstanceBudget { nodes },
                    &control(),
                );
                match verdict {
                    Ok(_) => true,
                    Err(Verdict::Incomplete { .. }) => false,
                    Err(verdict) => panic!("{verdict:?}"),
                }
            })
            .unwrap()
    };
    // Beyond the instance: the coverage walk visits two terms of two nodes
    // (4), and each of the two matches charges its application, its variable
    // pair, the reconstruction of the variable and the comparison of the
    // vector entry (8).
    assert_eq!(least(&step), least(&unlabelled) + 12);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        checker.step(step(), &InstanceBudget::default(), &stopped),
        Err(Verdict::Stopped(StopReason::Cancelled))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
}

#[test]
fn later_families_are_closed_and_versioned() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.triggers();
    let a = fixture.constant(fixture.a);
    let fa = fixture.term(fixture.f, vec![a.clone()]);
    for family in [
        LaterFamily::ConflictInstance,
        LaterFamily::Enumerative,
        LaterFamily::ModelFinite,
        LaterFamily::Projection,
        LaterFamily::Abstraction,
    ] {
        for version in [0, 1, 2, u32::MAX] {
            let mut checker = QuantifiedChecker::new(&snapshot);
            let claimed = fixture.apply(fixture.p, vec![fa.clone()]);
            assert_eq!(
                run(
                    &mut checker,
                    QuantifiedStep::Later {
                        family,
                        version,
                        claimed
                    }
                ),
                Err(Verdict::Refused(Refusal::UnsupportedRule(family)))
            );
            // No handle was created, and the stream takes no further step.
            assert_eq!(
                run(
                    &mut checker,
                    p_of_f(&fixture, &snapshot, &roots, a.clone(), fa.clone(), &[])
                ),
                Err(Verdict::Refused(Refusal::Poisoned))
            );
            assert_eq!(checker.finish(), StreamOutcome::Rejected);
        }
    }
}

/// A test-only publication consumer: it publishes a stream's UNSAT artifact,
/// and only an artifact of the query it is given.
#[derive(Default)]
struct Publisher {
    published: Vec<QuantifiedRefutation>,
}

impl Publisher {
    fn publish(
        &mut self,
        checker: QuantifiedChecker<'_>,
        current: &QuerySnapshot,
    ) -> Result<u32, StreamOutcome> {
        let refutation = checker.finalize()?;
        assert!(refutation.refutes(current));
        let facts = refutation.facts();
        self.published.push(refutation);
        Ok(facts)
    }
}

/// The refutation of `refutable`: a witness k for not (forall x. p(x)), the
/// instance p(k), and the contradiction.
fn refutation(fixture: &Fixture, roots: &[OriginalRootId]) -> Vec<QuantifiedStep> {
    let u = fixture.u;
    let k = || fresh(0, u, vec![]);
    vec![
        QuantifiedStep::SkolemWitness(SkolemClaim {
            assertion_id: fixture.id(0),
            block: location(roots[0], &[0]),
            witnesses: Box::new([Witness {
                symbol: FreshSymbol(0),
                dependencies: Box::new([]),
                arguments: Box::new([]),
                result: u,
            }]),
            claimed: fixture.connect(Operator::Not, vec![fixture.apply(fixture.p, vec![k()])]),
        }),
        QuantifiedStep::UniversalInstance(instance(
            fixture.id(1),
            roots[1],
            vec![k()],
            fixture.apply(fixture.p, vec![k()]),
        )),
        QuantifiedStep::Contradiction {
            fact: FactId(1),
            negation: FactId(0),
        },
    ]
}

/// A step the checker refuses: the instance of slot 1 at a, claimed at b.
fn corrupt(fixture: &Fixture, roots: &[OriginalRootId]) -> QuantifiedStep {
    QuantifiedStep::UniversalInstance(instance(
        fixture.id(1),
        roots[1],
        vec![fixture.constant(fixture.a)],
        fixture.apply(fixture.p, vec![fixture.constant(fixture.b)]),
    ))
}

#[test]
fn an_unfinished_stream_exposes_no_artifact() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.refutable();
    let mut publisher = Publisher::default();
    for length in 0..3 {
        let mut checker = QuantifiedChecker::new(&snapshot);
        for step in refutation(&fixture, &roots).into_iter().take(length) {
            run(&mut checker, step).unwrap();
        }
        assert_eq!(
            publisher.publish(checker, &snapshot),
            Err(StreamOutcome::Open)
        );
    }
    assert!(publisher.published.is_empty());
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut checker, step).unwrap();
    }
    assert_eq!(publisher.publish(checker, &snapshot), Ok(2));
    assert_eq!(publisher.published.len(), 1);
}

#[test]
fn a_poisoned_stream_exposes_no_artifact() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.refutable();
    let mut publisher = Publisher::default();
    // A refuted stream whose last step is refused.
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut checker, step).unwrap();
    }
    assert_eq!(checker.finish(), StreamOutcome::Unsat);
    assert!(matches!(
        run(&mut checker, corrupt(&fixture, &roots)),
        Err(Verdict::Refused(Refusal::ConclusionDiffers { .. }))
    ));
    assert_eq!(
        publisher.publish(checker, &snapshot),
        Err(StreamOutcome::Rejected)
    );
    // A refused first step, then every step of a valid refutation.
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert!(run(&mut checker, corrupt(&fixture, &roots)).is_err());
    for step in refutation(&fixture, &roots) {
        assert_eq!(
            run(&mut checker, step),
            Err(Verdict::Refused(Refusal::Poisoned))
        );
    }
    assert_eq!(checker.pop(), Err(Verdict::Refused(Refusal::Poisoned)));
    assert_eq!(
        publisher.publish(checker, &snapshot),
        Err(StreamOutcome::Rejected)
    );
    // A later-family step after the contradiction.
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut checker, step).unwrap();
    }
    let claimed = fixture.apply(fixture.p, vec![fixture.constant(fixture.a)]);
    assert!(run(
        &mut checker,
        QuantifiedStep::Later {
            family: LaterFamily::Abstraction,
            version: 1,
            claimed
        }
    )
    .is_err());
    assert_eq!(
        publisher.publish(checker, &snapshot),
        Err(StreamOutcome::Rejected)
    );
    assert!(publisher.published.is_empty());
}

#[test]
fn a_retired_query_exposes_no_artifact() {
    let mut fixture = Fixture::new(true);
    let (snapshot, roots) = fixture.refutable();
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut checker, step).unwrap();
    }
    assert_eq!(checker.finish(), StreamOutcome::Unsat);
    // Closing the scope that holds the assertions retires the query: its
    // refutation is no longer of a live query.
    fixture.session.pop(1).unwrap();
    assert_eq!(checker.finish(), StreamOutcome::Stale);
    let mut publisher = Publisher::default();
    assert_eq!(
        publisher.publish(checker, &snapshot),
        Err(StreamOutcome::Stale)
    );
    assert!(publisher.published.is_empty());
}

#[test]
fn the_next_stream_recovers_exactly() {
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.refutable();
    let mut publisher = Publisher::default();
    // A stream that never failed, for comparison.
    let mut pristine = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut pristine, step).unwrap();
    }
    let expected = pristine.finalize().unwrap();
    // The first stream: two accepted steps, then a refused one.
    let mut first = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots).into_iter().take(2) {
        run(&mut first, step).unwrap();
    }
    assert!(run(&mut first, corrupt(&fixture, &roots)).is_err());
    let [_, _, contradiction] = <[QuantifiedStep; 3]>::try_from(refutation(&fixture, &roots))
        .ok()
        .unwrap();
    assert_eq!(
        run(&mut first, contradiction),
        Err(Verdict::Refused(Refusal::Poisoned))
    );
    assert_eq!(
        publisher.publish(first, &snapshot),
        Err(StreamOutcome::Rejected)
    );
    // The next stream over the same originals is checked from nothing and
    // gives the same artifact as the pristine stream.
    let mut next = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut next, step).unwrap();
    }
    assert_eq!(publisher.publish(next, &snapshot), Ok(expected.facts()));
    assert_eq!(publisher.published.len(), 1);
    assert!(expected.refutes(&snapshot));
    // Nothing of the first stream is live in a new one: neither its facts
    // nor its witness.
    let mut stale = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(
            &mut stale,
            QuantifiedStep::Contradiction {
                fact: FactId(1),
                negation: FactId(0)
            }
        ),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
    let [_, witness_instance, _] = <[QuantifiedStep; 3]>::try_from(refutation(&fixture, &roots))
        .ok()
        .unwrap();
    assert_eq!(
        run(&mut QuantifiedChecker::new(&snapshot), witness_instance),
        Err(Verdict::Refused(Refusal::SortMismatch { position: 0 }))
    );
    // An artifact is of its own capture only.
    let (recaptured, _) = fixture.refutable();
    assert!(!expected.refutes(&recaptured));
}

/// The checker fixtures' reference statuses: file, sha256, expected status,
/// cvc5, Z3.
const STATUSES: &str =
    include_str!("../../tests/fixtures/quantified-certification/check-statuses.tsv");

fn reference_status(file: &str) -> &'static str {
    let row = STATUSES
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .find(|cells| cells[0] == file)
        .unwrap();
    row[2]
}

#[test]
fn reference_fixtures_have_both_solvers_equal() {
    let fixtures = [
        (
            "check-instance-unsat.smt2",
            include_str!("../../tests/fixtures/quantified-certification/check-instance-unsat.smt2"),
        ),
        (
            "check-witness-sat.smt2",
            include_str!("../../tests/fixtures/quantified-certification/check-witness-sat.smt2"),
        ),
        (
            "check-negative-forall-unsat.smt2",
            include_str!(
                "../../tests/fixtures/quantified-certification/check-negative-forall-unsat.smt2"
            ),
        ),
        (
            "check-dependent-witness-sat.smt2",
            include_str!(
                "../../tests/fixtures/quantified-certification/check-dependent-witness-sat.smt2"
            ),
        ),
        (
            "check-constant-witness-unsat.smt2",
            include_str!(
                "../../tests/fixtures/quantified-certification/check-constant-witness-unsat.smt2"
            ),
        ),
        (
            "check-multipattern-unsat.smt2",
            include_str!(
                "../../tests/fixtures/quantified-certification/check-multipattern-unsat.smt2"
            ),
        ),
    ];
    let mut lines = STATUSES.lines().filter(|line| !line.starts_with('#'));
    assert_eq!(
        lines.next(),
        Some("file\tsha256\texpected_status\tcvc5\tz3")
    );
    let rows: Vec<Vec<&str>> = lines.map(|line| line.split('\t').collect()).collect();
    assert_eq!(rows.len(), fixtures.len());
    for row in &rows {
        assert_eq!(row.len(), 5);
        assert!(matches!(row[2], "sat" | "unsat"));
        assert_eq!((row[3], row[4]), (row[2], row[2]), "{}", row[0]);
    }
    for (file, text) in fixtures {
        let status = reference_status(file);
        assert!(
            text.contains(&format!("(set-info :status {status})")),
            "{file}"
        );
        assert!(file.ends_with(&format!("-{status}.smt2")), "{file}");
    }
}

#[test]
fn reference_instance_and_multi_pattern_are_checked() {
    assert_eq!(reference_status("check-instance-unsat.smt2"), "unsat");
    assert_eq!(reference_status("check-multipattern-unsat.smt2"), "unsat");
    let fixture = Fixture::new(false);
    let u = fixture.u;
    // forall x. p(x) with trigger {p(x)}; forall x y. r(f(x), g(y)) with the
    // multi-pattern {f(x), g(y)}.
    let (snapshot, roots) = fixture.capture(|b| {
        let x = b.bound(&[u], 0).unwrap();
        let px = fixture.node(b, fixture.p, &[x]);
        let root = fixture.forall(b, &[u], px);
        b.assertion(fixture.id(0), root).unwrap();
        b.pattern(0, &[], &[px]);
        let x = b.bound(&[u, u], 1).unwrap();
        let y = b.bound(&[u, u], 0).unwrap();
        let fx = fixture.node(b, fixture.f, &[x]);
        let gy = fixture.node(b, fixture.g, &[y]);
        let body = fixture.node(b, fixture.r, &[fx, gy]);
        let root = fixture.forall(b, &[u, u], body);
        b.assertion(fixture.id(1), root).unwrap();
        b.pattern(1, &[], &[fx, gy]);
    });
    let a = fixture.constant(fixture.a);
    let pa = fixture.apply(fixture.p, vec![a.clone()]);
    let mut checker = QuantifiedChecker::new(&snapshot);
    let step = |claimed: ClaimNode| {
        pattern(
            instance(fixture.id(0), roots[0], vec![a.clone()], claimed),
            groups(&snapshot, roots[0])[0],
            vec![pa.clone()],
            &[],
        )
    };
    assert_eq!(run(&mut checker, step(pa.clone())), Ok(Some(FactId(0))));
    let multi = r_of_f_g(
        &fixture,
        &snapshot,
        &roots,
        (fixture.a, fixture.b),
        0,
        vec![
            fixture.term(fixture.f, vec![a.clone()]),
            fixture.term(fixture.g, vec![fixture.constant(fixture.b)]),
        ],
    );
    assert_eq!(run(&mut checker, multi), Ok(Some(FactId(1))));
    // The ground negations are original premises, not facts of the stream,
    // so the stream itself stays open.
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Open));
    // The mutation p(b) for the instance at a is refused.
    let pb = fixture.apply(fixture.p, vec![fixture.constant(fixture.b)]);
    assert!(matches!(
        run(&mut QuantifiedChecker::new(&snapshot), step(pb)),
        Err(Verdict::Refused(Refusal::ConclusionDiffers { .. }))
    ));
}

#[test]
fn reference_negative_forall_is_refuted() {
    assert_eq!(
        reference_status("check-negative-forall-unsat.smt2"),
        "unsat"
    );
    let fixture = Fixture::new(false);
    let (snapshot, roots) = fixture.refutable();
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in refutation(&fixture, &roots) {
        run(&mut checker, step).unwrap();
    }
    assert!(checker.finalize().unwrap().refutes(&snapshot));
    // The mutation: the instance at a does not contradict the witness fact.
    let mut checker = QuantifiedChecker::new(&snapshot);
    let mut steps = refutation(&fixture, &roots);
    steps[1] = QuantifiedStep::UniversalInstance(instance(
        fixture.id(1),
        roots[1],
        vec![fixture.constant(fixture.a)],
        fixture.apply(fixture.p, vec![fixture.constant(fixture.a)]),
    ));
    let contradiction = steps.pop().unwrap();
    for step in steps {
        run(&mut checker, step).unwrap();
    }
    assert_eq!(
        run(&mut checker, contradiction),
        Err(Verdict::Refused(Refusal::NotComplementary))
    );
}

#[test]
fn a_sat_reference_status_counts_as_no_verification() {
    assert_eq!(reference_status("check-witness-sat.smt2"), "sat");
    assert_eq!(reference_status("check-dependent-witness-sat.smt2"), "sat");
    assert_eq!(
        reference_status("check-constant-witness-unsat.smt2"),
        "unsat"
    );
    let fixture = Fixture::new(false);
    let u = fixture.u;
    // Slot 0: exists x. p(x); slot 1: forall x. exists y. x = y.
    let (snapshot, roots) = fixture.capture(|b| {
        let x = b.bound(&[u], 0).unwrap();
        let px = fixture.node(b, fixture.p, &[x]);
        let root = b.quantifier(&[], OriginalKind::Exists, &[u], px).unwrap();
        b.assertion(fixture.id(0), root).unwrap();
        let x = b.bound(&[u, u], 1).unwrap();
        let y = b.bound(&[u, u], 0).unwrap();
        let body = b.ground(Operator::Equal, fixture.bool(), &[x, y]).unwrap();
        let inner = b
            .quantifier(&[u], OriginalKind::Exists, &[u], body)
            .unwrap();
        let root = fixture.forall(b, &[u], inner);
        b.assertion(fixture.id(1), root).unwrap();
    });
    let witness = |symbol: u32, dependencies: &[u32]| Witness {
        symbol: FreshSymbol(symbol),
        dependencies: dependencies.into(),
        arguments: dependencies.iter().map(|_| u).collect(),
        result: u,
    };
    let x = ClaimNode::Bound { index: 0, sort: u };
    let dependent = |witness: Witness, application: ClaimNode| {
        QuantifiedStep::SkolemWitness(SkolemClaim {
            assertion_id: fixture.id(1),
            block: location(roots[1], &[0]),
            witnesses: Box::new([witness]),
            claimed: ClaimNode::Forall {
                binders: Box::new([u]),
                body: Box::new(fixture.equal(x.clone(), application)),
            },
        })
    };
    // Both SAT inputs take accepted Skolem steps and finish open: no outcome
    // of a stream stands for a satisfiable query.
    let mut checker = QuantifiedChecker::new(&snapshot);
    let k = fresh(0, u, vec![]);
    let skolem_exists = QuantifiedStep::SkolemWitness(SkolemClaim {
        assertion_id: fixture.id(0),
        block: location(roots[0], &[]),
        witnesses: Box::new([witness(0, &[])]),
        claimed: fixture.apply(fixture.p, vec![k]),
    });
    assert_eq!(run(&mut checker, skolem_exists), Ok(Some(FactId(0))));
    let kx = fresh(1, u, vec![x.clone()]);
    assert_eq!(
        run(&mut checker, dependent(witness(1, &[0]), kx)),
        Ok(Some(FactId(1)))
    );
    assert_eq!(checker.finish(), StreamOutcome::Open);
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Open));
    // The constant witness turns the SAT input into the UNSAT one: both its
    // forms are refused, as a fresh constant and as the original k.
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            dependent(witness(0, &[]), fresh(0, u, vec![]))
        ),
        Err(Verdict::Refused(Refusal::WrongDependencies { position: 0 }))
    );
    assert!(matches!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            dependent(witness(0, &[0]), fixture.constant(fixture.k))
        ),
        Err(Verdict::Refused(Refusal::ConclusionDiffers { .. }))
    ));
}
