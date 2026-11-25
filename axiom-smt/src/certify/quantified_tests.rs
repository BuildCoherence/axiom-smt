use crate::certify::quantified::{
    check_universal_instance, ClaimNode, InstanceBudget, Refusal, UniversalInstanceClaim, Verdict,
};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CancellationToken, CheckLimits, QuerySnapshot};
use crate::session::{AssertionId, Session};
use crate::term::quantified::{OriginalBinderLocation, OriginalKind, OriginalRootId};
use crate::term::{Declaration, Operator, Sort};

fn control() -> crate::check_control::CheckControl {
    crate::check_control::CheckControl::new(&CheckLimits::default())
}

fn stopped_control() -> crate::check_control::CheckControl {
    let token = CancellationToken::new();
    token.cancel();
    crate::check_control::CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    })
}

struct Fixture {
    seed: QuerySnapshot,
    u: Sort,
    v: Sort,
    a: Declaration,
    b: Declaration,
    c: Declaration,
    f: Declaration,
    h: Declaration,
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
        let c = session.declare("c", &[], v).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let h = session.declare("h", &[u, u], u).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let q = session.declare("q", &[u, u], session.bool_sort()).unwrap();
        let r = session.declare("r", &[u, v], session.bool_sort()).unwrap();
        let guard = session.declare("guard", &[], session.bool_sort()).unwrap();
        let yes = session.bool_const(true).unwrap();
        session.assert(yes, None).unwrap();
        session.assert(yes, None).unwrap();
        let guard_term = session.apply(guard, &[]).unwrap();
        let seed = session
            .prepare_query(&[guard_term, guard_term], CheckLimits::default())
            .unwrap();
        Self {
            seed,
            u,
            v,
            a,
            b,
            c,
            f,
            h,
            p,
            q,
            r,
        }
    }

    fn bool(&self) -> Sort {
        self.seed.bool_sort()
    }

    fn assertion_id(&self) -> AssertionId {
        self.seed.assertions()[0].id
    }

    /// Capture `build` as the single assertion; returns the snapshot and the
    /// assertion's root identity (for a root-block location).
    fn capture(
        &self,
        build: impl FnOnce(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode,
    ) -> (QuerySnapshot, OriginalRootId) {
        let mut builder = QuantifiedFixtureBuilder::new(&self.seed).unwrap();
        let root = build(&mut builder);
        builder.assertion(self.assertion_id(), root).unwrap();
        let snapshot = builder.finish(&control()).unwrap();
        let root_id = snapshot
            .original_view()
            .unwrap()
            .assertion(self.assertion_id())
            .expect("the captured assertion is present")
            .source
            .expect("a captured assertion has a root identity");
        (snapshot, root_id)
    }
}

fn block_of(root_id: OriginalRootId, path: Box<[u32]>) -> OriginalBinderLocation {
    OriginalBinderLocation {
        root: root_id,
        path,
    }
}

fn ground(decl: Declaration, sort: Sort, arguments: Vec<ClaimNode>) -> ClaimNode {
    ClaimNode::Ground {
        operator: Operator::Apply(decl),
        sort,
        arguments: arguments.into_boxed_slice(),
    }
}

fn connect(operator: Operator, bool_sort: Sort, arguments: Vec<ClaimNode>) -> ClaimNode {
    ClaimNode::Ground {
        operator,
        sort: bool_sort,
        arguments: arguments.into_boxed_slice(),
    }
}

fn forall(binders: Vec<Sort>, body: ClaimNode) -> ClaimNode {
    ClaimNode::Forall {
        binders: binders.into_boxed_slice(),
        body: Box::new(body),
    }
}

fn exists(binders: Vec<Sort>, body: ClaimNode) -> ClaimNode {
    ClaimNode::Exists {
        binders: binders.into_boxed_slice(),
        body: Box::new(body),
    }
}

fn var(index: u32, sort: Sort) -> ClaimNode {
    ClaimNode::Bound { index, sort }
}

fn check(
    snapshot: &QuerySnapshot,
    block: OriginalBinderLocation,
    vector: Vec<ClaimNode>,
    claimed: ClaimNode,
) -> Verdict {
    let claim = UniversalInstanceClaim {
        assertion_id: snapshot.assertions()[0].id,
        block,
        vector: vector.into_boxed_slice(),
        claimed,
    };
    check_universal_instance(snapshot, &claim, &InstanceBudget::default(), &control())
}

fn check_with(
    snapshot: &QuerySnapshot,
    block: OriginalBinderLocation,
    vector: Vec<ClaimNode>,
    claimed: ClaimNode,
    budget: InstanceBudget,
    control: &crate::check_control::CheckControl,
) -> Verdict {
    let claim = UniversalInstanceClaim {
        assertion_id: snapshot.assertions()[0].id,
        block,
        vector: vector.into_boxed_slice(),
        claimed,
    };
    check_universal_instance(snapshot, &claim, &budget, control)
}

#[test]
fn mixed_sort_index_order_innermost_first() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.v], body)
            .unwrap()
    });
    // vector[0] is the innermost variable (y : V), vector[1] is x : U.
    let c_term = ground(fixture.c, fixture.v, vec![]);
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let vector = vec![c_term.clone(), a_term.clone()];
    let claimed = ground(fixture.r, fixture.bool(), vec![a_term, c_term]);
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Accepted
    );
}

#[test]
fn swapped_same_sort_entries_differ() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.u], body)
            .unwrap()
    });
    // Correct order gives Q(b, a); the claimed Q(a, b) is the swapped instance.
    let vector = vec![
        ground(fixture.a, fixture.u, vec![]),
        ground(fixture.b, fixture.u, vec![]),
    ];
    let claimed = ground(
        fixture.q,
        fixture.bool(),
        vec![
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::ConclusionDiffers { at: Box::new([1]) })
    );
}

#[test]
fn inner_forall_is_preserved_and_block_variable_substituted() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let z = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let x = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let inner = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[z, x])
            .unwrap();
        let inner_q = b
            .quantifier(&[fixture.u], OriginalKind::Forall, &[fixture.u], inner)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], inner_q)
            .unwrap()
    });
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let vector = vec![a_term.clone()];
    let claimed = forall(
        vec![fixture.u],
        ground(fixture.q, fixture.bool(), vec![var(0, fixture.u), a_term]),
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Accepted
    );
}

#[test]
fn inner_exists_is_preserved_and_block_variable_substituted() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let z = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let x = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let inner = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[z, x])
            .unwrap();
        let inner_q = b
            .quantifier(&[fixture.u], OriginalKind::Exists, &[fixture.u], inner)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], inner_q)
            .unwrap()
    });
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let vector = vec![a_term.clone()];
    let claimed = exists(
        vec![fixture.u],
        ground(fixture.q, fixture.bool(), vec![var(0, fixture.u), a_term]),
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Accepted
    );
}

#[test]
fn shadowing_inner_binder_kept_outer_substituted() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let y = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let x = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let inner = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, y])
            .unwrap();
        let inner_q = b
            .quantifier(&[fixture.u], OriginalKind::Forall, &[fixture.u], inner)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], inner_q)
            .unwrap()
    });
    // The inner y (index 0) is kept; the outer x (index 1) is substituted.
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let vector = vec![a_term.clone()];
    let claimed = forall(
        vec![fixture.u],
        ground(fixture.q, fixture.bool(), vec![a_term, var(0, fixture.u)]),
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Accepted
    );
}

#[test]
fn block_variable_under_two_inner_binders() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let w = b.bound(&[fixture.u, fixture.u, fixture.v], 0).unwrap();
        let x = b.bound(&[fixture.u, fixture.u, fixture.v], 2).unwrap();
        let inner = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, w])
            .unwrap();
        let inner_w = b
            .quantifier(
                &[fixture.u, fixture.u],
                OriginalKind::Forall,
                &[fixture.v],
                inner,
            )
            .unwrap();
        let inner_z = b
            .quantifier(&[fixture.u], OriginalKind::Forall, &[fixture.u], inner_w)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], inner_z)
            .unwrap()
    });
    // x sits under two inner binders, so it is index 2 there; w is index 0.
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let vector = vec![a_term.clone()];
    let claimed = forall(
        vec![fixture.u],
        forall(
            vec![fixture.v],
            ground(fixture.r, fixture.bool(), vec![a_term, var(0, fixture.v)]),
        ),
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Accepted
    );
}

#[test]
fn vector_one_short_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.v], body)
            .unwrap()
    });
    let vector = vec![ground(fixture.c, fixture.v, vec![])];
    let claimed = ground(
        fixture.r,
        fixture.bool(),
        vec![
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.c, fixture.v, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::WrongLength {
            expected: 2,
            found: 1
        })
    );
}

#[test]
fn vector_one_long_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.v], body)
            .unwrap()
    });
    let vector = vec![
        ground(fixture.c, fixture.v, vec![]),
        ground(fixture.a, fixture.u, vec![]),
        ground(fixture.b, fixture.u, vec![]),
    ];
    let claimed = ground(
        fixture.r,
        fixture.bool(),
        vec![
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.c, fixture.v, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::WrongLength {
            expected: 2,
            found: 3
        })
    );
}

#[test]
fn sort_mismatch_at_first_position() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.v], body)
            .unwrap()
    });
    // position 0 (the innermost, y : V) is given a U term.
    let vector = vec![
        ground(fixture.b, fixture.u, vec![]),
        ground(fixture.a, fixture.u, vec![]),
    ];
    let claimed = ground(
        fixture.r,
        fixture.bool(),
        vec![
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn sort_mismatch_at_second_position() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.v], body)
            .unwrap()
    });
    // position 0 (y : V) is correct; position 1 (x : U) is given a V term.
    let vector = vec![
        ground(fixture.c, fixture.v, vec![]),
        ground(fixture.c, fixture.v, vec![]),
    ];
    let claimed = ground(
        fixture.r,
        fixture.bool(),
        vec![
            ground(fixture.c, fixture.v, vec![]),
            ground(fixture.c, fixture.v, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::SortMismatch { position: 1 })
    );
}

#[test]
fn open_vector_term_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    // A bare bound variable is not a closed substitution term.
    let vector = vec![var(0, fixture.u)];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::OpenSubstitution { position: 0 })
    );
}

#[test]
fn existential_root_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Exists, &[fixture.u], body)
            .unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::NotARootUniversalBlock)
    );
}

#[test]
fn universal_under_not_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        let forall = b
            .quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap();
        b.ground(Operator::Not, fixture.bool(), &[forall]).unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    // The block is under the negation (path [0]), not the assertion's root.
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([0])), vector, claimed),
        Verdict::Refused(Refusal::NotARootUniversalBlock)
    );
}

#[test]
fn universal_under_and_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let y = b.bound(&[fixture.u], 0).unwrap();
        let left = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        let right = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[y])
            .unwrap();
        let left_q = b
            .quantifier(&[], OriginalKind::Forall, &[fixture.u], left)
            .unwrap();
        let right_q = b
            .quantifier(&[], OriginalKind::Forall, &[fixture.u], right)
            .unwrap();
        b.ground(Operator::And, fixture.bool(), &[left_q, right_q])
            .unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([0])), vector, claimed),
        Verdict::Refused(Refusal::NotARootUniversalBlock)
    );
}

#[test]
fn unknown_assertion_identity_refused() {
    let fixture = Fixture::new();
    let (snapshot, _root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    // A root identity that does not belong to this capture.
    let foreign = OriginalRootId::new(u64::MAX, 0);
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    assert_eq!(
        check(&snapshot, block_of(foreign, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::UnknownAssertion)
    );
}

#[test]
fn noncommutative_argument_order_differ() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let b_const = b
            .ground(Operator::Apply(fixture.b), fixture.u, &[])
            .unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, b_const])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    // h is non-commutative: h(b, a) is not h(a, b).
    let claimed = ground(
        fixture.q,
        fixture.bool(),
        vec![
            ground(fixture.b, fixture.u, vec![]),
            ground(fixture.a, fixture.u, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::ConclusionDiffers { at: Box::new([1]) })
    );
}

#[test]
fn commuted_equality_is_refused_by_exact_identity() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let b_const = b
            .ground(Operator::Apply(fixture.b), fixture.u, &[])
            .unwrap();
        let body = b
            .ground(Operator::Equal, fixture.bool(), &[x, b_const])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    // Equality is commutative as logic, but the check is exact identity.
    let claimed = connect(
        Operator::Equal,
        fixture.bool(),
        vec![
            ground(fixture.b, fixture.u, vec![]),
            ground(fixture.a, fixture.u, vec![]),
        ],
    );
    assert_eq!(
        check(&snapshot, block_of(root_id, Box::new([])), vector, claimed),
        Verdict::Refused(Refusal::ConclusionDiffers { at: Box::new([1]) })
    );
}

#[test]
fn node_budget_exhausted_is_incomplete_before_work() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    let budget = InstanceBudget { nodes: 0 };
    assert_eq!(
        check_with(
            &snapshot,
            block_of(root_id, Box::new([])),
            vector,
            claimed,
            budget,
            &control()
        ),
        Verdict::Incomplete {
            bound: crate::certify::quantified::InstanceBound::Nodes,
            operation: crate::certify::quantified::InstanceOperation::ReconstructBody,
        }
    );
}

#[test]
fn node_budget_exhausted_mid_reconstruction() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    // Two nodes in the body; the allowance covers only the first.
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    let budget = InstanceBudget { nodes: 1 };
    assert_eq!(
        check_with(
            &snapshot,
            block_of(root_id, Box::new([])),
            vector,
            claimed,
            budget,
            &control()
        ),
        Verdict::Incomplete {
            bound: crate::certify::quantified::InstanceBound::Nodes,
            operation: crate::certify::quantified::InstanceOperation::ReconstructBody,
        }
    );
}

#[test]
fn stopped_control_gives_stopped_never_a_budget() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    let vector = vec![ground(fixture.a, fixture.u, vec![])];
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    assert_eq!(
        check_with(
            &snapshot,
            block_of(root_id, Box::new([])),
            vector,
            claimed,
            InstanceBudget::default(),
            &stopped_control()
        ),
        Verdict::Stopped(crate::check_control::StopReason::Cancelled)
    );
}

/// `forall x:U. p(x)`, the smallest block the budget and sort cases need.
fn capture_unary_p(fixture: &Fixture) -> (QuerySnapshot, OriginalRootId) {
    fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    })
}

/// `f` applied `depth` times to `leaf`.
fn f_chain(fixture: &Fixture, depth: usize, leaf: ClaimNode) -> ClaimNode {
    (0..depth).fold(leaf, |term, _| ground(fixture.f, fixture.u, vec![term]))
}

/// A control whose first test-clock read is inside the timeout and every later
/// read past it; `reads` counts the reads.
fn control_stopping_after_first_poll(
    reads: &std::rc::Rc<std::cell::Cell<u32>>,
) -> crate::check_control::CheckControl {
    let reads = std::rc::Rc::clone(reads);
    crate::check_control::CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let read = reads.get();
            reads.set(read + 1);
            std::time::Duration::from_secs(if read == 0 { 0 } else { 2 })
        },
    )
}

fn incomplete() -> Verdict {
    Verdict::Incomplete {
        bound: crate::certify::quantified::InstanceBound::Nodes,
        operation: crate::certify::quantified::InstanceOperation::ReconstructBody,
    }
}

#[test]
fn vector_constant_of_another_sort_labelled_as_the_variable_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // c is declared of sort V; the claim labels it U, the variable's sort.
    let mislabelled = ground(fixture.c, fixture.u, vec![]);
    let claimed = ground(fixture.p, fixture.bool(), vec![mislabelled.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![mislabelled],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn vector_argument_of_another_sort_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // f is declared U -> U; its argument c is of sort V, and labelled so.
    let term = ground(
        fixture.f,
        fixture.u,
        vec![ground(fixture.c, fixture.v, vec![])],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn vector_application_labelled_with_another_result_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = b.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.r), fixture.bool(), &[x, y])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u, fixture.v], body)
            .unwrap()
    });
    // f(a) is of sort U; the claim labels it V for the V variable y.
    let term = ground(
        fixture.f,
        fixture.v,
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let claimed = ground(
        fixture.r,
        fixture.bool(),
        vec![a_term.clone(), term.clone()],
    );
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term, a_term],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn vector_application_with_a_missing_argument_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // h is declared U U -> U; the claim applies it to one argument.
    let term = ground(
        fixture.h,
        fixture.u,
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

/// `ite(forall y:U. p(y), a, b)` with the bound variable labelled `bound_sort`
/// and the else branch `otherwise`.
fn ite_over_quantifier(fixture: &Fixture, bound_sort: Sort, otherwise: ClaimNode) -> ClaimNode {
    let condition = forall(
        vec![fixture.u],
        ground(fixture.p, fixture.bool(), vec![var(0, bound_sort)]),
    );
    connect(
        Operator::Ite,
        fixture.u,
        vec![condition, ground(fixture.a, fixture.u, vec![]), otherwise],
    )
}

#[test]
fn vector_ite_over_a_quantifier_is_accepted_when_well_sorted() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    let term = ite_over_quantifier(&fixture, fixture.u, ground(fixture.b, fixture.u, vec![]));
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Accepted
    );
}

#[test]
fn vector_bound_variable_labelled_with_another_sort_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // The inner y is bound with sort U; the claim labels its occurrence V,
    // and compares it with c of sort V, so only the binder shows the label
    // wrong.
    let condition = forall(
        vec![fixture.u],
        connect(
            Operator::Equal,
            fixture.bool(),
            vec![var(0, fixture.v), ground(fixture.c, fixture.v, vec![])],
        ),
    );
    let term = connect(
        Operator::Ite,
        fixture.u,
        vec![
            condition,
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn vector_ite_with_branches_of_two_sorts_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    let term = ite_over_quantifier(&fixture, fixture.u, ground(fixture.c, fixture.v, vec![]));
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn vector_bound_variable_beyond_its_inner_binders_is_open() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // Index 1 under one binder escapes the term: the walk leaves the
    // quantifier's binders before the else branch, so this is an open term.
    let condition = forall(
        vec![fixture.u],
        ground(fixture.p, fixture.bool(), vec![var(1, fixture.u)]),
    );
    let term = connect(
        Operator::Ite,
        fixture.u,
        vec![
            condition,
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::OpenSubstitution { position: 0 })
    );
}

#[test]
fn vector_bound_variable_after_its_quantifier_is_open() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // The first conjunct names index 0 outside the quantifier that bound it.
    // The walk visits the quantifier, the last conjunct, first, so the
    // binder must have left scope by the time it reaches the first.
    let quantified = forall(
        vec![fixture.u],
        ground(fixture.p, fixture.bool(), vec![var(0, fixture.u)]),
    );
    let escaped = ground(fixture.p, fixture.bool(), vec![var(0, fixture.u)]);
    let condition = connect(Operator::And, fixture.bool(), vec![escaped, quantified]);
    let term = connect(
        Operator::Ite,
        fixture.u,
        vec![
            condition,
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::OpenSubstitution { position: 0 })
    );
}

#[test]
fn small_budget_is_incomplete_before_the_comparison_runs() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // The vector term has four nodes; the claim differs, so a comparison
    // would refuse it. Three units end the check in the vector validation.
    let term = f_chain(&fixture, 3, ground(fixture.a, fixture.u, vec![]));
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.b, fixture.u, vec![])],
    );
    let block = || block_of(root_id, Box::new([]));
    assert_eq!(
        check_with(
            &snapshot,
            block(),
            vec![term.clone()],
            claimed.clone(),
            InstanceBudget { nodes: 3 },
            &control()
        ),
        incomplete()
    );
    assert_eq!(
        check(&snapshot, block(), vec![term], claimed),
        Verdict::Refused(Refusal::ConclusionDiffers { at: Box::new([0]) })
    );
}

#[test]
fn substituted_comparison_is_charged() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // Validation charges 51 units and the body 2; the comparison of the
    // 51-node substituted term with the claim needs 51 more.
    let term = f_chain(&fixture, 50, ground(fixture.a, fixture.u, vec![]));
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    let block = || block_of(root_id, Box::new([]));
    assert_eq!(
        check_with(
            &snapshot,
            block(),
            vec![term.clone()],
            claimed.clone(),
            InstanceBudget { nodes: 51 + 2 + 50 },
            &control()
        ),
        incomplete()
    );
    assert_eq!(
        check_with(
            &snapshot,
            block(),
            vec![term],
            claimed,
            InstanceBudget { nodes: 51 + 2 + 51 },
            &control()
        ),
        Verdict::Accepted
    );
}

#[test]
fn stop_during_the_closedness_walk_is_stopped() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    // The open leaf sits under 600 applications, so the walk polls again
    // before it reaches the leaf; without that poll the check would refuse
    // the open term.
    let term = f_chain(&fixture, 600, var(0, fixture.u));
    let claimed = ground(
        fixture.p,
        fixture.bool(),
        vec![ground(fixture.a, fixture.u, vec![])],
    );
    let reads = std::rc::Rc::new(std::cell::Cell::new(0));
    assert_eq!(
        check_with(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed,
            InstanceBudget::default(),
            &control_stopping_after_first_poll(&reads)
        ),
        Verdict::Stopped(crate::check_control::StopReason::TimedOut)
    );
    assert_eq!(reads.get(), 2);
}

#[test]
fn stop_during_the_substituted_comparison_is_stopped() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[x, x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    // Validation charges 61 units and the body 2 before the first comparison
    // of the 61-node term, so the second poll falls inside that comparison.
    let term = f_chain(&fixture, 60, ground(fixture.a, fixture.u, vec![]));
    let claimed = ground(fixture.q, fixture.bool(), vec![term.clone(), term.clone()]);
    let block = || block_of(root_id, Box::new([]));
    let reads = std::rc::Rc::new(std::cell::Cell::new(0));
    assert_eq!(
        check_with(
            &snapshot,
            block(),
            vec![term.clone()],
            claimed.clone(),
            InstanceBudget::default(),
            &control_stopping_after_first_poll(&reads)
        ),
        Verdict::Stopped(crate::check_control::StopReason::TimedOut)
    );
    assert_eq!(reads.get(), 2);
    assert_eq!(
        check(&snapshot, block(), vec![term], claimed),
        Verdict::Accepted
    );
}

#[test]
fn stopped_control_with_no_budget_gives_stopped() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    let term = ground(fixture.a, fixture.u, vec![]);
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check_with(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed,
            InstanceBudget { nodes: 0 },
            &stopped_control()
        ),
        Verdict::Stopped(crate::check_control::StopReason::Cancelled)
    );
}

/// `forall x:U. q(c_depth, b)` with `c_0 = x` and `c_(i+1) = h(b, c_i)`: every
/// level leaves a pending sibling while the walk descends.
fn capture_comb(fixture: &Fixture, depth: usize) -> (QuerySnapshot, OriginalRootId) {
    fixture.capture(|b| {
        let b_const = b
            .ground(Operator::Apply(fixture.b), fixture.u, &[])
            .unwrap();
        let mut comb = b.bound(&[fixture.u], 0).unwrap();
        for _ in 0..depth {
            comb = b
                .ground(Operator::Apply(fixture.h), fixture.u, &[b_const, comb])
                .unwrap();
        }
        let body = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[comb, b_const])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    })
}

fn claimed_comb(fixture: &Fixture, depth: usize, leaf: ClaimNode) -> ClaimNode {
    let b_term = || ground(fixture.b, fixture.u, vec![]);
    let comb = (0..depth).fold(leaf, |comb, _| {
        ground(fixture.h, fixture.u, vec![b_term(), comb])
    });
    ground(fixture.q, fixture.bool(), vec![comb, b_term()])
}

#[test]
fn deep_term_refusal_reports_its_position_from_one_trail() {
    let fixture = Fixture::new();
    let depth = 3000;
    let (snapshot, root_id) = capture_comb(&fixture, depth);
    let a_term = || ground(fixture.a, fixture.u, vec![]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![a_term()],
            claimed_comb(&fixture, depth, a_term())
        ),
        Verdict::Accepted
    );
    // The leaf differs: the position is argument 0 of q, then argument 1 of
    // each of the `depth` applications of h.
    let mut at = vec![0];
    at.extend(std::iter::repeat_n(1, depth));
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![a_term()],
            claimed_comb(&fixture, depth, ground(fixture.b, fixture.u, vec![]))
        ),
        Verdict::Refused(Refusal::ConclusionDiffers {
            at: at.into_boxed_slice()
        })
    );
    // A pending sibling high in the term is compared after the deep branch,
    // with the trail cut back to its own position.
    let mut wrong_sibling = claimed_comb(&fixture, depth, a_term());
    if let ClaimNode::Ground { arguments, .. } = &mut wrong_sibling {
        if let ClaimNode::Ground { arguments, .. } = &mut arguments[0] {
            arguments[0] = a_term();
        }
    }
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![a_term()],
            wrong_sibling
        ),
        Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([0, 0])
        })
    );
}

#[test]
fn assertion_without_a_source_root_is_refused() {
    let fixture = Fixture::new();
    // The seed query has no captured original syntax, so its assertion has
    // no source root the block could belong to.
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let claimed = ground(fixture.p, fixture.bool(), vec![a_term.clone()]);
    assert_eq!(
        check(
            &fixture.seed,
            block_of(OriginalRootId::new(1, 0), Box::new([])),
            vec![a_term],
            claimed
        ),
        Verdict::Refused(Refusal::NoSourceRoot)
    );
}

#[test]
fn retired_scope_is_refused() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a = session.declare("a", &[], u).unwrap();
    let p = session.declare("p", &[u], session.bool_sort()).unwrap();
    session.push(1).unwrap();
    let yes = session.bool_const(true).unwrap();
    session.assert(yes, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let assertion_id = seed.assertions()[0].id;
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let x = builder.bound(&[u], 0).unwrap();
    let body = builder
        .ground(Operator::Apply(p), seed.bool_sort(), &[x])
        .unwrap();
    let root = builder
        .quantifier(&[], OriginalKind::Forall, &[u], body)
        .unwrap();
    builder.assertion(assertion_id, root).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let root_id = snapshot
        .original_view()
        .unwrap()
        .assertion(assertion_id)
        .unwrap()
        .source
        .unwrap();
    session.pop(1).unwrap();
    let a_term = ground(a, u, vec![]);
    let claimed = ground(p, snapshot.bool_sort(), vec![a_term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![a_term],
            claimed
        ),
        Verdict::Refused(Refusal::OriginalsUnavailable)
    );
}

#[test]
fn vector_quantifier_over_a_non_boolean_body_is_refused() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    let condition = forall(vec![fixture.u], ground(fixture.a, fixture.u, vec![]));
    let term = connect(
        Operator::Ite,
        fixture.u,
        vec![
            condition,
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed
        ),
        Verdict::Refused(Refusal::SortMismatch { position: 0 })
    );
}

#[test]
fn vector_connectives_have_their_declared_shapes() {
    let fixture = Fixture::new();
    let boolean = fixture.bool();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[boolean], 0).unwrap();
        let body = b.ground(Operator::Not, boolean, &[x]).unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[boolean], body)
            .unwrap()
    });
    let a_term = || ground(fixture.a, fixture.u, vec![]);
    let b_term = || ground(fixture.b, fixture.u, vec![]);
    let c_term = || ground(fixture.c, fixture.v, vec![]);
    let truth = |value| connect(Operator::BoolConst(value), boolean, vec![]);
    let check_term = |term: ClaimNode| {
        let claimed = connect(Operator::Not, boolean, vec![term.clone()]);
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![term],
            claimed,
        )
    };
    let well_formed = connect(
        Operator::And,
        boolean,
        vec![
            connect(Operator::Equal, boolean, vec![a_term(), b_term()]),
            connect(Operator::Distinct, boolean, vec![a_term(), b_term()]),
            connect(Operator::Not, boolean, vec![truth(true)]),
            connect(Operator::Implies, boolean, vec![truth(true), truth(false)]),
            connect(Operator::Xor, boolean, vec![truth(true), truth(false)]),
            connect(Operator::Or, boolean, vec![truth(true), truth(false)]),
            connect(
                Operator::Ite,
                boolean,
                vec![truth(true), truth(true), truth(false)],
            ),
        ],
    );
    assert_eq!(check_term(well_formed), Verdict::Accepted);
    let ill_formed = [
        connect(Operator::Equal, boolean, vec![a_term(), c_term()]),
        connect(Operator::Equal, boolean, vec![a_term(), b_term(), a_term()]),
        connect(Operator::Distinct, boolean, vec![a_term(), c_term()]),
        connect(Operator::Distinct, boolean, vec![a_term()]),
        connect(Operator::Not, boolean, vec![a_term()]),
        connect(Operator::Not, boolean, vec![truth(true), truth(true)]),
        connect(Operator::And, boolean, vec![truth(true)]),
        connect(Operator::Or, boolean, vec![truth(true), a_term()]),
        connect(Operator::Implies, boolean, vec![truth(true)]),
        connect(Operator::Xor, boolean, vec![a_term(), truth(true)]),
        connect(
            Operator::Ite,
            boolean,
            vec![a_term(), truth(true), truth(false)],
        ),
        connect(Operator::Ite, boolean, vec![truth(true), truth(true)]),
        connect(Operator::BoolConst(true), boolean, vec![truth(true)]),
        connect(Operator::Equal, fixture.u, vec![a_term(), b_term()]),
    ];
    for term in ill_formed {
        assert_eq!(
            check_term(term.clone()),
            Verdict::Refused(Refusal::SortMismatch { position: 0 }),
            "{term:?}"
        );
    }
}

#[test]
fn binder_lists_are_charged() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = capture_unary_p(&fixture);
    let block = || block_of(root_id, Box::new([]));
    // Six nodes and a hundred binders, walked once by validation and once by
    // the comparison, plus two body nodes.
    let condition = forall(
        vec![fixture.u; 100],
        ground(fixture.p, fixture.bool(), vec![var(0, fixture.u)]),
    );
    let term = connect(
        Operator::Ite,
        fixture.u,
        vec![
            condition,
            ground(fixture.a, fixture.u, vec![]),
            ground(fixture.b, fixture.u, vec![]),
        ],
    );
    let claimed = ground(fixture.p, fixture.bool(), vec![term.clone()]);
    let with_budget = |nodes| {
        check_with(
            &snapshot,
            block(),
            vec![term.clone()],
            claimed.clone(),
            InstanceBudget { nodes },
            &control(),
        )
    };
    assert_eq!(with_budget(106 + 2 + 105), incomplete());
    assert_eq!(with_budget(106 + 2 + 106), Verdict::Accepted);

    // An inner quantifier of the original: its hundred binders are compared
    // with the claim's.
    let (snapshot, root_id) = fixture.capture(|b| {
        let mut environment = vec![fixture.u; 101];
        let x = b.bound(&environment, 100).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        environment.truncate(1);
        let inner = b
            .quantifier(&environment, OriginalKind::Forall, &[fixture.u; 100], body)
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], inner)
            .unwrap()
    });
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let claimed = forall(
        vec![fixture.u; 100],
        ground(fixture.p, fixture.bool(), vec![a_term.clone()]),
    );
    let with_budget = |nodes| {
        check_with(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![a_term.clone()],
            claimed.clone(),
            InstanceBudget { nodes },
            &control(),
        )
    };
    // Validation 1, the body's quantifier 1 + 100, p and x 2, the comparison 1.
    assert_eq!(with_budget(1 + 101 + 2), incomplete());
    assert_eq!(with_budget(1 + 101 + 2 + 1), Verdict::Accepted);
}

#[test]
fn refusal_under_an_inner_quantifier_keeps_its_position() {
    let fixture = Fixture::new();
    let (snapshot, root_id) = fixture.capture(|b| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let left = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        let y = b.bound(&[fixture.u, fixture.u], 0).unwrap();
        let x_inner = b.bound(&[fixture.u, fixture.u], 1).unwrap();
        let inner = b
            .ground(Operator::Apply(fixture.q), fixture.bool(), &[y, x_inner])
            .unwrap();
        let right = b
            .quantifier(&[fixture.u], OriginalKind::Forall, &[fixture.u], inner)
            .unwrap();
        let body = b
            .ground(Operator::And, fixture.bool(), &[left, right])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    });
    let a_term = || ground(fixture.a, fixture.u, vec![]);
    // The claim puts b where the inner q's second argument needs a: argument 1
    // of the conjunction, through the quantifier, then argument 1 of q.
    let claimed = connect(
        Operator::And,
        fixture.bool(),
        vec![
            ground(fixture.p, fixture.bool(), vec![a_term()]),
            forall(
                vec![fixture.u],
                ground(
                    fixture.q,
                    fixture.bool(),
                    vec![var(0, fixture.u), ground(fixture.b, fixture.u, vec![])],
                ),
            ),
        ],
    );
    assert_eq!(
        check(
            &snapshot,
            block_of(root_id, Box::new([])),
            vec![a_term()],
            claimed
        ),
        Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([1, 1])
        })
    );
}

#[test]
fn block_of_another_assertion_is_refused() {
    let fixture = Fixture::new();
    let mut builder = QuantifiedFixtureBuilder::new(&fixture.seed).unwrap();
    let capture_p = |b: &mut QuantifiedFixtureBuilder<'_>| {
        let x = b.bound(&[fixture.u], 0).unwrap();
        let body = b
            .ground(Operator::Apply(fixture.p), fixture.bool(), &[x])
            .unwrap();
        b.quantifier(&[], OriginalKind::Forall, &[fixture.u], body)
            .unwrap()
    };
    let first = capture_p(&mut builder);
    let second = capture_p(&mut builder);
    let ids = [
        fixture.seed.assertions()[0].id,
        fixture.seed.assertions()[1].id,
    ];
    builder.assertion(ids[0], first).unwrap();
    builder.assertion(ids[1], second).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let view = snapshot.original_view().unwrap();
    let second_root = view.assertion(ids[1]).unwrap().source.unwrap();
    let a_term = ground(fixture.a, fixture.u, vec![]);
    let claim = |assertion_id| UniversalInstanceClaim {
        assertion_id,
        block: block_of(second_root, Box::new([])),
        vector: vec![a_term.clone()].into_boxed_slice(),
        claimed: ground(fixture.p, fixture.bool(), vec![a_term.clone()]),
    };
    let verdict = |assertion_id| {
        check_universal_instance(
            &snapshot,
            &claim(assertion_id),
            &InstanceBudget::default(),
            &control(),
        )
    };
    assert_eq!(verdict(ids[1]), Verdict::Accepted);
    assert_eq!(verdict(ids[0]), Verdict::Refused(Refusal::UnknownAssertion));
}
