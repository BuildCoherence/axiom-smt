use std::collections::BTreeMap;

use super::{
    ClaimNode, FactId, InstanceBudget, OriginalClaim, PatternInstanceClaim, QuantifiedChecker,
    QuantifiedStep, Refusal, StreamOutcome, UniversalInstanceClaim, Verdict,
};
use crate::check_control::CheckControl;
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
use crate::session::Session;
use crate::term::quantified::{
    OriginalBinderLocation, OriginalKind, OriginalPatternId, OriginalRootId,
};
use crate::term::{Declaration, Operator, Sort, Term};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

const INSTANCE: &str =
    include_str!("../../tests/fixtures/quantified-certification/check-instance-unsat.smt2");
const MULTIPATTERN: &str =
    include_str!("../../tests/fixtures/quantified-certification/check-multipattern-unsat.smt2");

/// A checker fixture read from its SMT-LIB bytes and captured through the
/// quantified fixture builder: one assertion slot per `assert`, in order, each
/// holding the asserted formula's syntax, with the triggers of a root
/// quantifier declared on its block. The session is kept, with the
/// assertions in an opened scope when `scoped`, so a test can retire them.
struct Fixture {
    session: Session,
    snapshot: QuerySnapshot,
    roots: Vec<OriginalRootId>,
    sort: Sort,
    declarations: BTreeMap<String, Declaration>,
    status: String,
}

fn list(form: &SExpr) -> &[SExpr] {
    match &form.kind {
        SExprKind::List(items) => items,
        SExprKind::Atom(token) => panic!("expected a list, found {}", token.text),
    }
}

fn atom(form: &SExpr) -> &str {
    match &form.kind {
        SExprKind::Atom(token) if token.kind != TokenKind::String => &token.text,
        _ => panic!("expected a symbol"),
    }
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("checker-fixture");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return forms,
            ReadOutcome::NeedMore => panic!("unfinished input"),
        }
    }
}

impl Fixture {
    /// Read the commands this fixture family uses; anything else panics.
    fn read(source: &str, scoped: bool) -> Self {
        let mut session = Session::new();
        let mut sorts: BTreeMap<String, Sort> = BTreeMap::new();
        sorts.insert("Bool".to_owned(), session.bool_sort());
        let mut declarations = BTreeMap::new();
        let mut asserted = Vec::new();
        let mut status = None;
        for form in forms(source) {
            let fields = list(&form);
            match atom(&fields[0]) {
                "set-info" => {
                    assert_eq!(atom(&fields[1]), ":status");
                    status = Some(atom(&fields[2]).to_owned());
                }
                "set-logic" => assert_eq!(atom(&fields[1]), "UF"),
                "declare-sort" => {
                    assert_eq!(atom(&fields[2]), "0");
                    let sort = session.declare_sort(atom(&fields[1])).unwrap();
                    sorts.insert(atom(&fields[1]).to_owned(), sort);
                }
                "declare-fun" => {
                    let arguments: Vec<Sort> =
                        list(&fields[2]).iter().map(|a| sorts[atom(a)]).collect();
                    let name = atom(&fields[1]);
                    let declaration = session
                        .declare(name, &arguments, sorts[atom(&fields[3])])
                        .unwrap();
                    declarations.insert(name.to_owned(), declaration);
                }
                "assert" => asserted.push(fields[1].clone()),
                "check-sat" => assert_eq!(fields.len(), 1),
                other => panic!("unknown command {other}"),
            }
        }
        let sort = *sorts.values().find(|&&s| s != session.bool_sort()).unwrap();
        if scoped {
            session.push(1).unwrap();
        }
        let yes = session.bool_const(true).unwrap();
        for _ in &asserted {
            session.assert(yes, None).unwrap();
        }
        let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
        let mut reader = Reader {
            builder: &mut builder,
            seed: &seed,
            sorts: &sorts,
            declarations: &declarations,
        };
        for (slot, formula) in asserted.iter().enumerate() {
            let root = reader.assertion(slot, formula);
            reader
                .builder
                .assertion(seed.assertions()[slot].id, root)
                .unwrap();
        }
        let snapshot = builder.finish(&control()).unwrap();
        let view = snapshot.original_view().unwrap();
        let roots = (0..asserted.len())
            .map(|slot| {
                view.assertion(seed.assertions()[slot].id)
                    .unwrap()
                    .source
                    .unwrap()
            })
            .collect();
        Self {
            session,
            snapshot,
            roots,
            sort,
            declarations,
            status: status.unwrap(),
        }
    }

    fn bool(&self) -> Sort {
        self.snapshot.bool_sort()
    }

    /// An application of the named declaration in a claim.
    fn apply(&self, name: &str, arguments: Vec<ClaimNode>) -> ClaimNode {
        let declaration = self.declarations[name];
        ClaimNode::Ground {
            operator: Operator::Apply(declaration),
            sort: self.snapshot.declaration(declaration).unwrap().result,
            arguments: arguments.into_boxed_slice(),
        }
    }

    fn constant(&self, name: &str) -> ClaimNode {
        self.apply(name, vec![])
    }

    fn not(&self, argument: ClaimNode) -> ClaimNode {
        ClaimNode::Ground {
            operator: Operator::Not,
            sort: self.bool(),
            arguments: Box::new([argument]),
        }
    }

    /// The trigger groups declared on the root block of assertion `slot`.
    fn trigger(&self, slot: usize) -> OriginalPatternId {
        let view = self.snapshot.original_view().unwrap();
        let mut groups = view.patterns(&location(self.roots[slot])).unwrap();
        groups.next().unwrap().id
    }

    fn original(&self, slot: usize, claimed: ClaimNode) -> QuantifiedStep {
        QuantifiedStep::Original(OriginalClaim {
            root: self.roots[slot],
            claimed,
        })
    }
}

/// Translates asserted formulas into the builder's syntax.
struct Reader<'r, 's> {
    builder: &'r mut QuantifiedFixtureBuilder<'s>,
    seed: &'r QuerySnapshot,
    sorts: &'r BTreeMap<String, Sort>,
    declarations: &'r BTreeMap<String, Declaration>,
}

impl Reader<'_, '_> {
    /// The asserted formula of `slot`; a root quantifier's `:pattern` groups
    /// become trigger groups of its block.
    fn assertion(&mut self, slot: usize, formula: &SExpr) -> FixtureNode {
        let fields = list(formula);
        if !matches!(atom(&fields[0]), "forall" | "exists") {
            return self.term(formula, &[]);
        }
        let binders: Vec<(String, Sort)> = list(&fields[1])
            .iter()
            .map(|binder| {
                let binder = list(binder);
                (atom(&binder[0]).to_owned(), self.sorts[atom(&binder[1])])
            })
            .collect();
        let sorts: Vec<Sort> = binders.iter().map(|(_, sort)| *sort).collect();
        let (body, groups) = match &fields[2].kind {
            SExprKind::List(annotated) if atom(&annotated[0]) == "!" => {
                let mut groups = Vec::new();
                for pair in annotated[2..].chunks(2) {
                    assert_eq!(atom(&pair[0]), ":pattern");
                    groups.push(list(&pair[1]).to_vec());
                }
                (&annotated[1], groups)
            }
            _ => (&fields[2], Vec::new()),
        };
        let body = self.term(body, &binders);
        for group in groups {
            let terms: Vec<FixtureNode> = group.iter().map(|t| self.term(t, &binders)).collect();
            self.builder
                .pattern(u32::try_from(slot).unwrap(), &[], &terms);
        }
        let kind = if atom(&fields[0]) == "forall" {
            OriginalKind::Forall
        } else {
            OriginalKind::Exists
        };
        self.builder.quantifier(&[], kind, &sorts, body).unwrap()
    }

    /// A quantifier-free term under the bound variables `environment`.
    fn term(&mut self, form: &SExpr, environment: &[(String, Sort)]) -> FixtureNode {
        let sorts: Vec<Sort> = environment.iter().map(|(_, sort)| *sort).collect();
        let bool_sort = self.seed.bool_sort();
        let (name, arguments) = match &form.kind {
            SExprKind::Atom(_) => (atom(form), &[][..]),
            SExprKind::List(fields) => (atom(&fields[0]), &fields[1..]),
        };
        if arguments.is_empty() {
            if let Some(position) = environment
                .iter()
                .rev()
                .position(|(bound, _)| bound == name)
            {
                return self
                    .builder
                    .bound(&sorts, u32::try_from(position).unwrap())
                    .unwrap();
            }
        }
        let arguments: Vec<FixtureNode> = arguments
            .iter()
            .map(|argument| self.term(argument, environment))
            .collect();
        let (operator, sort) = match name {
            "not" => (Operator::Not, bool_sort),
            "and" => (Operator::And, bool_sort),
            "or" => (Operator::Or, bool_sort),
            "=>" => (Operator::Implies, bool_sort),
            "=" => (Operator::Equal, bool_sort),
            "distinct" => (Operator::Distinct, bool_sort),
            other => {
                let declaration = self.declarations[other];
                let result = self.seed.declaration(declaration).unwrap().result;
                (Operator::Apply(declaration), result)
            }
        };
        self.builder.ground(operator, sort, &arguments).unwrap()
    }
}

fn location(root: OriginalRootId) -> OriginalBinderLocation {
    OriginalBinderLocation {
        root,
        path: Box::new([]),
    }
}

fn run(
    checker: &mut QuantifiedChecker<'_>,
    step: QuantifiedStep,
) -> Result<Option<FactId>, Verdict> {
    checker.step(step, &InstanceBudget::default(), &control())
}

/// The trigger step of check-instance-unsat: forall x. p(x) at a, matched by
/// p(a).
fn instance_of_p(fixture: &Fixture) -> QuantifiedStep {
    let pa = fixture.apply("P", vec![fixture.constant("a")]);
    QuantifiedStep::PatternInstance(PatternInstanceClaim {
        instance: UniversalInstanceClaim {
            assertion_id: fixture.snapshot.assertions()[0].id,
            block: location(fixture.roots[0]),
            vector: Box::new([fixture.constant("a")]),
            claimed: pa.clone(),
        },
        trigger: fixture.trigger(0),
        matches: Box::new([pa]),
        equalities: Box::new([]),
    })
}

/// The trigger step of check-multipattern-unsat: forall x y. R(f(x), g(y)) at
/// x := a, y := b, matched by f(a) and g(b).
fn instance_of_r(fixture: &Fixture) -> QuantifiedStep {
    let fa = fixture.apply("f", vec![fixture.constant("a")]);
    let gb = fixture.apply("g", vec![fixture.constant("b")]);
    QuantifiedStep::PatternInstance(PatternInstanceClaim {
        instance: UniversalInstanceClaim {
            assertion_id: fixture.snapshot.assertions()[0].id,
            block: location(fixture.roots[0]),
            vector: Box::new([fixture.constant("b"), fixture.constant("a")]),
            claimed: fixture.apply("R", vec![fa.clone(), gb.clone()]),
        },
        trigger: fixture.trigger(0),
        matches: Box::new([fa, gb]),
        equalities: Box::new([]),
    })
}

/// not p(a), the ground original of check-instance-unsat.
fn not_p_a(fixture: &Fixture) -> ClaimNode {
    fixture.not(fixture.apply("P", vec![fixture.constant("a")]))
}

#[test]
fn the_reader_links_the_fixture_bytes_to_the_capture() {
    let fixture = Fixture::read(INSTANCE, false);
    assert_eq!(fixture.status, "unsat");
    assert_eq!(fixture.roots.len(), 2);
    let view = fixture.snapshot.original_view().unwrap();
    let groups: Vec<_> = view
        .patterns(&location(fixture.roots[0]))
        .unwrap()
        .collect();
    assert_eq!(groups.len(), 1);
    assert_eq!(groups[0].terms.len(), 1);
    // Each assertion is exactly the formula the file states.
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    let forall = ClaimNode::Forall {
        binders: Box::new([fixture.sort]),
        body: Box::new(fixture.apply(
            "P",
            vec![ClaimNode::Bound {
                index: 0,
                sort: fixture.sort,
            }],
        )),
    };
    assert_eq!(
        run(&mut checker, fixture.original(0, forall)),
        Ok(Some(FactId(0)))
    );
    assert_eq!(
        run(&mut checker, fixture.original(1, not_p_a(&fixture))),
        Ok(Some(FactId(1)))
    );
    let multi = Fixture::read(MULTIPATTERN, false);
    assert_eq!(multi.status, "unsat");
    let view = multi.snapshot.original_view().unwrap();
    let groups: Vec<_> = view.patterns(&location(multi.roots[0])).unwrap().collect();
    assert_eq!(groups.len(), 1);
    assert_eq!(groups[0].terms.len(), 2);
}

#[test]
fn an_original_index_out_of_range_is_refused() {
    let fixture = Fixture::read(INSTANCE, false);
    let owner = fixture.roots[0].owner();
    for index in [2, 99, u32::MAX] {
        let step = QuantifiedStep::Original(OriginalClaim {
            root: OriginalRootId::new(owner, index),
            claimed: not_p_a(&fixture),
        });
        let mut checker = QuantifiedChecker::new(&fixture.snapshot);
        assert_eq!(
            run(&mut checker, step),
            Err(Verdict::Refused(Refusal::NoSuchAssertion { index }))
        );
        assert_eq!(checker.finish(), StreamOutcome::Rejected);
    }
}

#[test]
fn an_original_of_another_capture_is_refused() {
    let fixture = Fixture::read(INSTANCE, false);
    let other = Fixture::read(INSTANCE, false);
    // The same formula at the same index, of another capture.
    let step = QuantifiedStep::Original(OriginalClaim {
        root: other.roots[1],
        claimed: not_p_a(&fixture),
    });
    assert_eq!(
        run(&mut QuantifiedChecker::new(&fixture.snapshot), step),
        Err(Verdict::Refused(Refusal::ForeignCapture))
    );
}

#[test]
fn an_original_whose_term_differs_is_refused() {
    let fixture = Fixture::read(MULTIPATTERN, false);
    let fx = |x: &str| fixture.apply("f", vec![fixture.constant(x)]);
    let gx = |x: &str| fixture.apply("g", vec![fixture.constant(x)]);
    let not_r = |left, right| fixture.not(fixture.apply("R", vec![left, right]));
    // not R(f(a), g(b)) is the original; each claim below differs from it.
    for (claimed, at) in [
        (not_r(fx("b"), gx("b")), vec![0, 0, 0]),
        (not_r(fx("a"), gx("a")), vec![0, 1, 0]),
        (not_r(gx("a"), gx("b")), vec![0, 0]),
        (fixture.apply("R", vec![fx("a"), gx("b")]), vec![]),
    ] {
        assert_eq!(
            run(
                &mut QuantifiedChecker::new(&fixture.snapshot),
                fixture.original(1, claimed)
            ),
            Err(Verdict::Refused(Refusal::ConclusionDiffers {
                at: at.into_boxed_slice()
            }))
        );
    }
    // The right formula named at the wrong index.
    assert!(matches!(
        run(
            &mut QuantifiedChecker::new(&fixture.snapshot),
            fixture.original(0, not_r(fx("a"), gx("b")))
        ),
        Err(Verdict::Refused(Refusal::ConclusionDiffers { .. }))
    ));
}

#[test]
fn an_original_of_a_retired_scope_is_refused() {
    let mut fixture = Fixture::read(INSTANCE, true);
    let step = || fixture.original(1, not_p_a(&fixture));
    assert_eq!(
        run(&mut QuantifiedChecker::new(&fixture.snapshot), step()),
        Ok(Some(FactId(0)))
    );
    let step = step();
    fixture.session.pop(1).unwrap();
    assert_eq!(
        run(&mut QuantifiedChecker::new(&fixture.snapshot), step),
        Err(Verdict::Refused(Refusal::OriginalsUnavailable))
    );
}

/// Sort U, constants a and b, predicate p, Boolean constant q, and one
/// assertion `not p(a)`; each check is captured with no quantified syntax, so every root stays ground.
struct Ground {
    session: Session,
    p: Declaration,
    q: Declaration,
    u: Sort,
    a: Declaration,
    b: Declaration,
}

impl Ground {
    fn new() -> Self {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], u).unwrap();
        let b = session.declare("b", &[], u).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let q = session.declare("q", &[], session.bool_sort()).unwrap();
        let a_term = session.apply(a, &[]).unwrap();
        let pa = session.apply(p, &[a_term]).unwrap();
        let not_pa = session.construct(Operator::Not, &[pa]).unwrap();
        session.assert(not_pa, None).unwrap();
        Self {
            session,
            p,
            q,
            u,
            a,
            b,
        }
    }

    /// The Boolean constant q, the literal the checks assume.
    fn q(&mut self) -> Term {
        self.session.apply(self.q, &[]).unwrap()
    }

    /// The literal q, or its negation, in a claim.
    fn assumed(&self, negated: bool) -> ClaimNode {
        let q = ClaimNode::Ground {
            operator: Operator::Apply(self.q),
            sort: self.session.bool_sort(),
            arguments: Box::new([]),
        };
        if negated {
            ClaimNode::Ground {
                operator: Operator::Not,
                sort: self.session.bool_sort(),
                arguments: Box::new([q]),
            }
        } else {
            q
        }
    }

    /// A captured check under the assumption literals `assumptions`.
    fn check(&mut self, assumptions: &[Term]) -> QuerySnapshot {
        let seed = self
            .session
            .prepare_query(assumptions, CheckLimits::default())
            .unwrap();
        QuantifiedFixtureBuilder::new(&seed)
            .unwrap()
            .finish(&control())
            .unwrap()
    }

    fn claim(&self, constant: Declaration, negated: bool) -> ClaimNode {
        let atom = ClaimNode::Ground {
            operator: Operator::Apply(self.p),
            sort: self.session.bool_sort(),
            arguments: Box::new([ClaimNode::Ground {
                operator: Operator::Apply(constant),
                sort: self.u,
                arguments: Box::new([]),
            }]),
        };
        if negated {
            ClaimNode::Ground {
                operator: Operator::Not,
                sort: self.session.bool_sort(),
                arguments: Box::new([atom]),
            }
        } else {
            atom
        }
    }
}

/// The root identities of a capture: its assertions, then its assumptions.
fn sources(snapshot: &QuerySnapshot) -> (Vec<OriginalRootId>, Vec<OriginalRootId>) {
    let view = snapshot.original_view().unwrap();
    (
        view.assertions().map(|a| a.source.unwrap()).collect(),
        view.assumptions().map(|a| a.source.unwrap()).collect(),
    )
}

#[test]
fn a_ground_original_is_compared_exactly() {
    let mut ground = Ground::new();
    let snapshot = ground.check(&[]);
    let plain = ground
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let (assertions, _) = sources(&snapshot);
    let step = |constant, negated| {
        QuantifiedStep::Original(OriginalClaim {
            root: assertions[0],
            claimed: ground.claim(constant, negated),
        })
    };
    assert_eq!(
        run(&mut QuantifiedChecker::new(&snapshot), step(ground.a, true)),
        Ok(Some(FactId(0)))
    );
    for (constant, negated, at) in [(ground.b, true, vec![0, 0]), (ground.a, false, vec![])] {
        assert_eq!(
            run(
                &mut QuantifiedChecker::new(&snapshot),
                step(constant, negated)
            ),
            Err(Verdict::Refused(Refusal::ConclusionDiffers {
                at: at.into_boxed_slice()
            }))
        );
    }
    // A query captured without original syntax has no root to name.
    assert_eq!(
        run(&mut QuantifiedChecker::new(&plain), step(ground.a, true)),
        Err(Verdict::Refused(Refusal::NoSourceRoot))
    );
}

#[test]
fn an_assumption_of_the_check_is_admitted() {
    let mut ground = Ground::new();
    let q = ground.q();
    let snapshot = ground.check(&[q]);
    let (assertions, assumptions) = sources(&snapshot);
    let claim = |root, claimed| OriginalClaim { root, claimed };
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Assumption(claim(assumptions[0], ground.assumed(false)))
        ),
        Ok(Some(FactId(0)))
    );
    // One fact refutes nothing.
    assert_eq!(checker.finish(), StreamOutcome::Open);
    // An assumption is not an assertion, nor the other way round.
    let index = assumptions[0].index();
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::Original(claim(assumptions[0], ground.assumed(false)))
        ),
        Err(Verdict::Refused(Refusal::NoSuchAssertion { index }))
    );
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::Assumption(claim(assertions[0], ground.claim(ground.a, true)))
        ),
        Err(Verdict::Refused(Refusal::NoSuchAssumption {
            index: assertions[0].index()
        }))
    );
    let beyond = OriginalRootId::new(assumptions[0].owner(), index + 1);
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::Assumption(claim(beyond, ground.assumed(false)))
        ),
        Err(Verdict::Refused(Refusal::NoSuchAssumption {
            index: index + 1
        }))
    );
    // The literal must be exactly the assumption.
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&snapshot),
            QuantifiedStep::Assumption(claim(assumptions[0], ground.assumed(true)))
        ),
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([])
        }))
    );
}

#[test]
fn an_assumption_of_an_earlier_check_is_refused() {
    let mut ground = Ground::new();
    let q = ground.q();
    let earlier = ground.check(&[q]);
    let (_, earlier_assumptions) = sources(&earlier);
    let later = ground.check(&[q]);
    let (_, later_assumptions) = sources(&later);
    // The same literal at the same ordinal, of the earlier check.
    assert_eq!(earlier_assumptions[0].index(), later_assumptions[0].index());
    let claim = |root| OriginalClaim {
        root,
        claimed: ground.assumed(false),
    };
    let mut checker = QuantifiedChecker::new(&later);
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Assumption(claim(earlier_assumptions[0]))
        ),
        Err(Verdict::Refused(Refusal::ForeignCapture))
    );
    assert_eq!(checker.finish(), StreamOutcome::Rejected);
    assert_eq!(
        run(
            &mut QuantifiedChecker::new(&later),
            QuantifiedStep::Assumption(claim(later_assumptions[0]))
        ),
        Ok(Some(FactId(0)))
    );
}

#[test]
fn popped_original_facts_refute_nothing() {
    // Within the stream: an original admitted in a closed scope is no fact.
    let fixture = Fixture::read(INSTANCE, false);
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    let instance = run(&mut checker, instance_of_p(&fixture)).unwrap().unwrap();
    checker.push();
    let original = run(&mut checker, fixture.original(1, not_p_a(&fixture)))
        .unwrap()
        .unwrap();
    checker.pop().unwrap();
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction {
                fact: instance,
                negation: original
            }
        ),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Rejected));
    // In the session: popping the scope that holds the originals makes a
    // refuted stream stale.
    let mut fixture = Fixture::read(INSTANCE, true);
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    refute(
        &mut checker,
        &fixture,
        instance_of_p(&fixture),
        not_p_a(&fixture),
    );
    assert_eq!(checker.finish(), StreamOutcome::Unsat);
    fixture.session.pop(1).unwrap();
    assert_eq!(checker.finish(), StreamOutcome::Stale);
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Stale));
}

/// Admit the instance, then the original of slot 1, then their contradiction.
fn refute(
    checker: &mut QuantifiedChecker<'_>,
    fixture: &Fixture,
    instance: QuantifiedStep,
    original: ClaimNode,
) {
    let fact = run(checker, instance).unwrap().unwrap();
    let negation = run(checker, fixture.original(1, original))
        .unwrap()
        .unwrap();
    assert_eq!(
        run(checker, QuantifiedStep::Contradiction { fact, negation }),
        Ok(None)
    );
}

#[test]
fn reference_instance_fixture_is_refuted_to_an_artifact() {
    let fixture = Fixture::read(INSTANCE, false);
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    refute(
        &mut checker,
        &fixture,
        instance_of_p(&fixture),
        not_p_a(&fixture),
    );
    let refutation = checker.finalize().unwrap();
    assert!(refutation.refutes(&fixture.snapshot));
    assert_eq!(refutation.facts(), 2);
    planted_counterparts_are_refused(&fixture, instance_of_p, not_p_a(&fixture));
}

#[test]
fn reference_multipattern_fixture_is_refuted_to_an_artifact() {
    let fixture = Fixture::read(MULTIPATTERN, false);
    let fa = fixture.apply("f", vec![fixture.constant("a")]);
    let gb = fixture.apply("g", vec![fixture.constant("b")]);
    let original = fixture.not(fixture.apply("R", vec![fa, gb]));
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    refute(
        &mut checker,
        &fixture,
        instance_of_r(&fixture),
        original.clone(),
    );
    let refutation = checker.finalize().unwrap();
    assert!(refutation.refutes(&fixture.snapshot));
    assert_eq!(refutation.facts(), 2);
    planted_counterparts_are_refused(&fixture, instance_of_r, original);
}

/// The planted counterparts of a reference refutation: the wrong original, an
/// original of another capture of the same bytes, and a popped original.
fn planted_counterparts_are_refused(
    fixture: &Fixture,
    instance: fn(&Fixture) -> QuantifiedStep,
    original: ClaimNode,
) {
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    run(&mut checker, instance(fixture)).unwrap();
    assert!(matches!(
        run(&mut checker, fixture.original(0, original.clone())),
        Err(Verdict::Refused(Refusal::ConclusionDiffers { .. }))
    ));
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Rejected));
    let other = Fixture::read(
        if fixture.declarations.contains_key("R") {
            MULTIPATTERN
        } else {
            INSTANCE
        },
        false,
    );
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    run(&mut checker, instance(fixture)).unwrap();
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Original(OriginalClaim {
                root: other.roots[1],
                claimed: original.clone(),
            })
        ),
        Err(Verdict::Refused(Refusal::ForeignCapture))
    );
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Rejected));
    let mut checker = QuantifiedChecker::new(&fixture.snapshot);
    let fact = run(&mut checker, instance(fixture)).unwrap().unwrap();
    checker.push();
    let negation = run(&mut checker, fixture.original(1, original))
        .unwrap()
        .unwrap();
    checker.pop().unwrap();
    assert_eq!(
        run(
            &mut checker,
            QuantifiedStep::Contradiction { fact, negation }
        ),
        Err(Verdict::Refused(Refusal::UnknownFact))
    );
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Rejected));
}
