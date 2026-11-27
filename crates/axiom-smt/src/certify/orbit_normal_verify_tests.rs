//! Independent checks of the orbit canonical form: every rewrite preserves the value of a term in
//! every interpretation, permutations move every occurrence of a member, and malformed sorts,
//! unsupported operators and unequal spellings reject.

use crate::certify::hash::IdHashMap as HashMap;

use super::super::{
    CertificateBuilder, CertificateChecker, CertificateOutcome, CertificateRule, CertificateSink,
    FreshTermId, InputOccurrence, QfUfOrbitPermutationV1, UnsatEvidenceLevel,
};
use super::*;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;
use crate::term::Term;

type Terms = std::vec::IntoIter<TermRef>;

/// The canonical form of every root under each image list; equal ids denote equal forms.
pub(crate) fn orbit_canonical_forms(
    roots: &[TermRef],
    members: &[TermRef],
    images: &[&[TermRef]],
    term: impl Fn(TermRef) -> Option<(Operator, Sort, Vec<TermRef>)>,
) -> Result<Vec<Vec<usize>>, CertificateError> {
    let term = |reference| {
        term(reference).map(|(operator, sort, arguments)| OrbitTerm {
            operator,
            sort,
            arguments: arguments.into_iter(),
        })
    };
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    images
        .iter()
        .map(|image| {
            let mut memo = HashMap::default();
            roots
                .iter()
                .map(|&root| {
                    canonicalize(
                        root,
                        members,
                        image,
                        &term,
                        &mut arena,
                        &mut memo,
                        &mut scratch,
                    )
                })
                .collect()
        })
        .collect()
}

fn captured_term(snapshot: &QuerySnapshot) -> impl Fn(TermRef) -> Option<OrbitTerm<Terms>> + '_ {
    move |reference| {
        let TermRef::Original(term) = reference else {
            return None;
        };
        snapshot.term(term).map(|data| OrbitTerm {
            operator: data.operator,
            sort: data.sort,
            arguments: data
                .arguments
                .iter()
                .copied()
                .map(TermRef::Original)
                .collect::<Vec<_>>()
                .into_iter(),
        })
    }
}

pub(super) fn captured(script: &str) -> (Session, QuerySnapshot) {
    let mut session = Session::new();
    let mut reader = SExprReader::new("orbit-verify.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        crate::command::execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (session, snapshot)
}

fn roots(snapshot: &QuerySnapshot) -> Vec<TermRef> {
    snapshot
        .assertions()
        .iter()
        .map(|assertion| TermRef::Original(assertion.term))
        .collect()
}

pub(super) struct Random(pub(super) u64);

impl Random {
    /// SplitMix64.
    pub(super) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(super) fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    pub(super) fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

/// A random signature: `None` stands for `Bool`, `Some(index)` for an uninterpreted sort.
struct Signature {
    session: Session,
    constants: Vec<Vec<Term>>,
    booleans: Vec<Term>,
    functions: Vec<(crate::term::Declaration, Vec<Option<usize>>, Option<usize>)>,
}

impl Signature {
    fn random(rng: &mut Random) -> Self {
        let mut session = Session::new();
        let sorts = (0..1 + rng.below(2))
            .map(|index| session.declare_sort(format!("S{index}")).unwrap())
            .collect::<Vec<_>>();
        let sort = |session: &Session, sort: Option<usize>| match sort {
            Some(index) => sorts[index],
            None => session.bool_sort(),
        };
        let nullary = |session: &mut Session, name: String, result| {
            let declaration = session.declare(name, &[], result).unwrap();
            session.apply(declaration, &[]).unwrap()
        };
        let constants = (0..sorts.len())
            .map(|index| {
                (0..3 + rng.below(2))
                    .map(|constant| {
                        nullary(&mut session, format!("c{index}_{constant}"), sorts[index])
                    })
                    .collect()
            })
            .collect();
        let bool_sort = session.bool_sort();
        let booleans = (0..2 + rng.below(2))
            .map(|index| nullary(&mut session, format!("p{index}"), bool_sort))
            .collect();
        let mut functions = Vec::new();
        for index in 0..4 + rng.below(4) {
            let any = |rng: &mut Random| rng.chance(60).then(|| rng.below(sorts.len()));
            let arguments = (0..1 + rng.below(2)).map(|_| any(rng)).collect::<Vec<_>>();
            // The first functions cover both result kinds for every signature.
            let result = match index {
                0 => None,
                1 => Some(0),
                _ => any(rng),
            };
            let argument_sorts = arguments
                .iter()
                .map(|&argument| sort(&session, argument))
                .collect::<Vec<_>>();
            let result_sort = sort(&session, result);
            let declaration = session
                .declare(format!("f{index}"), &argument_sorts, result_sort)
                .unwrap();
            functions.push((declaration, arguments, result));
        }
        Signature {
            session,
            constants,
            booleans,
            functions,
        }
    }

    fn application(&mut self, rng: &mut Random, result: Option<usize>, depth: usize) -> Term {
        let candidates = self
            .functions
            .iter()
            .filter(|function| function.2 == result)
            .cloned()
            .collect::<Vec<_>>();
        let (declaration, arguments, _) = candidates[rng.below(candidates.len())].clone();
        let arguments = arguments
            .into_iter()
            .map(|sort| self.term(rng, sort, depth))
            .collect::<Vec<_>>();
        self.session.apply(declaration, &arguments).unwrap()
    }

    fn term(&mut self, rng: &mut Random, sort: Option<usize>, depth: usize) -> Term {
        let Some(index) = sort else {
            return self.formula(rng, depth);
        };
        let applicable = self.functions.iter().any(|function| function.2 == sort);
        if depth == 0 || !applicable || rng.chance(45) {
            let constants = &self.constants[index];
            return constants[rng.below(constants.len())];
        }
        self.application(rng, sort, depth - 1)
    }

    fn formula(&mut self, rng: &mut Random, depth: usize) -> Term {
        let uninterpreted =
            |rng: &mut Random, signature: &Signature| Some(rng.below(signature.constants.len()));
        if depth == 0 || rng.chance(25) {
            return match rng.below(6) {
                0 => self.session.bool_const(true).unwrap(),
                1 => self.session.bool_const(false).unwrap(),
                2 | 3 => self.booleans[rng.below(self.booleans.len())],
                4 => self.application(rng, None, 0),
                _ => {
                    let sort = uninterpreted(rng, self);
                    let sides = [self.term(rng, sort, 0), self.term(rng, sort, 0)];
                    self.session.construct(Operator::Equal, &sides).unwrap()
                }
            };
        }
        let head = rng.below(10);
        let count = 2 + rng.below(if matches!(head, 2 | 3) { 3 } else { 2 });
        let sort = match head {
            5 | 7 => uninterpreted(rng, self),
            _ => None,
        };
        let (operator, count) = match head {
            0 | 1 => (Operator::Not, 1),
            2 => (Operator::And, count),
            3 => (Operator::Or, count),
            4 | 5 => (Operator::Equal, 2),
            6 | 7 => (Operator::Distinct, count),
            _ => return self.application(rng, None, depth - 1),
        };
        let arguments = (0..count)
            .map(|_| self.term(rng, sort, depth - 1))
            .collect::<Vec<_>>();
        self.session.construct(operator, &arguments).unwrap()
    }
}

/// Total functions drawn from a hash of the seed, the declaration and the argument values;
/// `overrides` replaces nullary symbols.
struct Interpretation {
    seed: u64,
    domains: HashMap<Sort, u32>,
    overrides: HashMap<usize, u32>,
}

impl Interpretation {
    fn apply(&self, declaration: usize, arguments: &[u32], domain: u32) -> u32 {
        if let (true, Some(&value)) = (arguments.is_empty(), self.overrides.get(&declaration)) {
            return value;
        }
        let mut hash = Random(self.seed ^ ((declaration as u64) << 32)).next();
        for &argument in arguments {
            hash = Random(hash ^ u64::from(argument)).next();
        }
        (hash % u64::from(domain)) as u32
    }
}

fn pairwise_distinct(values: &[u32]) -> bool {
    (0..values.len()).all(|left| (0..left).all(|right| values[left] != values[right]))
}

/// The value of a captured term; records the result domain of every declaration it meets.
fn term_value(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    term: Term,
    memo: &mut HashMap<Term, u32>,
    results: &mut HashMap<usize, u32>,
) -> u32 {
    if let Some(&value) = memo.get(&term) {
        return value;
    }
    let data = snapshot.term(term).unwrap();
    let values = data
        .arguments
        .iter()
        .map(|&argument| term_value(snapshot, interpretation, argument, memo, results))
        .collect::<Vec<_>>();
    let value = match data.operator {
        Operator::BitVector(_) => unreachable!("QF_UF fixture"),
        Operator::BoolConst(value) => u32::from(value),
        Operator::Apply(declaration) => {
            let domain = interpretation.domains[&data.sort];
            results.insert(declaration.index(), domain);
            interpretation.apply(declaration.index(), &values, domain)
        }
        Operator::Equal => u32::from(values.windows(2).all(|pair| pair[0] == pair[1])),
        Operator::Distinct => u32::from(pairwise_distinct(&values)),
        Operator::Not => 1 - values[0],
        Operator::And => u32::from(values.iter().all(|&value| value == 1)),
        Operator::Or => u32::from(values.contains(&1)),
        Operator::Implies => u32::from(values[0] == 0 || values[1] == 1),
        Operator::Xor => values.iter().sum::<u32>() % 2,
        Operator::Ite => values[if values[0] == 1 { 1 } else { 2 }],
    };
    memo.insert(term, value);
    value
}

fn canonical_value(
    arena: &QfUfOrbitCanonicalArenaV1,
    interpretation: &Interpretation,
    results: &HashMap<usize, u32>,
    id: usize,
    memo: &mut HashMap<usize, u32>,
) -> u32 {
    if let Some(&value) = memo.get(&id) {
        return value;
    }
    let values = |arguments: &[usize], memo: &mut HashMap<usize, u32>| {
        arguments
            .iter()
            .map(|&argument| canonical_value(arena, interpretation, results, argument, memo))
            .collect::<Vec<_>>()
    };
    let value = match &arena.nodes[id] {
        QfUfOrbitCanonicalTermV1::Bool(value) => u32::from(*value),
        QfUfOrbitCanonicalTermV1::Apply(declaration, arguments) => {
            let arguments = values(arguments, memo);
            interpretation.apply(*declaration, &arguments, results[declaration])
        }
        QfUfOrbitCanonicalTermV1::Equal(arguments) => u32::from(
            values(arguments, memo)
                .windows(2)
                .all(|pair| pair[0] == pair[1]),
        ),
        QfUfOrbitCanonicalTermV1::Not(argument) => {
            1 - canonical_value(arena, interpretation, results, *argument, memo)
        }
        QfUfOrbitCanonicalTermV1::And(arguments) => {
            u32::from(values(arguments, memo).iter().all(|&value| value == 1))
        }
        QfUfOrbitCanonicalTermV1::Or(arguments) => u32::from(values(arguments, memo).contains(&1)),
        QfUfOrbitCanonicalTermV1::Distinct(arguments) => {
            u32::from(pairwise_distinct(&values(arguments, memo)))
        }
    };
    memo.insert(id, value);
    value
}

pub(super) fn reachable(snapshot: &QuerySnapshot, roots: &[Term]) -> Vec<Term> {
    let mut seen = HashSet::default();
    let mut pending = roots.to_vec();
    let mut terms = Vec::new();
    while let Some(term) = pending.pop() {
        if seen.insert(term) {
            terms.push(term);
            pending.extend(snapshot.term(term).unwrap().arguments.iter().copied());
        }
    }
    terms
}

const PROPERTY_SEED: u64 = 0x0841_5eed;
const PROPERTY_SIGNATURES: usize = 250;
const PROPERTY_ROOTS: usize = 8;
const PROPERTY_INTERPRETATIONS: usize = 12;

#[test]
fn canonical_forms_keep_the_value_of_every_term_in_every_interpretation() {
    let mut rng = Random(PROPERTY_SEED);
    let (mut samples, mut folded) = (0u64, 0u64);
    for _ in 0..PROPERTY_SIGNATURES {
        let mut signature = Signature::random(&mut rng);
        let members = signature.constants[0][..3].to_vec();
        let distinct = signature
            .session
            .construct(Operator::Distinct, &members)
            .unwrap();
        let mut asserted = vec![distinct];
        for _ in 0..PROPERTY_ROOTS {
            asserted.push(signature.formula(&mut rng, 4));
        }
        for &root in &asserted {
            signature.session.assert(root, None).unwrap();
        }
        let snapshot = signature
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let term = captured_term(&snapshot);
        let terms = reachable(&snapshot, &asserted);
        let sorts = terms
            .iter()
            .map(|&term| snapshot.term(term).unwrap().sort)
            .collect::<HashSet<_>>();
        let member_refs = members
            .iter()
            .copied()
            .map(TermRef::Original)
            .collect::<Vec<_>>();
        let declaration = |member: Term| match snapshot.term(member).unwrap().operator {
            Operator::Apply(declaration) => declaration.index(),
            _ => unreachable!(),
        };
        for permutation in [[0, 1, 2], [1, 0, 2], [2, 0, 1], [0, 2, 1]] {
            let images = permutation.map(|index| member_refs[index]);
            let mut arena = QfUfOrbitCanonicalArenaV1::default();
            let mut scratch = QfUfOrbitCanonicalScratchV1::default();
            let mut memo = HashMap::default();
            let canonical = terms
                .iter()
                .map(|&root| {
                    canonicalize(
                        TermRef::Original(root),
                        &member_refs,
                        &images,
                        &term,
                        &mut arena,
                        &mut memo,
                        &mut scratch,
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            let asserted_refs = asserted
                .iter()
                .copied()
                .map(TermRef::Original)
                .collect::<Vec<_>>();
            let conjuncts = canonical_term_set(
                &asserted_refs,
                &member_refs,
                &images,
                &term,
                &mut arena,
                &mut memo,
                &mut scratch,
            )
            .unwrap();
            folded += terms
                .iter()
                .zip(&canonical)
                .filter(|(&term, &id)| {
                    let data = snapshot.term(term).unwrap();
                    !matches!(data.operator, Operator::Apply(_) | Operator::BoolConst(_))
                        && matches!(
                            arena.nodes[id],
                            QfUfOrbitCanonicalTermV1::Bool(_) | QfUfOrbitCanonicalTermV1::Apply(..)
                        )
                })
                .count() as u64;
            for _ in 0..PROPERTY_INTERPRETATIONS {
                let mut interpretation = Interpretation {
                    seed: rng.next(),
                    domains: sorts
                        .iter()
                        .map(|&sort| {
                            let domain = if sort == snapshot.bool_sort() {
                                2
                            } else {
                                1 + rng.below(3) as u32
                            };
                            (sort, domain)
                        })
                        .collect(),
                    overrides: HashMap::default(),
                };
                let mut results = HashMap::default();
                let mut plain = HashMap::default();
                let member_values = members
                    .iter()
                    .map(|&member| {
                        term_value(&snapshot, &interpretation, member, &mut plain, &mut results)
                    })
                    .collect::<Vec<_>>();
                for &root in &terms {
                    term_value(&snapshot, &interpretation, root, &mut plain, &mut results);
                }
                let mut canonical_memo = HashMap::default();
                let canonical_values = canonical
                    .iter()
                    .map(|&id| {
                        canonical_value(&arena, &interpretation, &results, id, &mut canonical_memo)
                    })
                    .collect::<Vec<_>>();
                let conjunction = conjuncts.iter().all(|&id| {
                    canonical_value(&arena, &interpretation, &results, id, &mut canonical_memo) == 1
                });
                // The permuted term takes each member's value from the member's image.
                interpretation.overrides = members
                    .iter()
                    .zip(permutation)
                    .map(|(&member, image)| (declaration(member), member_values[image]))
                    .collect();
                let mut permuted = HashMap::default();
                for (&root, &value) in terms.iter().zip(&canonical_values) {
                    assert_eq!(
                        term_value(
                            &snapshot,
                            &interpretation,
                            root,
                            &mut permuted,
                            &mut results
                        ),
                        value,
                        "{permutation:?} {:?}",
                        snapshot.term(root).unwrap()
                    );
                    samples += 1;
                }
                assert_eq!(
                    asserted.iter().all(|&root| permuted[&root] == 1),
                    conjunction,
                    "conjuncts under {permutation:?}"
                );
            }
        }
    }
    assert!(samples > 500_000 && folded > 5_000, "{samples} {folded}");
}

#[test]
fn unsupported_operators_have_no_canonical_form() {
    let (_session, snapshot) = captured(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
         (declare-const p Bool)(declare-const q Bool)(declare-fun P (U) Bool)\
         (assert (=> p q))(assert (xor p q))(assert (ite p q p))(assert (P (ite p a b)))\
         (assert (and p (or q (=> q p))))(assert (not (not (xor p p))))\
         (assert (= (ite p a b) c))(assert (distinct a (ite q a b) c))",
    );
    let term = captured_term(&snapshot);
    for root in roots(&snapshot) {
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        assert_eq!(
            canonicalize(
                root,
                &[],
                &[],
                &term,
                &mut arena,
                &mut HashMap::default(),
                &mut QfUfOrbitCanonicalScratchV1::default(),
            ),
            Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1),
            "{:?}",
            term(root).map(|data| data.operator)
        );
        assert_eq!(
            check_tagged_invariance(&[root], &[], &[], &[], &[], &term),
            Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
        );
    }
}

const FOLD_PRELUDE: &str = "(declare-sort U 0)(declare-fun c0 () U)(declare-fun c1 () U)\
    (declare-fun c2 () U)(declare-fun x () U)(declare-fun y () U)\
    (declare-fun k (Bool) U)(declare-fun P (U) Bool)(declare-fun B (Bool) Bool)\
    (declare-fun q () Bool)(declare-fun r () Bool)(declare-fun s () Bool)\
    (assert (distinct c0 c1 c2))";

fn asserted(prelude: &str, assertions: &[&str]) -> (Session, QuerySnapshot) {
    let mut script = prelude.to_string();
    for assertion in assertions {
        script.push_str(&format!("(assert {assertion})"));
    }
    captured(&script)
}

/// The captured nullary application of the declaration `name`.
pub(super) fn constant(session: &Session, snapshot: &QuerySnapshot, name: &str) -> Term {
    let declaration = session.lookup_declaration(name).unwrap();
    let asserted = snapshot
        .assertions()
        .iter()
        .map(|assertion| assertion.term)
        .collect::<Vec<_>>();
    reachable(snapshot, &asserted)
        .into_iter()
        .find(|&term| snapshot.term(term).unwrap().operator == Operator::Apply(declaration))
        .unwrap_or_else(|| panic!("{name} is not captured"))
}

#[test]
fn orbit_canonical_folds_keep_sign_operands_and_sort() {
    let cases = [
        ("(not (not (P c0)))", "(P c0)", "(not (P c0))"),
        ("(not (not (not (P c0))))", "(not (P c0))", "(P c0)"),
        ("(not true)", "false", "true"),
        ("(not false)", "true", "false"),
        ("(= (P c0) true)", "(P c0)", "(not (P c0))"),
        ("(= true (P c0))", "(P c0)", "true"),
        ("(= (P c0) false)", "(not (P c0))", "(P c0)"),
        ("(= false (P c0))", "(not (P c0))", "false"),
        ("(= (= c0 c1) true)", "(= c1 c0)", "(= c0 c2)"),
        ("(= (not q) (not r))", "(= r q)", "(not (= q r))"),
        ("(= (not q) r)", "(not (= q r))", "(= q r)"),
        ("(= q (not q))", "false", "true"),
        ("(= (not q) (not q))", "true", "false"),
        ("(distinct q r)", "(not (= r q))", "(= q r)"),
        ("(distinct q true)", "(not q)", "q"),
        ("(distinct q false)", "q", "(not q)"),
        ("(distinct q (not q))", "true", "false"),
        ("(distinct q r s)", "false", "(distinct c0 x y)"),
        ("(distinct (P c0) (P c1) (P c2))", "false", "true"),
        ("(or (P c0) false)", "(P c0)", "(or (P c0) q)"),
        ("(or false (P c0) false)", "(P c0)", "false"),
        ("(and (P c0) true)", "(P c0)", "(and (P c0) q)"),
        ("(and true true)", "true", "false"),
        ("(or false false)", "false", "true"),
        (
            "(or (P c0) (not (P c0)))",
            "true",
            "(or (P c0) (not (P c1)))",
        ),
        ("(and q (P c0) (not q))", "false", "(and q (P c0) (not r))"),
        ("(or q (or false q))", "q", "(or q r)"),
        ("(and (or q false) (or r false))", "(and r q)", "(or q r)"),
        ("(or (and q true) (not (not r)))", "(or r q)", "(and q r)"),
        ("(B (= q true))", "(B q)", "(B (not q))"),
        ("(B (or (= c0 c1) false))", "(B (= c1 c0))", "(B (= c0 c2))"),
        (
            "(= (k (= q true)) (k q))",
            "true",
            "(= (k (= q false)) (k q))",
        ),
        (
            "(distinct (k (or q false)) (k q))",
            "false",
            "(distinct (k (or q r)) (k q))",
        ),
    ];
    let assertions = cases
        .iter()
        .flat_map(|&(folded, equal, different)| [folded, equal, different])
        .collect::<Vec<_>>();
    let (_session, snapshot) = asserted(FOLD_PRELUDE, &assertions);
    let term = captured_term(&snapshot);
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut memo = HashMap::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    let ids = snapshot.assertions()[1..]
        .iter()
        .map(|assertion| {
            canonicalize(
                TermRef::Original(assertion.term),
                &[],
                &[],
                &term,
                &mut arena,
                &mut memo,
                &mut scratch,
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    assert_eq!(ids.len(), 3 * cases.len());
    for (index, (folded, equal, different)) in cases.into_iter().enumerate() {
        assert_eq!(ids[3 * index], ids[3 * index + 1], "{folded} {equal}");
        assert_ne!(ids[3 * index], ids[3 * index + 2], "{folded} {different}");
    }
}

#[test]
fn orbit_invariance_folds_arguments_and_splits_only_conjunctions() {
    let invariant = Ok(());
    let asymmetric = Err(CertificateError::InvalidSymmetryWitness);
    for (assertions, expected) in [
        (vec!["(P c0)", "(not (not (P c1)))"], invariant),
        (vec!["(P c0)", "(not (P c1))"], asymmetric),
        (vec!["(P c0)", "(= (P c1) true)"], invariant),
        (vec!["(P c0)", "(= (P c1) false)"], asymmetric),
        (vec!["(not (P c0))", "(= false (P c1))"], invariant),
        (vec!["(P c0)", "(or false (P c1))"], invariant),
        (vec!["(P c0)", "(or q (P c1))"], asymmetric),
        (vec!["(P c0)", "(and (P c1) true)"], invariant),
        (
            vec!["(= (k (P c0)) x)", "(= (k (= (P c1) true)) x)"],
            invariant,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (= (P c1) false)) x)"],
            asymmetric,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (or (P c1) false)) x)"],
            invariant,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (or (P c1) q)) x)"],
            asymmetric,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (and (P c1) true)) x)"],
            invariant,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (and (P c1) false)) x)"],
            asymmetric,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (not (not (P c1)))) x)"],
            invariant,
        ),
        (
            vec!["(= (k (P c0)) x)", "(= (k (not (P c1))) x)"],
            asymmetric,
        ),
        (
            vec![
                "(= (k (not (= (P c0) q))) x)",
                "(= (k (= (not (P c1)) q)) x)",
            ],
            invariant,
        ),
        (
            vec!["(= (k (= (P c0) q)) x)", "(= (k (= (not (P c1)) q)) x)"],
            asymmetric,
        ),
        (vec!["(= (k (and (P c0) (not (P c0)))) x)"], invariant),
        (vec!["(= (k (and (P c0) (not (P c1)))) x)"], asymmetric),
        (vec!["(= (k (distinct (P c0) q r)) x)"], invariant),
        (vec!["(= (k (distinct c0 x y)) x)"], asymmetric),
        (
            vec!["(not (= (k (= c0 x)) (k (= (= c0 x) true))))", "(P c1)"],
            invariant,
        ),
        (vec!["(and (P c0) q)", "(P c1)"], invariant),
        (vec!["(and (P c0) q)", "(and r (P c1) q)", "r"], invariant),
        (vec!["(and (P c0) q)", "(B (P c1))"], asymmetric),
        (vec!["(or (P c0) q)", "(P c1)"], asymmetric),
        (vec!["(not (or (P c0) q))", "(not (P c1))"], invariant),
        (vec!["(not (or (P c0) q))", "(P c1)"], asymmetric),
        (vec!["(not (and (P c0) q))", "(not (P c1))"], asymmetric),
        (
            vec!["(and (P c0) (or q (P c1)))", "(or q (P c0))", "(P c1)"],
            invariant,
        ),
    ] {
        let (_session, snapshot) = asserted(FOLD_PRELUDE, &assertions);
        let term = captured_term(&snapshot);
        let roots = roots(&snapshot);
        let constants = term(roots[0]).unwrap().arguments.collect::<Vec<_>>();
        let members = [constants[0], constants[1]];
        let swap = [constants[1], constants[0]];
        assert_eq!(
            check_tagged_invariance(&roots[1..], &[], &[], &members, &[&swap], &term),
            expected,
            "{assertions:?}"
        );
        assert_eq!(
            check_tagged_invariance(&[], &roots[1..], &[], &members, &[&swap], &term),
            expected,
            "assumed {assertions:?}"
        );
    }
}

pub(super) struct Stream<'a> {
    snapshot: &'a QuerySnapshot,
    pub(super) builder: CertificateBuilder,
    pub(super) checker: CertificateChecker<'a>,
}

impl<'a> Stream<'a> {
    pub(super) fn new(snapshot: &'a QuerySnapshot) -> Self {
        let builder = CertificateBuilder::new(snapshot).unwrap();
        let checker = CertificateChecker::new(
            snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Lemma,
        )
        .unwrap();
        Stream {
            snapshot,
            builder,
            checker,
        }
    }

    pub(super) fn fresh(
        &mut self,
        sort: Sort,
        operator: Operator,
        arguments: Vec<TermRef>,
    ) -> TermRef {
        let (id, step) = self
            .builder
            .fresh_term(sort, operator, arguments.into_boxed_slice());
        let outcome = self.checker.submit(step);
        assert!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            "{operator:?}: {outcome:?}"
        );
        TermRef::Fresh(id)
    }

    /// A fresh term with the operator, sort and arguments of `term`.
    fn copy(&mut self, term: Term) -> TermRef {
        let data = self.snapshot.term(term).unwrap();
        let arguments = data
            .arguments
            .iter()
            .copied()
            .map(TermRef::Original)
            .collect();
        self.fresh(data.sort, data.operator, arguments)
    }
}

/// Where a restriction names a fresh copy of its first member or of its candidate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Copied {
    Nowhere,
    Member,
    Image,
    Candidate,
    FreshMember,
    ClauseMember,
    ClauseCandidate,
}

/// The first restriction of a block whose range is assertion 0.
#[derive(Clone, Copy)]
pub(super) struct Restriction<'a> {
    pub(super) members: &'a [&'a str],
    /// A constant, or the first argument of assertion 1 when absent.
    pub(super) candidate: Option<&'a str>,
    pub(super) fresh: &'a str,
    /// The constants the clause equates the candidate with, in clause order.
    pub(super) locked: &'a [&'a str],
    pub(super) copied: Copied,
}

pub(super) fn restriction_outcome(
    script: &str,
    restriction: Restriction<'_>,
) -> CertificateOutcome {
    let (session, snapshot) = captured(script);
    let named = |name: &str| constant(&session, &snapshot, name);
    let members = restriction
        .members
        .iter()
        .map(|name| named(name))
        .collect::<Vec<_>>();
    let candidate = match restriction.candidate {
        Some(name) => named(name),
        None => {
            snapshot
                .term(snapshot.assertions()[1].term)
                .unwrap()
                .arguments[0]
        }
    };
    let mut stream = Stream::new(&snapshot);
    let range = &snapshot.assertions()[0];
    let root = stream.builder.step(CertificateRule::OriginalRoot {
        occurrence: InputOccurrence::Assertion(range.id),
        term: TermRef::Original(range.term),
    });
    let CertificateOutcome::Accepted(premise) = stream.checker.submit(root) else {
        panic!("the range root is rejected");
    };
    let copied = restriction.copied;
    let member_copy = stream.copy(members[0]);
    let candidate_copy = stream.copy(candidate);
    let mut listed = members
        .iter()
        .copied()
        .map(TermRef::Original)
        .collect::<Vec<_>>();
    if copied == Copied::Member {
        listed[0] = member_copy;
    }
    let image = |index: usize| match (copied, index) {
        (Copied::Image, 0) => member_copy,
        _ => listed[index],
    };
    let count = listed.len();
    let mut transposition = (0..count).map(image).collect::<Vec<_>>();
    transposition.swap(0, 1);
    let cycle = (0..count)
        .map(|position| image((position + count - 1) % count))
        .collect::<Vec<_>>();
    let fresh = named(restriction.fresh);
    let fresh = match copied {
        Copied::FreshMember if fresh == members[0] => member_copy,
        _ => TermRef::Original(fresh),
    };
    let clause = restriction
        .locked
        .iter()
        .map(|name| {
            let member = named(name);
            let left = match copied {
                Copied::Candidate | Copied::ClauseCandidate => candidate_copy,
                _ => TermRef::Original(candidate),
            };
            let right = match copied {
                Copied::ClauseMember if member == members[0] => member_copy,
                _ => TermRef::Original(member),
            };
            let equality = stream.fresh(snapshot.bool_sort(), Operator::Equal, vec![left, right]);
            Literal::positive(AtomRef::Term(equality))
        })
        .collect::<Vec<_>>();
    let block = stream.builder.begin_qf_uf_orbit_block_v1();
    let step = stream.builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        QfUfOrbitPermutationV1 {
            members: listed.into(),
            transposition: transposition.into(),
            cycle: cycle.into(),
        },
        premise,
        match copied {
            Copied::Candidate => candidate_copy,
            _ => TermRef::Original(candidate),
        },
        fresh,
        clause.into_boxed_slice(),
    );
    stream.checker.submit(step)
}

const PAIR_PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
    (declare-const x U)(declare-const y U)(declare-fun p (U) Bool)(declare-fun g (Bool) U)\
    (declare-const q Bool)(declare-const r Bool)(assert (or (= x a) (= x b)))";

const PAIR: Restriction<'static> = Restriction {
    members: &["a", "b"],
    candidate: Some("x"),
    fresh: "a",
    locked: &["a"],
    copied: Copied::Nowhere,
};

pub(super) const REJECTED: CertificateOutcome =
    CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness);

#[test]
fn orbit_restrictions_fold_boolean_arguments_and_reject_unequal_spellings() {
    for (valid, invalid) in [
        (
            "(assert (= (g (p a)) x))(assert (= (g (= (p b) true)) x))",
            "(assert (= (g (p a)) x))(assert (= (g (= (p b) false)) x))",
        ),
        (
            "(assert (= (g (not (p a))) x))(assert (= (g (= false (p b))) x))",
            "(assert (= (g (not (p a))) x))(assert (= (g (= true (p b))) x))",
        ),
        (
            "(assert (not (= (g (= a x)) (g (= (= a x) true)))))",
            "(assert (not (= (g (= a x)) (g (= (= a x) q)))))",
        ),
        (
            "(assert (= (g (p a)) x))(assert (= (g (or (p b) false)) x))",
            "(assert (= (g (p a)) x))(assert (= (g (or (p b) q)) x))",
        ),
        (
            "(assert (= (g (p a)) x))(assert (= (g (and true (p b))) x))",
            "(assert (= (g (p a)) x))(assert (= (g (and false (p b))) x))",
        ),
        (
            "(assert (= (g (p a)) x))(assert (= (g (not (not (p b)))) x))",
            "(assert (= (g (p a)) x))(assert (= (g (not (not (not (p b))))) x))",
        ),
        (
            "(assert (= (g (not (= (p a) q))) x))(assert (= (g (= (not (p b)) q)) x))",
            "(assert (= (g (= (p a) q)) x))(assert (= (g (= (not (p b)) q)) x))",
        ),
        (
            "(assert (= (g (not (p a))) x))(assert (= (g (distinct (p b) true)) x))",
            "(assert (= (g (not (p a))) x))(assert (= (g (distinct (p b) false)) x))",
        ),
        (
            "(assert (= (g (and (p a) (not (p a)))) x))",
            "(assert (= (g (and (p a) (not (p b)))) x))",
        ),
        (
            "(assert (= (g (or (p a) (not (p a)))) x))",
            "(assert (= (g (or (p a) (not q))) x))",
        ),
        (
            "(assert (= (g (distinct (p a) q r)) x))",
            "(assert (= (g (distinct a x y)) x))",
        ),
        (
            "(assert (and (p a) q))(assert (p b))",
            "(assert (or (p a) q))(assert (p b))",
        ),
        (
            "(assert (not (or (p a) q)))(assert (not (p b)))",
            "(assert (not (and (p a) q)))(assert (not (p b)))",
        ),
        (
            "(assert (not true))(assert (p a))",
            "(assert (not false))(assert (p a))",
        ),
    ] {
        assert!(
            matches!(
                restriction_outcome(&format!("{PAIR_PRELUDE}{valid}"), PAIR),
                CertificateOutcome::Accepted(_)
            ),
            "{valid}"
        );
        assert_eq!(
            restriction_outcome(&format!("{PAIR_PRELUDE}{invalid}"), PAIR),
            REJECTED,
            "{invalid}"
        );
    }
    assert_eq!(
        restriction_outcome(
            &format!("{PAIR_PRELUDE}(assert (= (g (xor (p a) (p a))) x))"),
            PAIR
        ),
        CertificateOutcome::Rejected(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
    );
}

#[test]
fn member_copies_reject_in_every_field_of_a_restriction() {
    for context in ["", "(assert (p a))(assert (p b))"] {
        let script = format!("{PAIR_PRELUDE}{context}");
        assert!(
            matches!(
                restriction_outcome(&script, PAIR),
                CertificateOutcome::Accepted(_)
            ),
            "{context}"
        );
        for copied in [
            Copied::Member,
            Copied::Image,
            Copied::Candidate,
            Copied::FreshMember,
            Copied::ClauseMember,
            Copied::ClauseCandidate,
        ] {
            assert_eq!(
                restriction_outcome(&script, Restriction { copied, ..PAIR }),
                REJECTED,
                "{context} {copied:?}"
            );
        }
    }
    assert_eq!(
        restriction_outcome(&format!("{PAIR_PRELUDE}(assert (p a))"), PAIR),
        REJECTED
    );
}

type FreshRow = (Operator, Sort, Vec<TermRef>);

/// Captured terms, and fresh term `index` as row `index`.
fn overlaid<'a>(
    snapshot: &'a QuerySnapshot,
    fresh: &'a [FreshRow],
) -> impl Fn(TermRef) -> Option<OrbitTerm<Terms>> + 'a {
    let captured = captured_term(snapshot);
    move |reference| match reference {
        TermRef::Original(_) => captured(reference),
        TermRef::Fresh(id) => {
            let (operator, sort, arguments) = fresh.get(id.index() as usize)?;
            Some(OrbitTerm {
                operator: *operator,
                sort: *sort,
                arguments: arguments.clone().into_iter(),
            })
        }
    }
}

/// A row with the operator and sort of a captured term.
fn like(snapshot: &QuerySnapshot, template: Term, arguments: Vec<TermRef>) -> FreshRow {
    let data = snapshot.term(template).unwrap();
    (data.operator, data.sort, arguments)
}

#[test]
fn a_member_copy_is_never_read_as_a_term_the_permutation_fixes() {
    let (session, snapshot) = captured(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const x U)\
         (declare-fun P (U) Bool)(declare-fun g (U) U)(assert (or (= x a) (= x b)))\
         (assert (P a))(assert (P b))(assert (P x))(assert (P (g a)))(assert (P (g b)))",
    );
    let [a, b, x] = ["a", "b", "x"].map(|name| constant(&session, &snapshot, name));
    let asserted = snapshot
        .assertions()
        .iter()
        .map(|assertion| assertion.term)
        .collect::<Vec<_>>();
    let [range, pa, pb, px, pga, pgb] = asserted[..] else {
        unreachable!()
    };
    let disjuncts = snapshot.term(range).unwrap().arguments.clone();
    let ga = snapshot.term(pga).unwrap().arguments[0];
    let fresh = |index| TermRef::Fresh(FreshTermId::new(index));
    let table = [
        (a, vec![]),
        (pa, vec![fresh(0)]),
        (disjuncts[0], vec![TermRef::Original(x), fresh(0)]),
        (range, vec![fresh(2), TermRef::Original(disjuncts[1])]),
        (x, vec![]),
        (px, vec![fresh(4)]),
        (ga, vec![TermRef::Original(a)]),
        (pga, vec![fresh(6)]),
    ]
    .map(|(template, arguments)| like(&snapshot, template, arguments));
    let term = overlaid(&snapshot, &table);
    let members = [a, b].map(TermRef::Original);
    let swap = [members[1], members[0]];
    let invalid = Err(CertificateError::InvalidSymmetryWitness);
    let tagged = |assertions: &[TermRef], assumptions: &[TermRef], clauses: &[Clause]| {
        check_tagged_invariance(assertions, assumptions, clauses, &members, &[&swap], &term)
    };
    // `P(a')` alone is not invariant under the swap of `a` and `b`.
    assert_eq!(tagged(&[TermRef::Original(pa)], &[], &[]), invalid);
    assert_eq!(tagged(&[fresh(1)], &[], &[]), invalid);
    assert_eq!(tagged(&[], &[fresh(1)], &[]), invalid);
    let clause: Clause = Box::new([Literal::positive(AtomRef::Term(fresh(1)))]);
    assert_eq!(tagged(&[], &[], &[clause]), invalid);
    let clause: Clause = Box::new([Literal::positive(AtomRef::Term(fresh(2)))]);
    assert_eq!(tagged(&[], &[], &[clause]), invalid);
    assert_eq!(
        check_term_invariant(fresh(0), &members, &[&swap], &term),
        invalid
    );
    assert_eq!(
        validate_range(fresh(3), TermRef::Original(x), &members, &term),
        invalid
    );
    assert_eq!(
        validate_range(TermRef::Original(range), fresh(4), &members, &term),
        invalid
    );
    assert_eq!(
        validate_range(TermRef::Original(range), fresh(0), &members, &term),
        invalid
    );
    // A copy of a term outside the orbit, and a copy above a captured member, still compare.
    assert_eq!(
        tagged(
            &[fresh(5), TermRef::Original(pa), TermRef::Original(pb)],
            &[],
            &[]
        ),
        Ok(())
    );
    assert_eq!(
        tagged(&[fresh(7), TermRef::Original(pgb)], &[], &[]),
        Ok(())
    );
    assert_eq!(tagged(&[fresh(7)], &[], &[]), invalid);
    assert_eq!(
        check_term_invariant(fresh(6), &members, &[&swap], &term),
        invalid
    );
    assert_eq!(
        validate_range(
            TermRef::Original(range),
            TermRef::Original(x),
            &members,
            &term
        ),
        Ok(())
    );
}

#[test]
fn a_negative_clause_literal_is_compared_as_a_negation() {
    let (session, snapshot) = captured(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun P (U) Bool)\
         (assert (P a))(assert (P b))",
    );
    let members = ["a", "b"].map(|name| TermRef::Original(constant(&session, &snapshot, name)));
    let swap = [members[1], members[0]];
    let [pa, pb] = [0, 1].map(|index| TermRef::Original(snapshot.assertions()[index].term));
    let term = captured_term(&snapshot);
    let unit = |atom, positive| -> Clause {
        Box::new([Literal {
            atom: AtomRef::Term(atom),
            positive,
        }])
    };
    let invariance =
        |clauses: &[Clause]| check_tagged_invariance(&[], &[], clauses, &members, &[&swap], &term);
    assert_eq!(invariance(&[unit(pa, true), unit(pb, true)]), Ok(()));
    assert_eq!(invariance(&[unit(pa, false), unit(pb, false)]), Ok(()));
    for clauses in [
        vec![unit(pa, false), unit(pb, true)],
        vec![unit(pa, true), unit(pb, false)],
        vec![unit(pa, false)],
    ] {
        assert_eq!(
            invariance(&clauses),
            Err(CertificateError::InvalidSymmetryWitness),
            "{clauses:?}"
        );
    }
}

const RANGE_PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
    (declare-const x U)(declare-const y U)(declare-const q Bool)(declare-fun h (Bool) U)\
    (declare-fun P (U) Bool)(assert (distinct a b x y))(assert (or q (P x)))";

/// Whether `range` is a range of `candidate` over `a` and `b`.
fn range_validity(range: &str, candidate: &str) -> Result<(), CertificateError> {
    let (session, snapshot) = asserted(
        RANGE_PRELUDE,
        &[range, &format!("(= {candidate} {candidate})")],
    );
    let members = ["a", "b"].map(|name| TermRef::Original(constant(&session, &snapshot, name)));
    let [.., range, anchor] = snapshot.assertions() else {
        unreachable!()
    };
    let candidate = snapshot.term(anchor.term).unwrap().arguments[0];
    let range = TermRef::Original(range.term);
    let term = captured_term(&snapshot);
    validate_range(range, TermRef::Original(candidate), &members, &term)
}

#[test]
fn a_range_is_a_disjunction_of_candidate_equalities_in_any_equivalent_spelling() {
    for range in [
        "(or (= x a) (= x b))",
        "(or (= a x) (= b x))",
        "(or (= x a) (= x b) false)",
        "(or (= x a) (or (= x b) false))",
        "(or (= x a) (= x b) (= x a))",
        "(or (= x a) (not (not (= x b))))",
        "(or (= x a) (= (= x b) true))",
        "(or (= x a) (= false (not (= x b))))",
        "(or (= x a) (and true (= x b)))",
        "(or (= x a) (not (distinct x b)))",
        "(or (= x a) (= x b) (and q (not q)))",
        "(or (= x a) (= x b) (distinct q q))",
        "(or (= x a) (= x b) (not (= y y)))",
    ] {
        assert_eq!(range_validity(range, "x"), Ok(()), "{range}");
    }
    for range in [
        "(or (= x a) (not (= x b)))",
        "(or (= x a) (distinct x b))",
        "(or (= x a) (= (= x b) false))",
        "(or (= x a) (= x b) q)",
        "(or (= x a) (= x b) (P x))",
        "(or (= x a) (= y b))",
        "(or (= x a) (= x y))",
        "(or (= x a) (= x b) (= y a))",
        "(or (= x a) (= x b) (= a b))",
        "(or (= x a) (= x a))",
        "(or (= x a) false)",
        "(or (= x a) (= x b) true)",
        "(or (= x a) (= x b) (or q (not q)))",
        "(or (= x a) (= x b) (= y y))",
        "(and (= x a) (= x b))",
        "(not (or (= x a) (= x b)))",
        "(= (= x a) (= x b))",
        "(or (= (h q) a) (= (h q) b))",
        "(or (= (h (= x a)) a) (= (h (= x b)) b))",
    ] {
        assert_eq!(
            range_validity(range, "x"),
            Err(CertificateError::InvalidSymmetryWitness),
            "{range}"
        );
    }
    // The candidate is compared by canonical form as well.
    let range = "(or (= (h q) a) (= (h (not (not q))) b))";
    for (candidate, expected) in [
        ("(h q)", Ok(())),
        ("(h (not (not q)))", Ok(())),
        ("(h (= q true))", Ok(())),
        ("(h (not q))", Err(CertificateError::InvalidSymmetryWitness)),
        ("(h true)", Err(CertificateError::InvalidSymmetryWitness)),
        ("x", Err(CertificateError::InvalidSymmetryWitness)),
    ] {
        assert_eq!(range_validity(range, candidate), expected, "{candidate}");
    }
    assert_eq!(
        range_validity("(or (= x a) (= x (ite q b a)))", "x"),
        Err(CertificateError::InvalidSymmetryWitness)
    );
}

const SUPPORT_PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
    (declare-const c U)(declare-const x U)(declare-const q Bool)(declare-fun w (Bool) U)\
    (declare-fun g (U) U)(declare-fun f (U U) U)(declare-fun P (U) Bool)\
    (assert (distinct a b c x))";

#[test]
fn a_candidate_locks_exactly_the_members_its_value_can_depend_on() {
    for (candidate, expected) in [
        ("x", &[][..]),
        ("(g a)", &["a"][..]),
        ("(f c a)", &["a", "c"]),
        ("(g (f b (g b)))", &["b"]),
        ("(w (= a a))", &[]),
        ("(w (= a b))", &["a", "b"]),
        ("(w (not (= c b)))", &["b", "c"]),
        ("(w (and (P a) false))", &[]),
        ("(w (or true (P b)))", &[]),
        ("(w (and (P b) true))", &["b"]),
        ("(w (or (P a) (not (P a))))", &[]),
        ("(w (or (P a) (not (P b))))", &["a", "b"]),
        ("(w (= (P c) (not (not (P c)))))", &[]),
        ("(w (= (P c) (not (P c))))", &[]),
        ("(w (distinct (P a) (P b) (P c)))", &[]),
        ("(w (distinct a b c))", &["a", "b", "c"]),
        ("(w (distinct a b a))", &[]),
        ("(f (w (= a a)) c)", &["c"]),
    ] {
        let (session, snapshot) =
            asserted(SUPPORT_PRELUDE, &[&format!("(= {candidate} {candidate})")]);
        let members = ["a", "b", "c"].map(|name| constant(&session, &snapshot, name));
        let anchor = snapshot.assertions()[1].term;
        let root = snapshot.term(anchor).unwrap().arguments[0];
        let term = captured_term(&snapshot);
        let support = orbit_support(
            TermRef::Original(root),
            &members.map(TermRef::Original),
            &term,
        )
        .unwrap();
        let expected = expected
            .iter()
            .map(|name| TermRef::Original(constant(&session, &snapshot, name)))
            .collect::<Vec<_>>();
        assert_eq!(support, expected, "{candidate}");
        // The candidate is invariant under every permutation of the other members.
        let free = members
            .iter()
            .map(|&member| TermRef::Original(member))
            .filter(|member| !support.contains(member))
            .collect::<Vec<_>>();
        if free.len() >= 2 {
            let images = members.map(TermRef::Original).map(|member| {
                match free.iter().position(|&free| free == member) {
                    Some(position) => free[(position + 1) % free.len()],
                    None => member,
                }
            });
            assert_eq!(
                check_term_invariant(
                    TermRef::Original(root),
                    &members.map(TermRef::Original),
                    &[&images],
                    &term
                ),
                Ok(()),
                "{candidate}"
            );
        }
    }
}

#[test]
fn a_restriction_may_spend_a_member_only_when_the_candidate_does_not_depend_on_it() {
    let triple = Restriction {
        members: &["a", "b", "c"],
        candidate: None,
        fresh: "a",
        locked: &["a"],
        copied: Copied::Nowhere,
    };
    // Assertion 0 is the range of the first candidate and assertion 1 names it.
    let script = |candidates: &[&str]| {
        let mut script = SUPPORT_PRELUDE.replace("(assert (distinct a b c x))", "");
        for candidate in candidates {
            script.push_str(&format!(
                "(assert (or (= {candidate} a) (= {candidate} b) (= {candidate} c)))"
            ));
            script.push_str(&format!("(assert (= {candidate} {candidate}))"));
        }
        script
    };
    // The value of `(w (= a a))` does not depend on `a`.
    let folded = script(&["(w (= a a))"]);
    assert!(matches!(
        restriction_outcome(&folded, triple),
        CertificateOutcome::Accepted(_)
    ));
    // `(g a)` depends on `a`; the three ranges keep the context symmetric.
    let dependent = script(&["(g a)", "(g b)", "(g c)"]);
    assert_eq!(restriction_outcome(&dependent, triple), REJECTED);
    assert!(matches!(
        restriction_outcome(
            &dependent,
            Restriction {
                fresh: "b",
                locked: &["a", "b"],
                ..triple
            }
        ),
        CertificateOutcome::Accepted(_)
    ));
    // A folded argument hides no dependency.
    let hidden = script(&[
        "(f a (w (= b b)))",
        "(f b (w (= c c)))",
        "(f c (w (= a a)))",
    ]);
    assert_eq!(restriction_outcome(&hidden, triple), REJECTED);
    assert!(matches!(
        restriction_outcome(
            &hidden,
            Restriction {
                fresh: "b",
                locked: &["a", "b"],
                ..triple
            }
        ),
        CertificateOutcome::Accepted(_)
    ));
    assert!(matches!(
        restriction_outcome(
            &hidden,
            Restriction {
                fresh: "c",
                locked: &["a", "c"],
                ..triple
            }
        ),
        CertificateOutcome::Accepted(_)
    ));
    assert_eq!(
        restriction_outcome(
            &hidden,
            Restriction {
                fresh: "c",
                locked: &["c"],
                ..triple
            }
        ),
        REJECTED
    );
}

/// Canonicalizes the last term of a table of (operator, sort, arguments) rows.
fn tabled(table: &[(Operator, Sort, Vec<u32>)]) -> Result<usize, CertificateError> {
    let term = |reference| {
        let TermRef::Fresh(id) = reference else {
            return None;
        };
        let (operator, sort, arguments) = table.get(id.index() as usize)?;
        Some(OrbitTerm {
            operator: *operator,
            sort: *sort,
            arguments: arguments
                .iter()
                .map(|&argument| TermRef::Fresh(FreshTermId::new(argument)))
                .collect::<Vec<_>>()
                .into_iter(),
        })
    };
    canonicalize(
        TermRef::Fresh(FreshTermId::new(table.len() as u32 - 1)),
        &[],
        &[],
        &term,
        &mut QfUfOrbitCanonicalArenaV1::default(),
        &mut HashMap::default(),
        &mut QfUfOrbitCanonicalScratchV1::default(),
    )
}

type TableRow = (Operator, Sort, Vec<u32>);

/// The rows `a`, `b` of one sort, `k` of another, Boolean `p`, `true` and `(not p)`, and sorts.
fn sorted_rows() -> (Vec<TableRow>, Sort, Sort, Sort) {
    let (session, snapshot) = captured(
        "(declare-sort U 0)(declare-sort V 0)(declare-const a U)(declare-const b U)\
         (declare-const k V)(declare-const p Bool)(assert (= a b))(assert (= k k))\
         (assert (not p))(assert true)",
    );
    let row = |name: &str| {
        let data = snapshot.term(constant(&session, &snapshot, name)).unwrap();
        (data.operator, data.sort, Vec::new())
    };
    let rows = vec![row("a"), row("b"), row("k"), row("p")];
    let (boolean, uninterpreted, other) = (snapshot.bool_sort(), rows[0].1, rows[2].1);
    let mut rows = rows;
    rows.push((Operator::BoolConst(true), boolean, Vec::new()));
    rows.push((Operator::Not, boolean, vec![3]));
    (rows, boolean, uninterpreted, other)
}

#[test]
fn mixed_sort_arguments_have_no_canonical_form() {
    let (rows, boolean, uninterpreted, _) = sorted_rows();
    // A connective of another sort that folds to its one operand, below a Boolean one.
    for connective in [Operator::And, Operator::Or] {
        let mut table = rows.clone();
        table.push((connective, uninterpreted, vec![0, 0]));
        table.push((Operator::Equal, boolean, vec![6, 0]));
        assert_eq!(
            tabled(&table),
            Err(CertificateError::InvalidSymmetryWitness),
            "{connective:?}"
        );
    }
    let with = |root: (Operator, Sort, Vec<u32>)| {
        let mut table = rows.clone();
        table.push(root);
        tabled(&table)
    };
    for well_sorted in [
        (Operator::Not, boolean, vec![3]),
        (Operator::Not, boolean, vec![5]),
        (Operator::Equal, boolean, vec![0, 1]),
        (Operator::Equal, boolean, vec![5, 3]),
        (Operator::Equal, boolean, vec![4, 3]),
        (Operator::Distinct, boolean, vec![0, 1]),
        (Operator::Distinct, boolean, vec![3, 4, 5]),
        (Operator::And, boolean, vec![3, 5]),
        (Operator::Or, boolean, vec![4, 3]),
    ] {
        assert!(with(well_sorted.clone()).is_ok(), "{well_sorted:?}");
    }
    for mixed in [
        (Operator::Not, boolean, vec![0]),
        (Operator::And, boolean, vec![3, 0]),
        (Operator::Or, boolean, vec![0, 3]),
        (Operator::And, boolean, vec![0, 1]),
        (Operator::Equal, boolean, vec![0, 3]),
        (Operator::Equal, boolean, vec![0, 2]),
        (Operator::Equal, boolean, vec![5, 0]),
        (Operator::Equal, boolean, vec![0, 5]),
        (Operator::Equal, boolean, vec![4, 0]),
        (Operator::Equal, boolean, vec![2, 4]),
        (Operator::Distinct, boolean, vec![0, 3]),
        (Operator::Distinct, boolean, vec![5, 2]),
        (Operator::Distinct, boolean, vec![0, 2, 1]),
        (Operator::Distinct, boolean, vec![3, 0, 1]),
        (Operator::Distinct, boolean, vec![0, 1, 4]),
    ] {
        assert_eq!(
            with(mixed.clone()),
            Err(CertificateError::InvalidSymmetryWitness),
            "{mixed:?}"
        );
    }
}

/// The first restriction of `x` over `a` and `b` in [`PAIR_PRELUDE`], with fresh terms for its
/// range and its clause atom given their sorts.
fn pair_check(
    range_sort: Sort,
    atom_sort: Sort,
    snapshot: &QuerySnapshot,
    [a, b, x]: [Term; 3],
) -> Result<(), CertificateError> {
    use super::super::schema::{AcceptedStepId, StepId};

    let [a, b, x] = [a, b, x].map(TermRef::Original);
    let fresh = |index| TermRef::Fresh(FreshTermId::new(index));
    let rows = [
        (Operator::Equal, range_sort, vec![x, a]),
        (Operator::Equal, range_sort, vec![x, b]),
        (Operator::Or, range_sort, vec![fresh(0), fresh(1)]),
        (Operator::Equal, atom_sort, vec![x, a]),
    ];
    let binding = CheckBinding::for_snapshot(snapshot).unwrap();
    let restriction = QfUfOrbitRestrictionV1 {
        binding: binding.clone(),
        block: QfUfOrbitBlockId::new(0),
        position: 0,
        permutation: QfUfOrbitPermutationV1 {
            members: [a, b].into(),
            transposition: [b, a].into(),
            cycle: [b, a].into(),
        },
        range_premise: AcceptedStepId::new(1, StepId::new(0)),
        candidate: x,
        fresh: a,
        clause: [Literal::positive(AtomRef::Term(fresh(3)))].into(),
    };
    QfUfOrbitStateV1::default()
        .check(
            &binding,
            &restriction,
            fresh(2),
            snapshot.bool_sort(),
            overlaid(snapshot, &rows),
        )
        .map(|_| ())
}

#[test]
fn a_restriction_reads_no_connective_of_a_non_boolean_sort() {
    let (session, snapshot) = captured(PAIR_PRELUDE);
    let constants = ["a", "b", "x"].map(|name| constant(&session, &snapshot, name));
    let boolean = snapshot.bool_sort();
    let uninterpreted = snapshot.term(constants[0]).unwrap().sort;
    assert_eq!(pair_check(boolean, boolean, &snapshot, constants), Ok(()));
    for (range_sort, atom_sort) in [
        (uninterpreted, boolean),
        (boolean, uninterpreted),
        (uninterpreted, uninterpreted),
    ] {
        assert_eq!(
            pair_check(range_sort, atom_sort, &snapshot, constants),
            Err(CertificateError::InvalidSymmetryWitness)
        );
    }
}
