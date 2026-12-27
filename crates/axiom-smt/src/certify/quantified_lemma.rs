//! Lemma clauses about closed quantified claims, and the ground refutation
//! of a stream's facts.
//!
//! A lemma names a closed universal claim `Q = forall xs. F`, one term per
//! variable of its block (index zero is the innermost variable), and the
//! claimed clause:
//! - an instance lemma `not Q or F[ts]` is universal elimination, valid
//!   whatever `Q` is, so it needs no premise; its terms are closed and of their
//!   variables' sorts;
//! - a Skolem lemma `Q or not F[ks]` takes one new fresh constant per variable,
//!   the next registry identities in binder order (outermost first).
//!   It preserves satisfiability: in a model where `Q` is false some values
//!   falsify `F`, and the new constants may be those values. A constant already
//!   in the registry, or one used twice, would constrain an earlier obligation
//!   too, so it is refused.
//!
//! In a Skolem lemma, `not F[ks]` is written without a double negation: when
//! `F` is a negation, the clause holds its operand.
//!
//! The ground refutation takes the stream's cited live facts and builds a
//! private ground query of them. Each maximal quantified subformula of a fact is
//! an atom. An existential `exists xs. F` is the negation of the universal
//! `forall xs. G`, where `G` is `not F` written without a double negation. An
//! atom is bound to its universal claim by the checker's own table, which is
//! keyed by the claim's structure; the producer never names an atom. The table
//! gives each atom a Boolean constant of a private session, each fresh symbol a
//! declaration of its registered signature, and each declaration and sort of
//! the query one of the same shape. The Full path accepts a certificate
//! checker for exactly that query. The BV path accepts a typed session
//! receipt that binds the ground capture to a checked BV refutation and
//! rechecks the retained receipt at publication.

use std::collections::HashMap;

use super::{
    compare_claim_nodes, described, label, walk_vector_term, ClaimNode, FactFormula, FactId,
    FreshEntry, FreshRegistry, FreshSource, FreshSymbol, InstanceBudget, Meter, QuantifiedChecker,
    Refusal, VectorTerm, Verdict,
};
#[cfg(any(test, feature = "certify"))]
use crate::certify::{CertificateChecker, UnsatEvidenceLevel};
use crate::check_control::CheckControl;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::session::Session;
use crate::term::{Declaration, Operator, Sort, SortDescriptor, Term};

/// A lemma about a closed universal claim: its block's terms in de Bruijn
/// index order, and the claimed clause.
#[derive(Debug)]
pub struct LemmaClaim {
    /// The closed universal claim, the lemma's atom.
    pub quantified: ClaimNode,
    /// One term per variable of the block, index zero being the innermost
    /// variable: closed terms for an instance lemma, new nullary fresh
    /// symbols for a Skolem lemma.
    pub vector: Box<[ClaimNode]>,
    /// The claimed clause.
    pub clause: ClaimNode,
}

/// Which lemma a claim is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Lemma {
    Instance,
    Skolem,
}

/// The block of a closed universal claim: its binder sorts and body. The
/// claim's labels must be the declared sorts.
fn closed_universal<'c>(
    snapshot: &QuerySnapshot,
    fresh: &FreshRegistry,
    claim: &'c ClaimNode,
    meter: &mut Meter<'_>,
) -> Result<(&'c [Sort], &'c ClaimNode), Verdict> {
    let ClaimNode::Forall { binders, body } = claim else {
        return Err(Verdict::Refused(Refusal::OpenClaim));
    };
    match walk_vector_term(snapshot, fresh, claim, meter)? {
        VectorTerm::Closed { sorted: true } if !binders.is_empty() => Ok((binders, body)),
        _ => Err(Verdict::Refused(Refusal::OpenClaim)),
    }
}

/// The clause's two disjuncts, the first one `Q` (Skolem) or `not Q`
/// (instance) for exactly the lemma's claim.
fn disjuncts<'c>(
    lemma: Lemma,
    claim: &LemmaClaim,
    clause: &'c ClaimNode,
    meter: &mut Meter<'_>,
) -> Result<&'c ClaimNode, Verdict> {
    let ClaimNode::Ground {
        operator: Operator::Or,
        arguments,
        ..
    } = clause
    else {
        return Err(Verdict::Refused(Refusal::LemmaPolarity));
    };
    let [atom, instance] = &arguments[..] else {
        return Err(Verdict::Refused(Refusal::LemmaPolarity));
    };
    let atom = match (lemma, atom) {
        (Lemma::Skolem, atom) => atom,
        (
            Lemma::Instance,
            ClaimNode::Ground {
                operator: Operator::Not,
                arguments,
                ..
            },
        ) if arguments.len() == 1 => &arguments[0],
        (Lemma::Instance, _) => return Err(Verdict::Refused(Refusal::LemmaPolarity)),
    };
    if compare_claim_nodes(atom, &claim.quantified, meter)? {
        Ok(instance)
    } else {
        Err(Verdict::Refused(Refusal::LemmaPolarity))
    }
}

/// Check a lemma and return the fresh symbols a Skolem lemma introduces.
pub(super) fn check_lemma(
    snapshot: &QuerySnapshot,
    fresh: &FreshRegistry,
    lemma: Lemma,
    claim: &LemmaClaim,
    meter: &mut Meter<'_>,
) -> Result<Vec<(FreshSymbol, Sort)>, Verdict> {
    let (binders, body) = closed_universal(snapshot, fresh, &claim.quantified, meter)?;
    let k = binders.len();
    if claim.vector.len() != k {
        return Err(Verdict::Refused(Refusal::WrongLength {
            expected: described(k),
            found: described(claim.vector.len()),
        }));
    }
    let mut introduced = Vec::new();
    for (index, term) in claim.vector.iter().enumerate() {
        let position = described(index);
        let expected = binders[k - 1 - index];
        match lemma {
            Lemma::Instance => {
                let sorted = match walk_vector_term(snapshot, fresh, term, meter)? {
                    VectorTerm::Open => {
                        return Err(Verdict::Refused(Refusal::OpenSubstitution { position }));
                    }
                    VectorTerm::Closed { sorted } => sorted,
                };
                let bool_sort = snapshot.bool_sort();
                let of_sort = matches!(term, ClaimNode::Ground { .. } | ClaimNode::Fresh { .. })
                    && label(term, bool_sort) == expected;
                if !sorted || !of_sort {
                    return Err(Verdict::Refused(Refusal::SortMismatch { position }));
                }
            }
            Lemma::Skolem => {
                let ClaimNode::Fresh {
                    symbol,
                    sort,
                    arguments,
                } = term
                else {
                    return Err(Verdict::Refused(Refusal::NotFresh { position }));
                };
                // The next identities, one per variable outermost first, never
                // a registered one.
                let next = fresh.entries.len() + (k - 1 - index);
                if usize::try_from(symbol.0).ok() != Some(next) || !arguments.is_empty() {
                    return Err(Verdict::Refused(Refusal::NotFresh { position }));
                }
                if *sort != expected {
                    return Err(Verdict::Refused(Refusal::SortMismatch { position }));
                }
                introduced.push((*symbol, *sort));
            }
        }
    }
    introduced.sort_by_key(|(symbol, _)| symbol.0);
    let instance = disjuncts(lemma, claim, &claim.clause, meter)?;
    let negated = lemma == Lemma::Skolem;
    if substituted_matches(body, &claim.vector, instance, negated, meter)? {
        Ok(introduced)
    } else {
        Err(Verdict::Refused(Refusal::ConclusionDiffers {
            at: Box::new([]),
        }))
    }
}

/// Whether `claimed` is `body` with block variable `i` replaced by vector
/// entry `i` (negated, without a double negation, when `negated`). The vector
/// terms are closed, so an inner variable keeps its index.
fn substituted_matches(
    body: &ClaimNode,
    vector: &[ClaimNode],
    claimed: &ClaimNode,
    negated: bool,
    meter: &mut Meter<'_>,
) -> Result<bool, Verdict> {
    let (body, claimed) = if !negated {
        (body, claimed)
    } else {
        match (body, claimed) {
            (
                ClaimNode::Ground {
                    operator: Operator::Not,
                    arguments,
                    ..
                },
                claimed,
            ) if arguments.len() == 1 => (&arguments[0], claimed),
            (
                body,
                ClaimNode::Ground {
                    operator: Operator::Not,
                    arguments,
                    ..
                },
            ) if arguments.len() == 1 => (body, &arguments[0]),
            _ => return Ok(false),
        }
    };
    let k = vector.len();
    let mut stack: Vec<(&ClaimNode, &ClaimNode, usize)> = vec![(body, claimed, 0)];
    while let Some((body, claimed, depth)) = stack.pop() {
        meter.charge(1)?;
        match (body, claimed) {
            (ClaimNode::Bound { index, sort }, claimed) => {
                let index = usize::try_from(*index).unwrap_or(usize::MAX);
                if index < depth {
                    if !matches!(claimed, ClaimNode::Bound { index: i, sort: s }
                        if usize::try_from(*i).ok() == Some(index) && s == sort)
                    {
                        return Ok(false);
                    }
                } else {
                    let Some(entry) = vector.get(index - depth).filter(|_| index - depth < k)
                    else {
                        return Ok(false);
                    };
                    if !compare_claim_nodes(entry, claimed, meter)? {
                        return Ok(false);
                    }
                }
            }
            (
                ClaimNode::Ground {
                    operator,
                    sort,
                    arguments,
                },
                ClaimNode::Ground {
                    operator: other,
                    sort: other_sort,
                    arguments: other_arguments,
                },
            ) => {
                if operator != other
                    || sort != other_sort
                    || arguments.len() != other_arguments.len()
                {
                    return Ok(false);
                }
                stack.extend(
                    arguments
                        .iter()
                        .zip(other_arguments.iter())
                        .map(|(b, c)| (b, c, depth)),
                );
            }
            (
                ClaimNode::Fresh {
                    symbol,
                    sort,
                    arguments,
                },
                ClaimNode::Fresh {
                    symbol: other,
                    sort: other_sort,
                    arguments: other_arguments,
                },
            ) => {
                if symbol != other || sort != other_sort || arguments.len() != other_arguments.len()
                {
                    return Ok(false);
                }
                stack.extend(
                    arguments
                        .iter()
                        .zip(other_arguments.iter())
                        .map(|(b, c)| (b, c, depth)),
                );
            }
            (
                ClaimNode::Forall { binders, body },
                ClaimNode::Forall {
                    binders: other,
                    body: other_body,
                },
            )
            | (
                ClaimNode::Exists { binders, body },
                ClaimNode::Exists {
                    binders: other,
                    body: other_body,
                },
            ) => {
                if binders != other {
                    return Ok(false);
                }
                let depth = depth
                    .checked_add(binders.len())
                    .ok_or(Verdict::Refused(Refusal::DepthOverflow))?;
                stack.push((body, other_body, depth));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

impl<'s> QuantifiedChecker<'s> {
    /// Check a lemma; accept its clause as a fact and register a Skolem
    /// lemma's new symbols.
    pub(super) fn lemma(
        &mut self,
        lemma: Lemma,
        claim: LemmaClaim,
        meter: &mut Meter<'_>,
    ) -> Result<Option<FactId>, Verdict> {
        match check_lemma(self.snapshot, &self.fresh, lemma, &claim, meter) {
            Ok(introduced) => {
                let fact = described(self.facts.len());
                for (variable, (_, sort)) in introduced.into_iter().enumerate() {
                    self.fresh.entries.push(FreshEntry {
                        source: FreshSource::Lemma { fact, variable },
                        arguments: Box::new([]),
                        result: sort,
                        scope: self.scope,
                        live: true,
                    });
                }
                Ok(Some(self.accept(claim.clause)))
            }
            Err(verdict) => self.poison(verdict),
        }
    }

    /// Build the private ground query of the cited live facts. The query is
    /// the stream's: [`Self::ground_refuted`] accepts no other.
    pub fn ground_query(
        &mut self,
        facts: &[FactId],
        budget: &InstanceBudget,
        control: &CheckControl,
    ) -> Result<GroundQuery, Verdict> {
        if self.poisoned {
            return Err(Verdict::Refused(Refusal::Poisoned));
        }
        let mut meter = Meter::new(budget, control);
        match self.translate(facts, &mut meter) {
            Ok(query) => {
                self.ground.push(query.snapshot.capture_identity());
                Ok(query)
            }
            Err(verdict) => self.poison(verdict),
        }
    }

    /// Only this fresh stream can introduce zero-instance facts. Take roots
    /// directly from the capture and keep all declaration mappings shared.
    pub(crate) fn refute_at_zero(
        snapshot: &'s QuerySnapshot,
        budget: &InstanceBudget,
        control: &CheckControl,
    ) -> Option<super::QuantifiedRefutation> {
        use crate::query::Logic;
        if !snapshot.is_quantified()
            || !matches!(snapshot.config().logic, Logic::Aufbv | Logic::QfAufbv)
        {
            return None;
        }
        let mut checker = Self::new(snapshot);
        let view = snapshot.original_view().ok()?;
        let mut facts = Vec::new();
        for assertion in view.assertions() {
            control.poll().ok()?;
            facts.try_reserve(1).ok()?;
            checker.facts.try_reserve(1).ok()?;
            facts.push(checker.accept_formula(FactFormula::ZeroAssertion(assertion.root)));
        }
        if facts.is_empty() {
            return None;
        }
        let ground = checker.ground_query(&facts, budget, control).ok()?;
        checker.ground_bv_refuted(ground, control).ok()?;
        let proof = checker.finalize().ok()?;
        control.poll().ok()?;
        (proof.has_bv_receipt() && proof.refutes(snapshot)).then_some(proof)
    }

    fn translate(&self, facts: &[FactId], meter: &mut Meter<'_>) -> Result<GroundQuery, Verdict> {
        let mut ground = Ground::new(self.snapshot, &self.fresh);
        let mut proxies = 0;
        for &fact in facts {
            let formula = self.live_formula(fact)?;
            let term = match formula {
                FactFormula::Owned(node) => ground.term(node, meter)?,
                FactFormula::Sampled(claim) => ground.sampled(claim, meter)?,
                FactFormula::ZeroAssertion(root) => {
                    ground.zero_assertion(*root, &mut proxies, meter)?
                }
            };
            ground
                .session
                .assert(term, None)
                .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
        }
        let snapshot = ground
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
        Ok(GroundQuery {
            _session: ground.session,
            snapshot,
            facts: facts.into(),
            source_sorts: ground
                .sorts
                .into_iter()
                .map(|(source, target)| (target, source))
                .collect(),
            source_bool: self.snapshot.bool_sort(),
            source_declarations: ground
                .declarations
                .iter()
                .map(|(source, target)| (*target, *source))
                .collect(),
            declarations: ground.declarations,
            symbols: ground.symbols,
            atoms: ground.atoms,
        })
    }

    /// Accept a ground query of this stream as refuted when `certificate`
    /// certified exactly its capture UNSAT at the Full evidence level and
    /// every fact it holds is still live.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn ground_refuted(
        &mut self,
        query: &GroundQuery,
        certificate: &CertificateChecker<'_>,
    ) -> Result<(), Verdict> {
        if self.poisoned {
            return Err(Verdict::Refused(Refusal::Poisoned));
        }
        let ours = self
            .ground
            .iter()
            .any(|identity| identity.same_capture(&query.snapshot));
        if !ours {
            return self.poison(Verdict::Refused(Refusal::ForeignCapture));
        }
        if let Some(verdict) = query
            .facts
            .iter()
            .find_map(|&fact| self.live_formula(fact).err())
        {
            return self.poison(verdict);
        }
        if !certificate.certifies(&query.snapshot, UnsatEvidenceLevel::Full) {
            return self.poison(Verdict::Refused(Refusal::GroundNotRefuted));
        }
        self.refuted = true;
        Ok(())
    }

    pub(crate) fn ground_bv_refuted(
        &mut self,
        query: GroundQuery,
        control: &CheckControl,
    ) -> Result<(), Verdict> {
        if self.poisoned {
            return Err(Verdict::Refused(Refusal::Poisoned));
        }
        if !self.snapshot.config().logic.is_bit_vector()
            || !self
                .ground
                .iter()
                .any(|identity| identity.same_capture(&query.snapshot))
        {
            return self.poison(Verdict::Refused(Refusal::ForeignCapture));
        }
        for &fact in &query.facts {
            if let Err(verdict) = self.live_formula(fact) {
                return self.poison(verdict);
            }
        }
        let Some(receipt) =
            crate::session::CheckedQuantifiedBvGround::check(&query.snapshot, control)
        else {
            return self.poison(Verdict::Refused(Refusal::GroundNotRefuted));
        };
        if !receipt.matches(&query.snapshot) {
            return self.poison(Verdict::Refused(Refusal::GroundNotRefuted));
        }
        self.bv = Some(Box::new(BvRefutation {
            _query: query,
            receipt,
        }));
        self.refuted = true;
        Ok(())
    }
}

pub(super) struct BvRefutation {
    _query: GroundQuery,
    receipt: crate::session::CheckedQuantifiedBvGround,
}

impl BvRefutation {
    pub(super) fn validates(&self) -> bool {
        self.receipt.matches(&self._query.snapshot)
    }
}

impl std::fmt::Debug for BvRefutation {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BvRefutation")
            .finish_non_exhaustive()
    }
}

/// The private ground query of a stream's facts. Only
/// [`QuantifiedChecker::ground_query`] builds one; its session keeps the
/// query's scope alive.
pub struct GroundQuery {
    _session: Session,
    snapshot: QuerySnapshot,
    facts: Box<[FactId]>,
    source_sorts: HashMap<Sort, Sort>,
    source_bool: Sort,
    source_declarations: HashMap<Declaration, Declaration>,
    declarations: HashMap<Declaration, Declaration>,
    symbols: HashMap<FreshSymbol, Declaration>,
    atoms: HashMap<Vec<Token>, Term>,
}

/// A ground query declaration's identity in every ground query of one quantified search. The
/// private session names its declarations anew for each query; the source declaration, fresh
/// symbol or canonical claim behind a declaration does not change.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct GroundIdentity(Identity);

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Identity {
    Source(Declaration),
    Fresh(FreshSymbol),
    Atom(Vec<Token>),
}

impl GroundQuery {
    /// The Boolean constant the query gives the closed universal `claim`, when a fact names it.
    pub(crate) fn atom_declaration(
        &self,
        claim: &ClaimNode,
        control: &CheckControl,
    ) -> Option<Declaration> {
        let mut meter = Meter::new(&InstanceBudget::default(), control);
        let (negated, key) = canonical(claim, self.source_bool, &mut meter).ok()?;
        if negated {
            return None;
        }
        match self.snapshot.term(*self.atoms.get(&key)?)?.operator {
            Operator::Apply(mapped) => Some(mapped),
            _ => None,
        }
    }

    /// Each declaration of the query with its [`GroundIdentity`].
    pub(crate) fn identities(&self) -> HashMap<Declaration, GroundIdentity> {
        let sources = self
            .source_declarations
            .iter()
            .map(|(&mapped, &source)| (mapped, Identity::Source(source)));
        let symbols = self
            .symbols
            .iter()
            .map(|(&symbol, &mapped)| (mapped, Identity::Fresh(symbol)));
        let atoms = self.atoms.iter().filter_map(|(claim, &atom)| {
            match self.snapshot.term(atom)?.operator {
                Operator::Apply(mapped) => Some((mapped, Identity::Atom(claim.clone()))),
                _ => None,
            }
        });
        sources
            .chain(symbols)
            .chain(atoms)
            .map(|(mapped, identity)| (mapped, GroundIdentity(identity)))
            .collect()
    }

    pub(crate) fn original_sort(&self, mapped: Sort) -> Option<Sort> {
        if mapped == self.snapshot.bool_sort() {
            Some(self.source_bool)
        } else {
            self.source_sorts.get(&mapped).copied()
        }
    }

    pub(crate) fn original_declaration(&self, mapped: Declaration) -> Option<Declaration> {
        self.source_declarations.get(&mapped).copied()
    }

    pub(crate) fn declarations(&self) -> &HashMap<Declaration, Declaration> {
        &self.declarations
    }

    pub(crate) fn symbols(&self) -> impl Iterator<Item = (u32, Declaration)> + '_ {
        self.symbols
            .iter()
            .map(|(symbol, declaration)| (symbol.0, *declaration))
    }

    /// The captured query to decide.
    pub fn snapshot(&self) -> &QuerySnapshot {
        &self.snapshot
    }
}

/// A token of a claim's canonical structure: existentials rewritten as
/// negated universals, without a double negation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Token {
    Ground(Operator, Sort, usize),
    Bound(u32, Sort),
    Forall(Box<[Sort]>),
    Fresh(FreshSymbol, Sort, usize),
}

/// The private ground query of a stream's facts and the table that binds its
/// symbols.
struct Ground<'s> {
    snapshot: &'s QuerySnapshot,
    fresh: &'s FreshRegistry,
    session: Session,
    sorts: HashMap<Sort, Sort>,
    declarations: HashMap<Declaration, Declaration>,
    symbols: HashMap<FreshSymbol, Declaration>,
    /// Each atom's universal claim, by canonical structure.
    atoms: HashMap<Vec<Token>, Term>,
}

/// A step of the translation of a fact: visit a node, or build a node from the
/// translations of its arguments.
enum Task<'c> {
    Visit(&'c ClaimNode),
    Build(&'c ClaimNode),
}

impl<'s> Ground<'s> {
    fn new(snapshot: &'s QuerySnapshot, fresh: &'s FreshRegistry) -> Self {
        use crate::query::Logic;
        let logic = match snapshot.config().logic {
            Logic::QfUf | Logic::QfAx | Logic::Uf => None,
            Logic::Bv | Logic::QfBv => Some(Logic::QfBv),
            Logic::UfBv | Logic::QfUfBv => Some(Logic::QfUfBv),
            Logic::Abv | Logic::QfAbv => Some(Logic::QfAbv),
            Logic::Aufbv | Logic::QfAufbv => Some(Logic::QfAufbv),
        };
        Self {
            snapshot,
            fresh,
            session: if let Some(logic) = logic {
                Session::try_with_config(crate::query::SessionConfig {
                    logic,
                    ..Default::default()
                })
                .expect("admitted bit-vector configuration")
            } else {
                Session::new()
            },
            sorts: HashMap::new(),
            declarations: HashMap::new(),
            symbols: HashMap::new(),
            atoms: HashMap::new(),
        }
    }

    fn sort(&mut self, sort: Sort) -> Result<Sort, Verdict> {
        if sort == self.snapshot.bool_sort() {
            return Ok(self.session.bool_sort());
        }
        if let Some(&mapped) = self.sorts.get(&sort) {
            return Ok(mapped);
        }
        if let Some(captured) = self
            .snapshot
            .captured_arrays()
            .iter()
            .find(|captured| captured.roles.array == sort)
            .cloned()
        {
            let roles = captured.roles;
            if !self.snapshot.config().logic.has_arrays() || roles.constant_array.is_some() {
                return Err(Verdict::Refused(Refusal::IllFormedFact));
            }
            let select = self
                .snapshot
                .declaration(roles.select)
                .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
            let store = self
                .snapshot
                .declaration(roles.store)
                .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
            if select.arguments != [roles.array, roles.index]
                || select.result != roles.element
                || store.arguments != [roles.array, roles.index, roles.element]
                || store.result != roles.array
            {
                return Err(Verdict::Refused(Refusal::IllFormedFact));
            }
            let index = self.scalar_sort(roles.index, &captured.index)?;
            let element = self.scalar_sort(roles.element, &captured.element)?;
            let mapped = self
                .session
                .intern_array_sort(index, element)
                .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
            let mapped_roles = self
                .session
                .array_roles()
                .find(|roles| roles.array == mapped)
                .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
            self.sorts.insert(sort, mapped);
            self.declarations.insert(roles.select, mapped_roles.select);
            self.declarations.insert(roles.store, mapped_roles.store);
            return Ok(mapped);
        }
        if let Some(width) = self.snapshot.bit_vector_width(sort) {
            let mapped = self
                .session
                .bit_vector_sort(width)
                .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
            self.sorts.insert(sort, mapped);
            return Ok(mapped);
        }
        if self.snapshot.sort(sort).is_none() || self.snapshot.config().logic.is_bit_vector() {
            return Err(Verdict::Refused(Refusal::IllFormedFact));
        }
        let name = format!("s{}", self.sorts.len());
        let mapped = self
            .session
            .declare_sort(&name)
            .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
        self.sorts.insert(sort, mapped);
        Ok(mapped)
    }

    fn scalar_sort(&mut self, source: Sort, descriptor: &SortDescriptor) -> Result<Sort, Verdict> {
        if self
            .snapshot
            .sort_descriptor(source)
            .is_some_and(|captured| captured != descriptor)
            || self
                .snapshot
                .captured_arrays()
                .iter()
                .any(|captured| captured.roles.array == source)
        {
            return Err(Verdict::Refused(Refusal::IllFormedFact));
        }
        let mapped = match descriptor {
            SortDescriptor::Boolean if source == self.snapshot.bool_sort() => {
                self.session.bool_sort()
            }
            SortDescriptor::BitVector(width) => self
                .session
                .bit_vector_sort(width.get())
                .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?,
            _ => return Err(Verdict::Refused(Refusal::IllFormedFact)),
        };
        self.sorts.insert(source, mapped);
        Ok(mapped)
    }

    fn declare(
        &mut self,
        name: String,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<Declaration, Verdict> {
        let arguments = arguments
            .iter()
            .map(|&sort| self.sort(sort))
            .collect::<Result<Vec<_>, _>>()?;
        let result = self.sort(result)?;
        self.session
            .declare(&name, &arguments, result)
            .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))
    }

    fn declaration(&mut self, declaration: Declaration) -> Result<Declaration, Verdict> {
        if let Some(&mapped) = self.declarations.get(&declaration) {
            return Ok(mapped);
        }
        if let Some(array) = self.snapshot.captured_arrays().iter().find_map(|captured| {
            let roles = captured.roles;
            (roles.select == declaration || roles.store == declaration).then_some(roles.array)
        }) {
            self.sort(array)?;
            return self
                .declarations
                .get(&declaration)
                .copied()
                .ok_or(Verdict::Refused(Refusal::IllFormedFact));
        }
        let view = self
            .snapshot
            .declaration(declaration)
            .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
        let (arguments, result) = (view.arguments.to_vec(), view.result);
        let name = format!("f{}", self.declarations.len());
        let mapped = self.declare(name, &arguments, result)?;
        self.declarations.insert(declaration, mapped);
        Ok(mapped)
    }

    fn symbol(&mut self, symbol: FreshSymbol) -> Result<Declaration, Verdict> {
        if let Some(&mapped) = self.symbols.get(&symbol) {
            return Ok(mapped);
        }
        let entry = self
            .fresh
            .entry(symbol)
            .filter(|entry| entry.live)
            .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
        let (arguments, result) = (entry.arguments.to_vec(), entry.result);
        if self.snapshot.config().logic.is_bit_vector() && !arguments.is_empty() {
            return Err(Verdict::Refused(Refusal::IllFormedFact));
        }
        let mapped = self.declare(format!("k{}", symbol.0), &arguments, result)?;
        self.symbols.insert(symbol, mapped);
        Ok(mapped)
    }

    /// The atom of a closed quantifier, negated for an existential.
    fn atom(&mut self, quantifier: &ClaimNode, meter: &mut Meter<'_>) -> Result<Term, Verdict> {
        if self.snapshot.config().logic.is_bit_vector() {
            let mut pending = vec![quantifier];
            while let Some(node) = pending.pop() {
                meter.charge(1)?;
                match node {
                    ClaimNode::Fresh {
                        symbol, arguments, ..
                    } => {
                        if !arguments.is_empty()
                            || self
                                .fresh
                                .entry(*symbol)
                                .is_none_or(|entry| !entry.live || !entry.arguments.is_empty())
                        {
                            return Err(Verdict::Refused(Refusal::IllFormedFact));
                        }
                    }
                    ClaimNode::Ground { arguments, .. } => pending.extend(arguments.iter()),
                    ClaimNode::Forall { body, .. } | ClaimNode::Exists { body, .. } => {
                        pending.push(body)
                    }
                    ClaimNode::Bound { .. } => {}
                }
            }
        }
        let (negated, key) = canonical(quantifier, self.snapshot.bool_sort(), meter)?;
        let atom = match self.atoms.get(&key) {
            Some(&atom) => atom,
            None => {
                let bool_sort = self.snapshot.bool_sort();
                let name = format!("q{}", self.atoms.len());
                let declaration = self.declare(name, &[], bool_sort)?;
                let atom = self
                    .session
                    .apply(declaration, &[])
                    .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
                self.atoms.insert(key, atom);
                atom
            }
        };
        if negated {
            self.session
                .construct(Operator::Not, &[atom])
                .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))
        } else {
            Ok(atom)
        }
    }

    /// A closed fact as a term of the private session, every maximal
    /// quantifier an atom.
    fn term(&mut self, fact: &ClaimNode, meter: &mut Meter<'_>) -> Result<Term, Verdict> {
        let mut tasks = vec![Task::Visit(fact)];
        let mut values: Vec<Term> = Vec::new();
        while let Some(task) = tasks.pop() {
            meter.charge(1)?;
            match task {
                Task::Visit(node) => match node {
                    ClaimNode::Forall { .. } | ClaimNode::Exists { .. } => {
                        let atom = self.atom(node, meter)?;
                        values.push(atom);
                    }
                    ClaimNode::Ground { arguments, .. } | ClaimNode::Fresh { arguments, .. } => {
                        tasks.push(Task::Build(node));
                        tasks.extend(arguments.iter().rev().map(Task::Visit));
                    }
                    ClaimNode::Bound { .. } => {
                        return Err(Verdict::Refused(Refusal::IllFormedFact));
                    }
                },
                Task::Build(node) => {
                    let (count, built) = match node {
                        ClaimNode::Ground {
                            operator,
                            arguments,
                            ..
                        } => (arguments.len(), Some(*operator)),
                        ClaimNode::Fresh { arguments, .. } => (arguments.len(), None),
                        _ => return Err(Verdict::Refused(Refusal::IllFormedFact)),
                    };
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or(Verdict::Refused(Refusal::IllFormedFact))?;
                    let arguments = values.split_off(start);
                    let term = match (built, node) {
                        (Some(Operator::Apply(declaration)), _) => {
                            let mapped = self.declaration(declaration)?;
                            self.session.apply(mapped, &arguments)
                        }
                        (Some(Operator::BitVector(operation)), _) => self
                            .session
                            .copy_bit_vector_operation(self.snapshot, operation, &arguments),
                        (Some(operator), _) => self.session.construct(operator, &arguments),
                        (None, ClaimNode::Fresh { symbol, .. }) => {
                            let mapped = self.symbol(*symbol)?;
                            self.session.apply(mapped, &arguments)
                        }
                        _ => return Err(Verdict::Refused(Refusal::IllFormedFact)),
                    }
                    .map_err(|_| Verdict::Refused(Refusal::IllFormedFact))?;
                    values.push(term);
                }
            }
        }
        values.pop().ok_or(Verdict::Refused(Refusal::IllFormedFact))
    }
}

/// The canonical structure of a closed quantifier: whether it is the
/// negation of its universal, and that universal's tokens. Inside, every
/// existential `exists xs. F` is `not forall xs. G`, with `G` the negation of
/// `F` without a double negation.
pub(super) fn canonical(
    quantifier: &ClaimNode,
    bool_sort: Sort,
    meter: &mut Meter<'_>,
) -> Result<(bool, Vec<Token>), Verdict> {
    let mut tokens = Vec::new();
    let (negated, binders, body) = match quantifier {
        ClaimNode::Forall { binders, body } => (false, binders, &**body),
        ClaimNode::Exists { binders, body } => (true, binders, &**body),
        _ => return Err(Verdict::Refused(Refusal::IllFormedFact)),
    };
    tokens.push(Token::Forall(binders.clone()));
    // Each pending node with whether it stands negated.
    let mut stack: Vec<(&ClaimNode, bool)> = vec![(body, negated)];
    while let Some((node, negate)) = stack.pop() {
        meter.charge(1)?;
        match (node, negate) {
            (
                ClaimNode::Ground {
                    operator: Operator::Not,
                    arguments,
                    ..
                },
                true,
            ) if arguments.len() == 1 => stack.push((&arguments[0], false)),
            (node, true) => {
                tokens.push(Token::Ground(Operator::Not, bool_sort, 1));
                stack.push((node, false));
            }
            (
                ClaimNode::Ground {
                    operator,
                    sort,
                    arguments,
                },
                false,
            ) => {
                tokens.push(Token::Ground(*operator, *sort, arguments.len()));
                stack.extend(arguments.iter().rev().map(|argument| (argument, false)));
            }
            (ClaimNode::Bound { index, sort }, false) => tokens.push(Token::Bound(*index, *sort)),
            (
                ClaimNode::Fresh {
                    symbol,
                    sort,
                    arguments,
                },
                false,
            ) => {
                tokens.push(Token::Fresh(*symbol, *sort, arguments.len()));
                stack.extend(arguments.iter().rev().map(|argument| (argument, false)));
            }
            (ClaimNode::Forall { binders, body }, false) => {
                tokens.push(Token::Forall(binders.clone()));
                stack.push((body, false));
            }
            (ClaimNode::Exists { binders, body }, false) => {
                tokens.push(Token::Ground(Operator::Not, bool_sort, 1));
                tokens.push(Token::Forall(binders.clone()));
                stack.push((body, true));
            }
        }
    }
    Ok((negated, tokens))
}

/// The translation of a sampled instance fact to a term of the private ground
/// session; same session, same maps, shares the parent's checked boundary.
#[path = "quantified_sampled.rs"]
mod sampled;

#[cfg(test)]
#[path = "quantified_bv_receipt_tests.rs"]
mod bv_tests;

#[cfg(test)]
#[path = "quantified_ground_capture_tests.rs"]
mod ground_capture_tests;
