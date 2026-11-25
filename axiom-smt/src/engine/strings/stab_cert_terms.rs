//! Independent interpretation of certificate syntax and original regexes.

use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError};
use crate::regular_language::{NfaSource, NfaStateId, MAX_STRING_CODE_POINT};

use super::stab_cert::{Error, Failure};
use super::stab_cert_format::{Certificate, Term};
use super::RegExpr;

pub(super) type Id = usize;
pub(super) const ZERO: Id = 0;
pub(super) const ONE: Id = 1;
pub(super) const TOP: Id = 2;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Expr {
    Zero,
    One,
    Top,
    Char(u32, u32),
    Or(Vec<Id>),
    And(Vec<Id>),
    Seq(Vec<Id>),
    Not(Id),
    Many(Id),
    Count(Id, u32, u32),
}

/// Only exhausted work credit may be supplied by the other meter.
pub(super) fn combine_work(
    baseline: Result<(), NfaError>,
    funded: Result<(), NfaError>,
) -> Result<(), NfaError> {
    use crate::engine::nfa::{NfaBound, NfaOperation};
    match (baseline, funded) {
        (
            Err(NfaError::Incomplete {
                operation: NfaOperation::Build,
                bound: NfaBound::Work,
            }),
            other,
        )
        | (
            other,
            Err(NfaError::Incomplete {
                operation: NfaOperation::Build,
                bound: NfaBound::Work,
            }),
        ) => other,
        (baseline, funded) => baseline.and(funded),
    }
}

pub(super) struct Theory<'a> {
    pub(super) nodes: Vec<Expr>,
    pub(super) epsilon: Vec<bool>,
    pub(super) derivatives: FxHashMap<(Id, u32), Vec<Id>>,
    index: FxHashMap<Expr, Id>,
    builder: NfaBuilder,
    work_meter: NfaBuilder,
    funded_work: Option<NfaBuilder>,
    control: &'a CheckControl,
    pub(super) work: u64,
}

impl<'a> Theory<'a> {
    pub(super) fn new(budget: NfaBudget, control: &'a CheckControl) -> Result<Self, Error> {
        Self::with_allowance(budget, control, None)
    }

    /// Allocation caps remain caller supplied; a separate meter limits certificate-only work.
    pub(super) fn with_allowance(
        budget: NfaBudget,
        control: &'a CheckControl,
        allowance: Option<u64>,
    ) -> Result<Self, Error> {
        control.poll().map_err(NfaError::Stopped)?;
        let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
        builder.add_state()?;
        let mut work_meter = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
        work_meter.add_state()?;
        let funded_work = allowance
            .filter(|&work| work > 0)
            .map(|work| {
                let mut meter =
                    NfaBuilder::with_budget(NfaBudget::new(1, 0, work), NfaSource::Mathematical);
                meter.add_state()?;
                Ok::<_, NfaError>(meter)
            })
            .transpose()?;
        let nodes = vec![Expr::Zero, Expr::One, Expr::Top];
        Ok(Self {
            index: nodes
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, n)| (n, i))
                .collect(),
            nodes,
            epsilon: vec![false, true, true],
            derivatives: FxHashMap::default(),
            builder,
            work_meter,
            funded_work,
            control,
            work: 1,
        })
    }

    pub(super) fn charge(&mut self, count: usize) -> Result<(), Error> {
        for _ in 0..count.max(1) {
            self.control.poll().map_err(NfaError::Stopped)?;
            self.debit()?;
            self.work += 1;
        }
        Ok(())
    }

    /// Both meters advance together, retaining the caller's existing work allowance as a floor.
    fn debit(&mut self) -> Result<(), Error> {
        let state = NfaStateId::from_index(0);
        let baseline = self.work_meter.set_start(state);
        match &mut self.funded_work {
            Some(meter) => combine_work(baseline, meter.set_start(state))?,
            None => baseline?,
        }
        Ok(())
    }

    /// Allocation work also debits the overhead meter without consuming another graph slot.
    fn allocation(&mut self) -> Result<(), Error> {
        self.control.poll().map_err(NfaError::Stopped)?;
        self.debit()?;
        self.work += 1;
        Ok(())
    }

    pub(super) fn member(&mut self) -> Result<(), Error> {
        self.charge(1)?;
        self.builder.add_state()?;
        self.allocation()?;
        Ok(())
    }

    pub(super) fn edge(&mut self) -> Result<(), Error> {
        self.charge(1)?;
        let state = NfaStateId::from_index(0);
        self.builder.add_epsilon(state, state)?;
        self.allocation()?;
        Ok(())
    }

    /// Local language identities are checked here, without producer normalization or caches.
    pub(super) fn make(&mut self, expr: Expr) -> Result<Id, Error> {
        self.charge(1)?;
        let kind = match &expr {
            Expr::Or(_) => 0,
            Expr::And(_) => 1,
            _ => 2,
        };
        let expr = match expr {
            Expr::Or(parts) | Expr::And(parts) | Expr::Seq(parts) => {
                let unit = if kind == 0 {
                    ZERO
                } else if kind == 1 {
                    TOP
                } else {
                    ONE
                };
                let zero = if kind == 0 { TOP } else { ZERO };
                let mut out = Vec::new();
                for part in parts {
                    self.charge(1)?;
                    if part == zero {
                        return Ok(zero);
                    }
                    if part == unit {
                        continue;
                    }
                    match (&self.nodes[part], kind) {
                        (Expr::Or(xs), 0) | (Expr::And(xs), 1) | (Expr::Seq(xs), 2) => {
                            let count = xs.len();
                            self.charge(count)?;
                            match &self.nodes[part] {
                                Expr::Or(xs) | Expr::And(xs) | Expr::Seq(xs) => out.extend(xs),
                                _ => unreachable!(),
                            }
                        }
                        _ => out.push(part),
                    }
                }
                if kind != 2 {
                    out.sort_unstable();
                    out.dedup();
                }
                if out.is_empty() {
                    return Ok(unit);
                }
                if out.len() == 1 {
                    return Ok(out[0]);
                }
                if kind == 0 {
                    Expr::Or(out)
                } else if kind == 1 {
                    Expr::And(out)
                } else {
                    Expr::Seq(out)
                }
            }
            Expr::Not(x) => match self.nodes[x] {
                Expr::Zero => return Ok(TOP),
                Expr::Top => return Ok(ZERO),
                Expr::Not(y) => return Ok(y),
                _ => Expr::Not(x),
            },
            Expr::Many(x) => match self.nodes[x] {
                Expr::Zero | Expr::One => return Ok(ONE),
                Expr::Top => return Ok(TOP),
                Expr::Many(_) => return Ok(x),
                _ => Expr::Many(x),
            },
            Expr::Count(x, lo, hi) => {
                if lo > hi {
                    return Ok(ZERO);
                }
                if hi == 0 || x == ONE {
                    return Ok(ONE);
                }
                if x == ZERO {
                    return Ok(if lo == 0 { ONE } else { ZERO });
                }
                Expr::Count(x, if self.epsilon[x] { 0 } else { lo }, hi)
            }
            Expr::Char(lo, hi) if lo > hi => return Ok(ZERO),
            other => other,
        };
        if let Some(&id) = self.index.get(&expr) {
            return Ok(id);
        }
        self.builder.add_state()?;
        self.allocation()?;
        let nullable = match &expr {
            Expr::Zero | Expr::Char(..) => false,
            Expr::One | Expr::Top | Expr::Many(_) => true,
            Expr::Or(xs) => xs.iter().any(|&x| self.epsilon[x]),
            Expr::And(xs) | Expr::Seq(xs) => xs.iter().all(|&x| self.epsilon[x]),
            Expr::Not(x) => !self.epsilon[*x],
            Expr::Count(x, lo, _) => *lo == 0 || self.epsilon[*x],
        };
        let id = self.nodes.len();
        self.index.insert(expr.clone(), id);
        self.nodes.push(expr);
        self.epsilon.push(nullable);
        Ok(id)
    }

    fn word(&mut self, word: &[crate::regular_language::CodePoint]) -> Result<Id, Error> {
        let mut parts = Vec::new();
        for point in word {
            self.charge(1)?;
            parts.push(self.make(Expr::Char(point.as_u32(), point.as_u32()))?);
        }
        self.make(Expr::Seq(parts))
    }

    /// Every payload reference must precede its user; offsets and guards are range checked.
    pub(super) fn payload(&mut self, cert: &Certificate) -> Result<Vec<Id>, Error> {
        let mut ids = Vec::new();
        for term in &cert.terms {
            self.charge(1)?;
            let get = |x: usize| ids.get(x).copied().ok_or(Error::Refused(Failure::Payload));
            let expr = match term {
                Term::Empty => Expr::Zero,
                Term::Epsilon => Expr::One,
                Term::All => Expr::Top,
                Term::Class(lo, hi) => {
                    if lo > hi || *hi > MAX_STRING_CODE_POINT {
                        return Err(Failure::Payload.into());
                    }
                    Expr::Char(*lo, *hi)
                }
                Term::Union(xs) | Term::Inter(xs) | Term::Concat(xs) => {
                    self.charge(xs.len())?;
                    let children = xs.iter().map(|&x| get(x)).collect::<Result<Vec<_>, _>>()?;
                    match term {
                        Term::Union(_) => Expr::Or(children),
                        Term::Inter(_) => Expr::And(children),
                        _ => Expr::Seq(children),
                    }
                }
                Term::Comp(x) => Expr::Not(get(*x)?),
                Term::Star(x) => Expr::Many(get(*x)?),
                Term::Repeat(x, lo, hi) => Expr::Count(get(*x)?, *lo, *hi),
                Term::Word(w, offset) => {
                    let word = cert
                        .words
                        .get(*w)
                        .and_then(|w| w.get(*offset..))
                        .filter(|w| !w.is_empty())
                        .ok_or(Error::Refused(Failure::Payload))?;
                    let id = self.word(word)?;
                    ids.push(id);
                    continue;
                }
                // Membership evidence has original regexes, never an unbound automaton.
                Term::State(..) => return Err(Failure::Payload.into()),
            };
            ids.push(self.make(expr)?);
        }
        Ok(ids)
    }

    /// Original syntax is lowered afresh; producer roots are only claims about these languages.
    pub(super) fn original(&mut self, root: &RegExpr) -> Result<Id, Error> {
        let mut stack = vec![(root, false)];
        let mut values = Vec::new();
        while let Some((expr, done)) = stack.pop() {
            self.charge(1)?;
            if !done {
                stack.push((expr, true));
                match expr {
                    RegExpr::Comp(x)
                    | RegExpr::Star(x)
                    | RegExpr::Plus(x)
                    | RegExpr::Opt(x)
                    | RegExpr::Pow { base: x, .. }
                    | RegExpr::Loop { base: x, .. } => stack.push((x, false)),
                    RegExpr::Union { e0, e1 }
                    | RegExpr::Inter { e0, e1 }
                    | RegExpr::Diff { e0, e1 }
                    | RegExpr::Concat { e0, e1 } => {
                        stack.push((e1, false));
                        stack.push((e0, false));
                    }
                    _ => {}
                }
                continue;
            }
            let id = match expr {
                RegExpr::None => ZERO,
                RegExpr::All => TOP,
                RegExpr::AllChar => self.make(Expr::Char(0, MAX_STRING_CODE_POINT))?,
                RegExpr::Range { lo, hi } => self.make(Expr::Char(lo.as_u32(), hi.as_u32()))?,
                RegExpr::ToRe { word } => self.word(word)?,
                RegExpr::Union { .. }
                | RegExpr::Inter { .. }
                | RegExpr::Diff { .. }
                | RegExpr::Concat { .. } => {
                    let right = values.pop().expect("original right child");
                    let left = values.pop().expect("original left child");
                    let expr = match expr {
                        RegExpr::Union { .. } => Expr::Or(vec![left, right]),
                        RegExpr::Inter { .. } => Expr::And(vec![left, right]),
                        RegExpr::Concat { .. } => Expr::Seq(vec![left, right]),
                        _ => {
                            let right = self.make(Expr::Not(right))?;
                            Expr::And(vec![left, right])
                        }
                    };
                    self.make(expr)?
                }
                _ => {
                    let child = values.pop().expect("original unary child");
                    let expr = match expr {
                        RegExpr::Comp(_) => Expr::Not(child),
                        RegExpr::Star(_) => Expr::Many(child),
                        RegExpr::Plus(_) => {
                            let tail = self.make(Expr::Many(child))?;
                            Expr::Seq(vec![child, tail])
                        }
                        RegExpr::Opt(_) => Expr::Or(vec![ONE, child]),
                        RegExpr::Pow { exponent, .. } => Expr::Count(child, *exponent, *exponent),
                        RegExpr::Loop { lower, upper, .. } => Expr::Count(child, *lower, *upper),
                        _ => unreachable!(),
                    };
                    self.make(expr)?
                }
            };
            values.push(id);
        }
        Ok(values[0])
    }
}
