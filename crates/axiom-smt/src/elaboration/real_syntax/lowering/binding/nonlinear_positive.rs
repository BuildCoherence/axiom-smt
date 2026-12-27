//! A positivity certificate for an asserted sum of monomials equal to zero.
//! Only strict sign facts and equalities from the private source read count.
//! Each negative summand must have its own pair of positive summands.

use super::{CheckControl, Id, Node, RealSort, Source, K};
use std::collections::BTreeMap;

#[path = "nonlinear_reduction.rs"]
mod reduction;

type Powers = [u16; 16];

struct Term {
    coefficient: i64,
    powers: Powers,
}

fn term(nodes: &[Node], id: Id, control: &CheckControl) -> Option<Term> {
    let mut coefficient = 1i64;
    let mut powers = Powers::default();
    let mut stack = vec![id];
    while let Some(i) = stack.pop() {
        control.poll().ok()?;
        let node = nodes.get(i as usize)?;
        if node.sort != RealSort::Real {
            return None;
        }
        match (node.kind, node.args.as_slice()) {
            (K::Variable(x), []) => {
                let exponent = powers.get_mut(x as usize)?;
                *exponent = exponent.checked_add(1)?;
            }
            (K::RealNumeral, []) => {
                let (n, 1) = node.constant.as_ref()?.as_small()? else {
                    return None;
                };
                coefficient = coefficient.checked_mul(n)?;
            }
            (K::UnaryMinus, [child]) => {
                coefficient = coefficient.checked_neg()?;
                stack.push(*child);
            }
            (K::Mul, args) if (2..=256).contains(&args.len()) => stack.extend(args),
            _ => return None,
        }
    }
    Some(Term {
        coefficient,
        powers,
    })
}

fn known(powers: &Powers, positive: &[bool; 16]) -> bool {
    powers.iter().zip(positive).all(|(&n, &pos)| n == 0 || pos)
}

fn proves_positive(terms: &[Term], positive: &[bool; 16], control: &CheckControl) -> Option<()> {
    if !terms.iter().all(|t| known(&t.powers, positive)) {
        return None;
    }
    let proof = propose(terms, control)?;
    check(terms, &proof)
}

// A triple names occurrences, so even equal terms are separately accounted.
type Triple = [usize; 3];

fn propose(terms: &[Term], control: &CheckControl) -> Option<Vec<Triple>> {
    let mut available = BTreeMap::<Powers, usize>::new();
    for (i, t) in terms.iter().enumerate() {
        if t.coefficient > 0 {
            available.insert(t.powers, i);
        }
    }
    let mut triples = Vec::new();
    for (i, t) in terms.iter().enumerate().filter(|(_, t)| t.coefficient < 0) {
        let complement = |left: &Powers| {
            let mut right = Powers::default();
            for k in 0..right.len() {
                let sum = 2 * u32::from(t.powers[k]);
                right[k] = sum.checked_sub(u32::from(left[k]))?.try_into().ok()?;
            }
            available.get(&right).copied()
        };
        let mut pair = None;
        for (left, &j) in &available {
            control.poll().ok()?;
            let Some(k) = complement(left) else { continue };
            if j != k && covers(t, &terms[j], &terms[k]) {
                pair = Some((j, k));
                break;
            }
        }
        let (a, b) = pair?;
        available.remove(&terms[a].powers);
        available.remove(&terms[b].powers);
        triples.push([i, a, b]);
        if triples.len() > 128 {
            return None;
        }
    }
    Some(triples)
}

fn covers(t: &Term, a: &Term, b: &Term) -> bool {
    // Four times the product of positive i64 coefficients fits u128.
    t.coefficient < 0
        && a.coefficient > 0
        && b.coefficient > 0
        && 4 * (a.coefficient as u128) * (b.coefficient as u128)
            >= u128::from(t.coefficient.unsigned_abs()).pow(2)
}

// For strictly positive monomials A,B,M, the exponent identity gives
// A B = M². Then a A + b B >= 2 sqrt(a b) M >= |c| M.
// At least one unused positive summand must make the total strictly positive.
fn check(terms: &[Term], proof: &[Triple]) -> Option<()> {
    let mut spent = vec![false; terms.len()];
    for &[i, j, k] in proof {
        for id in [i, j, k] {
            if std::mem::replace(spent.get_mut(id)?, true) {
                return None;
            }
        }
        let (t, a, b) = (&terms[i], &terms[j], &terms[k]);
        if !covers(t, a, b) {
            return None;
        }
        for e in 0..t.powers.len() {
            if u32::from(a.powers[e]) + u32::from(b.powers[e]) != 2 * u32::from(t.powers[e]) {
                return None;
            }
        }
    }
    let mut strict = false;
    for (t, used) in terms.iter().zip(spent) {
        if !used {
            if t.coefficient < 0 {
                return None;
            }
            strict |= t.coefficient > 0;
        }
    }
    strict.then_some(())
}

impl Source {
    pub(in crate::elaboration::real_syntax) fn positive_contradiction(
        &self,
        control: &CheckControl,
    ) -> bool {
        let active = control.within_work(1_000_000);
        self.positive_sum_proof(&active).is_some() && active.poll().is_ok()
    }

    fn positive_sum_proof(&self, control: &CheckControl) -> Option<()> {
        let nodes = &self.canonical.items;
        let mut stack = self.roots.iter().map(|r| r.node).collect::<Vec<_>>();
        let mut seen = vec![false; nodes.len()];
        let mut positive = [false; 16];
        let mut target = None;
        let mut equations = Vec::new();
        while let Some(i) = stack.pop() {
            control.poll().ok()?;
            if std::mem::replace(&mut seen[i as usize], true) {
                continue;
            }
            let node = &nodes[i as usize];
            if node.kind == K::And {
                stack.extend(&node.args);
                continue;
            }
            let [a, b] = *node.args else { continue };
            let zero = |x: Id| {
                nodes[x as usize].kind == K::RealNumeral
                    && nodes[x as usize]
                        .constant
                        .as_ref()
                        .is_some_and(|v| v.is_zero())
            };
            let negated = match node.kind {
                K::LessThan if zero(b) => Some(a),
                K::GreaterThan if zero(a) => Some(b),
                _ => None,
            };
            if let Some(id) = negated {
                let neg = &nodes[id as usize];
                if let (K::UnaryMinus, [x], RealSort::Real) =
                    (neg.kind, neg.args.as_slice(), neg.sort)
                {
                    if let K::Variable(id) = nodes[*x as usize].kind {
                        *positive.get_mut(id as usize)? = true;
                    }
                }
                continue;
            }
            let other = match node.kind {
                K::LessThan | K::Equal if zero(a) => &nodes[b as usize],
                K::GreaterThan | K::Equal if zero(b) => &nodes[a as usize],
                _ => continue,
            };
            if other.sort != RealSort::Real {
                continue;
            }
            match (node.kind, other.kind) {
                (K::LessThan | K::GreaterThan, K::Variable(x)) => {
                    *positive.get_mut(x as usize)? = true
                }
                (K::Equal, K::Add) => {
                    if (4..=16384).contains(&other.args.len()) {
                        target = Some(other);
                    }
                    if other.args.len() <= 128 && equations.len() < 16 {
                        equations.push(other);
                    }
                }
                _ => {}
            }
        }
        if let Some(target) = target {
            if let Some(terms) = target
                .args
                .iter()
                .map(|&i| term(nodes, i, control))
                .collect::<Option<Vec<_>>>()
            {
                if proves_positive(&terms, &positive, control).is_some() {
                    return Some(());
                }
            }
        }
        reduction::refute(nodes, equations, &positive, control)
    }
}
