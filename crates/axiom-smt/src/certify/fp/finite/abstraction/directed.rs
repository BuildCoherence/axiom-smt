//! Compare a directed binary32 sum to the matching binary64 computation.
//! A finite leaf is exactly representable in both formats. At each add,
//! rounding up in binary32 gives an upper bound representable in binary64.
//! Monotonicity of binary64 rounding preserves that bound. The dual argument
//! holds for rounding down. The tree shapes must agree up to commutation.
//! With at most five levels the wide sums cannot overflow. In the narrow
//! tree overflow to infinity is possible only in the chosen direction, so
//! no addition can encounter opposite infinities.

use super::*;
use crate::certify::fp::Float;

impl Projection<'_> {
    pub(super) fn remember_add(&mut self, args: &[Typed], result: &Typed) {
        let [mode, a, b] = args else { return };
        let Some(Value::Rounding(m)) = mode.value else {
            return;
        };
        let Sort::Float(f) = result.sort else { return };
        if matches!((f.exponent, f.precision, m), (8, 24, 2 | 3) | (11, 53, 0)) {
            if let Some(term) = result.term {
                self.additions.insert(term, (m, a.clone(), b.clone()));
            }
        }
    }

    fn match_sum(
        &self,
        wide: &Typed,
        narrow: &Typed,
        direction: u8,
        depth: u8,
        leaves: &mut Vec<Term>,
    ) -> Option<()> {
        let (Sort::Float(f), Sort::Float(g)) = (wide.sort, narrow.sort) else {
            return None;
        };
        if (f.exponent, f.precision, g.exponent, g.precision) != (11, 53, 8, 24) {
            return None;
        }
        if let Some(Origin::Promoted(source)) = self.origin((f, wide.term?)) {
            if source.sort == narrow.sort && source.term == narrow.term {
                leaves.push(narrow.term?);
                return Some(());
            }
        }
        if let (Some(Value::Float(_, x)), Some(Value::Float(_, y))) = (&wide.value, &narrow.value) {
            let value = Float {
                format: g,
                bits: *y,
            };
            return (!value.inf() && !value.nan() && value.convert(f, 0).ok()?.bits == *x)
                .then_some(());
        }
        let remaining = depth.checked_sub(1)?;
        let (0, a, b) = self.additions.get(&wide.term?)? else {
            return None;
        };
        let (m, x, y) = self.additions.get(&narrow.term?)?;
        if *m != direction {
            return None;
        }
        let start = leaves.len();
        for (l, r) in [(x, y), (y, x)] {
            if self.match_sum(a, l, direction, remaining, leaves).is_some()
                && self.match_sum(b, r, direction, remaining, leaves).is_some()
            {
                return Some(());
            }
            leaves.truncate(start);
        }
        None
    }

    // Prove lower <= upper under finite leaf guards. For a strict
    // comparison the caller asks for the negation of upper < lower.
    pub(super) fn directed_order(
        &mut self,
        f: Format,
        lower: &Typed,
        upper: &Typed,
        strict: bool,
        predicate: Term,
    ) -> Result<(), String> {
        if (f.exponent, f.precision) != (11, 53) || self.additions.is_empty() {
            return Ok(());
        }
        for (wide, promoted, direction) in [(lower, upper, 2), (upper, lower, 3)] {
            let Some(Origin::Promoted(narrow)) = self.origin((f, promoted.term()?)) else {
                continue;
            };
            let mut leaves = Vec::new();
            if self
                .match_sum(wide, &narrow, direction, 5, &mut leaves)
                .is_none()
            {
                continue;
            }
            let Sort::Float(g) = narrow.sort else {
                continue;
            };
            let mut guards = Vec::new();
            for leaf in leaves {
                let nan = self.classification(g, leaf, "fp.isNaN")?;
                let inf = self.classification(g, leaf, "fp.isInfinite")?;
                let exceptional = self.op(Op::Or, &[nan, inf])?;
                guards.push(self.op(Op::Not, &[exceptional])?);
            }
            let valid = self.and(&guards)?;
            for term in [lower.term()?, upper.term()?] {
                let nan = self.classification(f, term, "fp.isNaN")?;
                let ordered = self.op(Op::Not, &[nan])?;
                self.implies(valid, ordered)?;
            }
            let required = if strict {
                self.op(Op::Not, &[predicate])?
            } else {
                predicate
            };
            return self.implies(valid, required);
        }
        Ok(())
    }
}
