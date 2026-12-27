use super::*;

const BOUND_REFINEMENTS: u32 = 8;

pub(in super::super) fn comparisons(
    nodes: &[RealNode],
    clauses: &[usize],
    comparisons: &[(usize, Vec<Polynomial>)],
    control: &CheckControl,
) -> Option<Vec<(K, Polynomial)>> {
    let comparisons: BTreeMap<_, _> = comparisons.iter().map(|(id, p)| (*id, p)).collect();
    let mut selected = Vec::new();
    for &id in clauses {
        control.poll().ok()?;
        let node = &nodes[id];
        let (id, negated) = if node.kind == K::Not && node.args.len() == 1 {
            (node.args[0] as usize, true)
        } else {
            (id, false)
        };
        let kind = match (nodes[id].kind, negated) {
            (K::LessThan, true) => K::GreaterEqual,
            (K::LessEqual, true) => K::GreaterThan,
            (K::GreaterThan, true) => K::LessEqual,
            (K::GreaterEqual, true) => K::LessThan,
            (kind, false)
                if matches!(
                    kind,
                    K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual | K::Equal
                ) =>
            {
                kind
            }
            _ => continue,
        };
        let Some(p) = comparisons.get(&id) else {
            continue;
        };
        if nodes[id].args.len() == 2 && p.len() == 1 {
            selected.push((kind, p[0].clone()));
        }
    }
    Some(selected)
}

#[derive(Default)]
pub(super) struct Range {
    low: Option<(Rational, bool)>,
    high: Option<(Rational, bool)>,
}

impl Range {
    pub(super) fn contains(&self, point: &Rational) -> bool {
        self.low
            .as_ref()
            .is_none_or(|(low, open)| point > low || (!open && point == low))
            && self
                .high
                .as_ref()
                .is_none_or(|(high, open)| point < high || (!open && point == high))
    }

    pub(super) fn seed(&self, preferred: Rational) -> Option<Rational> {
        let inside = self.low.as_ref().is_none_or(|(low, _)| preferred > *low)
            && self.high.as_ref().is_none_or(|(high, _)| preferred < *high);
        if inside {
            return Some(preferred);
        }
        let point = match (&self.low, &self.high) {
            (Some((low, _)), Some((high, _))) => Rational::from(low + high) / 2,
            (Some((low, _)), None) => Rational::from(low + 1),
            (None, Some((high, _))) => Rational::from(high - 1),
            (None, None) => preferred,
        };
        self.contains(&point).then_some(point)
    }

    pub(super) fn points(&self) -> Vec<Rational> {
        let mut points = Vec::new();
        if let Some((low, false)) = &self.low {
            points.push(low.clone());
        }
        if let Some((high, false)) = &self.high {
            points.push(high.clone());
        }
        if let Some(point) = self.seed(Rational::new()) {
            points.push(point);
        }
        if let (Some((low, _)), Some((high, _))) = (&self.low, &self.high) {
            points.push(Rational::from(low + high) / 2);
        }
        points
    }

    pub(super) fn refinements(&self) -> Vec<Rational> {
        let mut points = Vec::new();
        for depth in 0..=BOUND_REFINEMENTS {
            let step = Rational::from((1, 1u32 << depth));
            for (end, direction) in [(&self.low, 1), (&self.high, -1)] {
                if let Some((point, _)) = end {
                    points.push(point.clone() + Rational::from(&step * direction));
                    points.push(point.clone() + Rational::from((1u32 << depth) as i32 * direction));
                }
            }
            if let (Some((low, _)), Some((high, _))) = (&self.low, &self.high) {
                let offset = Rational::from(high - low) * &step;
                points.push(low.clone() + &offset);
                points.push(high.clone() - offset);
            }
        }
        points
    }
}

pub(super) fn range(
    space: &Space<'_>,
    symbol: usize,
    assigned: &[Rational],
    control: &CheckControl,
) -> Option<Range> {
    let mut range = Range::default();
    for (kind, p) in space.bounds.as_ref()? {
        control.poll().ok()?;
        if !p.contains(symbol as u32) {
            continue;
        }
        // A later coordinate has no value yet; its constraints cannot narrow this prefix.
        if p.degrees()
            .keys()
            .any(|&other| other as usize != symbol && other as usize >= assigned.len())
        {
            continue;
        }
        let Some(p) = univariate(p, symbol as u32, assigned, space.bits, control) else {
            continue;
        };
        if p.len() != 2 {
            continue;
        }
        let root = -Rational::from(&p[0] / &p[1]);
        let open = matches!(kind, K::LessThan | K::GreaterThan);
        let is_lower = matches!(kind, K::GreaterThan | K::GreaterEqual) == (p[1] > 0);
        for (slot, lower) in [(&mut range.low, true), (&mut range.high, false)] {
            if *kind != K::Equal && lower != is_lower {
                continue;
            }
            let tighter = slot.as_ref().is_none_or(|(old, old_open)| {
                if root == *old {
                    open && !old_open
                } else if lower {
                    root > *old
                } else {
                    root < *old
                }
            });
            if tighter {
                *slot = Some((root.clone(), open));
            }
        }
    }
    range.seed(Rational::new())?;
    Some(range)
}
