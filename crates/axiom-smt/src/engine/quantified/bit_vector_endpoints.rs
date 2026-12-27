use super::*;

impl Instances {
    // Pair the endpoints of two half-open unsigned ranges. A comparison
    // on the combined result may also split either range in its interior.
    // These are just candidate points: the whole body is instantiated.
    pub(in super::super) fn range_pairs(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        for target in 0..lowering.atoms.len() {
            let atom = &lowering.atoms[target];
            let &[sort, other] = atom.binders.as_ref() else {
                continue;
            };
            let Some(width) = snapshot.bit_vector_width(sort) else {
                continue;
            };
            if other != sort || width > 128 {
                continue;
            }
            let mut low = [None; 2];
            let mut high = [None; 2];
            let mut cut = None;
            let mut pending = Vec::new();
            reserve(&mut pending, 1, control)?;
            pending.push(&atom.body);
            while let Some(node) = pending.pop() {
                if !self.visit(control)? {
                    return Ok(());
                }
                let Formula::Ground {
                    operator,
                    arguments,
                    ..
                } = node
                else {
                    continue;
                };
                reserve(&mut pending, arguments.len(), control)?;
                pending.extend(arguments.iter());
                let (Operator::BitVector(op), [a, b]) = (operator, arguments.as_ref()) else {
                    continue;
                };
                let (operand, edge, upper) =
                    match snapshot.bit_vector_descriptor(*op).and_then(|d| d.operator) {
                        Some(O::Ult) => (a, b, true),
                        Some(O::Ugt) => (b, a, true),
                        Some(O::Uge) => (a, b, false),
                        Some(O::Ule) => (b, a, false),
                        _ => continue,
                    };
                if formula_sort(edge) != Some(sort) || !self.closed(edge, control)? {
                    continue;
                }
                match operand {
                    Formula::Bound { index, .. } if *index < 2 => {
                        let bounds = if upper { &mut high } else { &mut low };
                        bounds[1 - *index as usize] = Some(edge);
                    }
                    Formula::Ground { .. } if upper && !self.closed(operand, control)? => {
                        cut = Some(edge);
                    }
                    _ => {}
                }
            }
            let ([Some(x), Some(y)], [Some(u), Some(v)], Some(cut)) = (low, high, cut) else {
                continue;
            };
            if !self.captured {
                self.capture(snapshot, lowering, control)?;
            }
            let one = Self::number(snapshot, sort, Integer::from(1))?;
            let (Some(a), Some(b)) = (
                self.subtract(snapshot, sort, u, &one, control)?,
                self.subtract(snapshot, sort, v, &one, control)?,
            ) else {
                continue;
            };
            let z = Self::number(snapshot, sort, Integer::new())?;
            let m = Self::number(snapshot, sort, (Integer::from(1) << width) - 1)?;
            let mut pairs = Vec::new();
            let points = [
                (x, y),
                (&a, &b),
                (x, cut),
                (cut, y),
                (&z, &z),
                (x, &z),
                (&z, y),
                (cut, &z),
                (&z, cut),
                (&m, &m),
                (&a, &m),
                (&m, &b),
            ];
            reserve(&mut pairs, points.len(), control)?;
            for (left, right) in points {
                pairs.push([left.copy_with(control)?, right.copy_with(control)?]);
            }
            for tuple in pairs {
                lowering.instantiate_with(AtomId(target as u32), &tuple, budget, control)?;
            }
            break;
        }
        Ok(())
    }
}
