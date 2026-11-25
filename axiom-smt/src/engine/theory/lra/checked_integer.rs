use super::*;
use crate::certify::real_arithmetic::{IntegerAtomRecord, IntegerRounding};
use crate::engine::theory::lia::IntegerAtom;
use crate::exact::ExactInteger;

fn rounding(
    plugin: &LraPlugin,
    kind: AtomKind,
    control: &crate::check_control::CheckControl,
) -> Result<IntegerRounding, crate::check_control::StopReason> {
    let mut work = crate::engine::theory::lia::WorkPoll::new(control)?;
    let (left, relation, right) = comparison(&plugin.input, kind).unwrap();
    let normalized = normalize(
        &left,
        relation,
        &right,
        plugin.solver.table().problem_variables(),
    )
    .unwrap();
    if normalized.terms.is_empty() {
        return Ok(IntegerRounding {
            scale: ExactInteger::from(1),
            gcd: ExactInteger::from(1),
        });
    }
    let mut scale = ExactInteger::from(1);
    for denominator in normalized
        .terms
        .iter()
        .map(|(_, coefficient)| coefficient.denominator())
        .chain(std::iter::once(normalized.value.denominator()))
    {
        work.tick()?;
        scale = scale
            .div_exact(&scale.gcd(&denominator))
            .unwrap()
            .mul(&denominator);
    }
    let factor = ExactRational::from_integer(scale.clone());
    let mut gcd = ExactInteger::from(0);
    for (_, coefficient) in &normalized.terms {
        work.tick()?;
        gcd = gcd.gcd(&coefficient.mul(&factor).numerator());
    }
    control.poll()?;
    Ok(IntegerRounding { scale, gcd })
}

fn record(
    atom: IntegerAtom,
    source: RealSource,
    literal: SatLiteral,
    rounding: Option<IntegerRounding>,
) -> IntegerAtomRecord {
    let (terms, value, comparison) = match atom {
        IntegerAtom::Atom {
            terms,
            value,
            relation,
        } => (terms, value, relation),
        IntegerAtom::True => (Vec::new(), rational(1), Relation::LessEqual),
        IntegerAtom::False => (Vec::new(), rational(1), Relation::GreaterEqual),
        IntegerAtom::Mixed => unreachable!(),
    };
    IntegerAtomRecord {
        source,
        literal,
        rounding,
        terms: terms.into_boxed_slice(),
        value,
        relation: relation(comparison),
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static SCANNED_INTEGER_LOOKUP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl Certificates {
    pub(super) fn integer_atom_kind(&self, input: &Input, atom: AtomId) -> AtomKind {
        #[cfg(test)]
        if SCANNED_INTEGER_LOOKUP.with(std::cell::Cell::get) {
            return input
                .atoms
                .iter()
                .chain(&input.fresh)
                .find_map(|&(id, kind)| (id == atom).then_some(kind))
                .unwrap();
        }
        let position = self.positions[&atom];
        if position < input.atoms.len() {
            input.atoms[position].1
        } else {
            input.fresh[position - input.atoms.len()].1
        }
    }

    pub(super) fn queue_integer_original(
        &mut self,
        plugin: &LraPlugin,
        atom: AtomId,
        source: RealSource,
        literal: SatLiteral,
    ) -> Result<bool, crate::check_control::StopReason> {
        if !plugin.integer_mode {
            return Ok(false);
        }
        let kind = self.integer_atom_kind(&plugin.input, atom);
        let (left, relation, right) = comparison(&plugin.input, kind).unwrap();
        let normalized = crate::engine::theory::lia::normalize_all_integer_atom_controlled(
            &left,
            relation,
            &right,
            plugin.solver.table().problem_variables(),
            &plugin.input.integer_vars,
            &self.control,
        )?;
        if matches!(normalized, IntegerAtom::Mixed) {
            return Ok(false);
        }
        let record = record(
            normalized,
            source,
            literal,
            Some(rounding(plugin, kind, &self.control)?),
        );
        self.pending.borrow_mut().integers.push(record);
        Ok(true)
    }

    pub(super) fn queue_integer_synthetic(&mut self, plugin: &LraPlugin, atom: u32) {
        let source = RealSource::IntegerSynthetic(atom);
        let local = [Literal(atom * 2), Literal(atom * 2 + 1)]
            .into_iter()
            .find(|literal| {
                matches!(
                    plugin.integer_records.get(&literal.0),
                    Some(IntegerAtom::Atom {
                        relation: Relation::LessEqual | Relation::GreaterEqual | Relation::Equal,
                        ..
                    })
                )
            })
            .expect("a synthetic integer bound has a recorded non-strict shape");
        let normalized = plugin.integer_records[&local.0].clone();
        self.primary.insert(atom, source);
        self.pending.borrow_mut().integers.push(record(
            normalized,
            source,
            plugin.physical(local).into(),
            None,
        ));
    }

    pub(in crate::engine::theory::lra) fn integer_split(
        &mut self,
        plugin: &LraPlugin,
        local: &[Literal],
        physical: &[Lit],
    ) -> Result<(), crate::check_control::StopReason> {
        if let Some(recovery) = self.recovery.as_mut() {
            recovery.pending = Some((local.to_vec(), physical.to_vec()));
        }
        self.synchronize(plugin)?;
        let sources = local
            .iter()
            .map(|literal| self.primary[&literal.atom()])
            .collect();
        let literals = physical.iter().copied().map(Into::into).collect();
        self.records
            .push(crate::engine::theory::TheoryWitnessRecord {
                owner: plugin.id,
                explanation: None,
                emitted_clause: physical.to_vec(),
                clause: physical.to_vec(),
                permutation: (0..physical.len()).collect(),
                evidence: crate::engine::theory::TheoryWitnessEvidence::Arithmetic(Box::new(
                    RealArithmeticEvidence::Split {
                        clause: clause(physical),
                        sources,
                        literals,
                    },
                )),
            });
        if let Some(recovery) = self.recovery.as_mut() {
            recovery.pending = None;
        }
        Ok(())
    }
}
