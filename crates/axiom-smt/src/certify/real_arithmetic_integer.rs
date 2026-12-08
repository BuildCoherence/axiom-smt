use rug::Integer;

use crate::exact::ExactInteger;

use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IntegerRounding {
    pub(crate) scale: ExactInteger,
    pub(crate) gcd: ExactInteger,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IntegerAtomRecord {
    pub(crate) source: RealSource,
    pub(crate) literal: SatLiteral,
    pub(crate) rounding: Option<IntegerRounding>,
    pub(crate) terms: Box<[(u32, ExactRational)]>,
    pub(crate) value: ExactRational,
    pub(crate) relation: RealRelation,
}

fn rational(value: Integer) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from_rug(value))
}

fn constant(truth: bool) -> Canonical {
    Canonical {
        terms: Box::new([]),
        value: rational(Integer::from(1)),
        relation: if truth {
            RealRelation::LessEqual
        } else {
            RealRelation::GreaterEqual
        },
    }
}

fn round(mut shape: Canonical) -> Canonical {
    let value = shape.value.to_rug();
    let floor = value.clone().floor().numer().clone();
    let ceil = value.ceil().numer().clone();
    let (relation, value) = match shape.relation {
        RealRelation::LessEqual => (RealRelation::LessEqual, floor),
        RealRelation::Less => (RealRelation::LessEqual, ceil - 1),
        RealRelation::GreaterEqual => (RealRelation::GreaterEqual, ceil),
        RealRelation::Greater => (RealRelation::GreaterEqual, floor + 1),
        RealRelation::Equal | RealRelation::Distinct => {
            if shape.value.denominator() != ExactInteger::from(1) {
                return constant(shape.relation == RealRelation::Distinct);
            }
            (shape.relation, floor)
        }
    };
    shape.relation = relation;
    shape.value = rational(value);
    shape
}

pub(super) fn table_canonical(shape: &Canonical) -> Canonical {
    let Some((_, divisor)) = shape.terms.first() else {
        return shape.clone();
    };
    Canonical {
        terms: shape
            .terms
            .iter()
            .map(|(variable, coefficient)| {
                (
                    *variable,
                    ExactRational::from_rug(coefficient.to_rug() / divisor.to_rug()),
                )
            })
            .collect(),
        value: ExactRational::from_rug(shape.value.to_rug() / divisor.to_rug()),
        relation: shape.relation,
    }
}

impl RealArithmeticContext {
    pub(crate) fn rebind_control(&mut self, control: Rc<CheckControl>) {
        self.control = control;
    }

    pub(super) fn atom_canonical(
        &self,
        source: RealSource,
        literal: SatLiteral,
    ) -> Result<Canonical, RealArithmeticRefusal> {
        if let Some((_, shape)) = self
            .integer_entries(source)
            .iter()
            .find(|(bound, _)| *bound == literal)
        {
            Ok(table_canonical(shape))
        } else {
            self.source_canonical(source)
        }
    }

    pub(crate) fn enable_integer_mode(
        &mut self,
        variables: BTreeSet<u32>,
    ) -> Result<(), RealArithmeticRefusal> {
        if !self.bindings.is_empty()
            || variables
                .iter()
                .any(|&variable| variable >= self.problem_variables)
        {
            return Err(RealArithmeticRefusal::IntegerVariable);
        }
        self.integer_variables = variables;
        Ok(())
    }

    fn integer_source(
        &self,
        source: RealSource,
        proof: &IntegerRounding,
    ) -> Result<Canonical, RealArithmeticRefusal> {
        let original = self.source_canonical(source)?;
        if original.terms.is_empty() {
            if proof.scale != ExactInteger::from(1) || proof.gcd != ExactInteger::from(1) {
                return Err(RealArithmeticRefusal::IntegerRounding);
            }
            let value = RealRational::from_parts(
                original.value.numerator().to_rug(),
                original.value.denominator().to_rug(),
            );
            return Ok(constant(original.relation.holds(&zero(), &value)));
        }
        let mut scale = Integer::from(1);
        for denominator in original
            .terms
            .iter()
            .map(|(_, coefficient)| coefficient.denominator())
            .chain(std::iter::once(original.value.denominator()))
        {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            scale = scale.lcm(&denominator.to_rug());
        }
        if proof.scale.to_rug() != scale {
            return Err(RealArithmeticRefusal::IntegerRounding);
        }
        let mut coefficients = Vec::with_capacity(original.terms.len());
        let mut gcd = Integer::from(0);
        for (variable, coefficient) in &original.terms {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            if !self.integer_variables.contains(variable) {
                return Err(RealArithmeticRefusal::IntegerVariable);
            }
            let scaled = coefficient.to_rug() * &scale;
            if scaled.denom() != &Integer::from(1) {
                return Err(RealArithmeticRefusal::IntegerRounding);
            }
            let coefficient = scaled.numer().clone();
            gcd = gcd.gcd(&coefficient);
            coefficients.push((*variable, coefficient));
        }
        if proof.gcd.to_rug() != gcd || gcd <= 0 {
            return Err(RealArithmeticRefusal::IntegerRounding);
        }
        let terms = coefficients
            .into_iter()
            .map(|(variable, coefficient)| (variable, rational(coefficient / &gcd)))
            .collect();
        let value = ExactRational::from_rug(original.value.to_rug() * &scale / &gcd);
        Ok(round(Canonical {
            terms,
            value,
            relation: original.relation,
        }))
    }

    fn synthetic_integer(
        &self,
        record: &IntegerAtomRecord,
    ) -> Result<Canonical, RealArithmeticRefusal> {
        if record.rounding.is_some()
            || record.terms.is_empty()
            || !matches!(
                record.relation,
                RealRelation::LessEqual | RealRelation::GreaterEqual | RealRelation::Equal
            )
            || record.value.denominator() != ExactInteger::from(1)
        {
            return Err(RealArithmeticRefusal::IntegerAtomMismatch);
        }
        let mut previous = None;
        let mut gcd = Integer::from(0);
        for (variable, coefficient) in &record.terms {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            if !self.integer_variables.contains(variable) {
                return Err(RealArithmeticRefusal::IntegerVariable);
            }
            if coefficient.denominator() != ExactInteger::from(1)
                || coefficient.numerator().is_zero()
                || previous.is_some_and(|held| held >= *variable)
            {
                return Err(RealArithmeticRefusal::IntegerAtomMismatch);
            }
            previous = Some(*variable);
            gcd = gcd.gcd(&coefficient.numerator().to_rug());
        }
        if record.terms[0].1.numerator().is_negative() || gcd != 1 {
            return Err(RealArithmeticRefusal::IntegerAtomMismatch);
        }
        Ok(Canonical {
            terms: record.terms.clone(),
            value: record.value.clone(),
            relation: record.relation,
        })
    }

    pub(crate) fn bind_integer_atom(
        &mut self,
        record: &IntegerAtomRecord,
    ) -> Result<(), RealArithmeticRefusal> {
        self.control
            .poll()
            .map_err(RealArithmeticRefusal::Stopped)?;
        let expected = if matches!(record.source, RealSource::IntegerSynthetic(_)) {
            self.synthetic_integer(record)?
        } else {
            let proof = record
                .rounding
                .as_ref()
                .ok_or(RealArithmeticRefusal::IntegerRounding)?;
            self.integer_source(record.source, proof)?
        };
        if record.terms != expected.terms
            || record.value != expected.value
            || record.relation != expected.relation
        {
            return Err(RealArithmeticRefusal::IntegerAtomMismatch);
        }
        if self
            .integer_entries(record.source)
            .iter()
            .any(|(literal, shape)| *literal != record.literal || *shape != expected)
        {
            return Err(RealArithmeticRefusal::SourceBindingMismatch);
        }
        self.bind_canonical(record.source, record.literal, table_canonical(&expected))?;
        if !self
            .integer_entries(record.source)
            .iter()
            .any(|(literal, _)| *literal == record.literal)
        {
            self.integer_bindings
                .entry(record.source)
                .or_default()
                .push((record.literal, expected));
        }
        Ok(())
    }

    /// The integer bindings of `source`, in binding order; the read counter
    /// records how many entries each lookup reads.
    pub(super) fn integer_entries(&self, source: RealSource) -> &[(SatLiteral, Canonical)] {
        let entries = self
            .integer_bindings
            .get(&source)
            .map_or(&[][..], Vec::as_slice);
        self.integer_reads
            .set(self.integer_reads.get() + entries.len());
        entries
    }

    pub(super) fn integer_shape(
        &self,
        source: RealSource,
        literal: SatLiteral,
    ) -> Result<Canonical, RealArithmeticRefusal> {
        let (original, shape) = self
            .integer_entries(source)
            .iter()
            .find(|(bound, _)| bound.variable == literal.variable)
            .ok_or(RealArithmeticRefusal::SourceBindingMismatch)?;
        Ok(if original.positive == literal.positive {
            shape.clone()
        } else {
            round(shape.complement())
        })
    }

    pub(super) fn check_integer_split(
        &self,
        sources: &[RealSource],
        literals: &[SatLiteral],
    ) -> Result<(), RealArithmeticRefusal> {
        if sources.len() != literals.len() || !(2..=3).contains(&sources.len()) {
            return Err(RealArithmeticRefusal::SplitMismatch);
        }
        let upper = self.integer_shape(sources[0], literals[0])?;
        let lower = self.integer_shape(sources[1], literals[1])?;
        if upper.relation != RealRelation::LessEqual
            || lower.relation != RealRelation::GreaterEqual
            || upper.terms.is_empty()
            || upper.terms != lower.terms
        {
            return Err(RealArithmeticRefusal::SplitMismatch);
        }
        let gap = if sources.len() == 2 { 1 } else { 2 };
        if lower.value != upper.value.add(&rational(Integer::from(gap))) {
            return Err(RealArithmeticRefusal::SplitMismatch);
        }
        if sources.len() == 3 {
            let equal = self.integer_shape(sources[2], literals[2])?;
            if equal.relation != RealRelation::Equal
                || equal.terms != upper.terms
                || equal.value != upper.value.add(&rational(Integer::from(1)))
            {
                return Err(RealArithmeticRefusal::SplitMismatch);
            }
        }
        Ok(())
    }

    pub(super) fn integer_split(&self, sources: &[RealSource], literals: &[SatLiteral]) -> bool {
        sources.iter().zip(literals).any(|(source, literal)| {
            self.integer_entries(*source)
                .iter()
                .any(|(bound, _)| bound.variable == literal.variable)
        })
    }
}

#[cfg(test)]
#[path = "real_arithmetic_integer_tests.rs"]
mod tests;
