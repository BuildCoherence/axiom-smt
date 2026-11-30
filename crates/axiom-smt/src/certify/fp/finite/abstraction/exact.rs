use super::*;
use crate::engine::fp::blast::{Blast, Id};

impl Projection<'_> {
    pub(super) fn exact_arithmetic(
        &mut self,
        name: &str,
        mode: &Typed,
        args: &[Typed],
    ) -> Result<Typed, String> {
        let Sort::Float(f) = args[0].sort else {
            return Err("exact FP operand".into());
        };
        let blast = Blast::default();
        let rm = blast.variable(0, Sort::Rounding);
        let x = blast.variable(1, args[0].sort);
        let mut bindings = vec![mode.term()?, args[0].term()?];
        let id = match name {
            "fp.sqrt" => blast.sqrt(f, rm, x),
            "fp.roundToIntegral" => blast.round_integral(f, rm, x),
            _ => {
                let y = blast.variable(2, args[1].sort);
                bindings.push(args[1].term()?);
                if name == "fp.fma" {
                    let z = blast.variable(3, args[2].sort);
                    bindings.push(args[2].term()?);
                    blast.fma(f, rm, x, y, z)
                } else {
                    blast.arithmetic(f, name, rm, x, y)
                }
            }
        };
        let term = self.bound_term(&blast, id, &bindings)?;
        Ok(Typed {
            sort: Sort::Float(f),
            term: Some(term),
            value: None,
        })
    }

    pub(super) fn converted(
        &mut self,
        name: &str,
        target: Sort,
        mode: &Typed,
        input: &Typed,
    ) -> Result<Typed, String> {
        let key = (
            format!("{name}:{target:?}"),
            vec![(mode.sort, mode.term()?), (input.sort, input.term()?)],
        );
        if let Some(value) = self.applications.get(&key) {
            return Ok(value.clone());
        }
        let blast = Blast::default();
        let rm = blast.variable(0, Sort::Rounding);
        let x = blast.variable(1, input.sort);
        let id = match (input.sort, target) {
            (Sort::Bits(_), Sort::Float(f)) => blast.convert_bits(f, rm, x, name == "to_fp"),
            (Sort::Float(from), Sort::Float(to)) => blast.convert(from, to, rm, x),
            (Sort::Float(f), Sort::Bits(width)) => {
                let (value, valid) = blast.to_bits_partial(f, rm, x, width, name == "fp.to_sbv");
                let arbitrary = self.fresh(target)?.term()?;
                let mut terms = Vec::new();
                blast.extend_bound(
                    &mut self.session,
                    &mut terms,
                    &[mode.term()?, input.term()?],
                    self.control,
                )?;
                let term = self.op(
                    Op::Ite,
                    &[
                        Blast::term(valid, &terms),
                        Blast::term(value, &terms),
                        arbitrary,
                    ],
                )?;
                let result = Typed {
                    sort: target,
                    term: Some(term),
                    value: None,
                };
                self.applications.insert(key, result.clone());
                return Ok(result);
            }
            _ => return Err("unsupported exact FP conversion".into()),
        };
        let term = self.bound_term(&blast, id, &[mode.term()?, input.term()?])?;
        let result = Typed {
            sort: target,
            term: Some(term),
            value: None,
        };
        if let Sort::Float(f) = target {
            self.conversion_invariants(f, term, input, name == "to_fp_unsigned")?;
        }
        self.applications.insert(key, result.clone());
        Ok(result)
    }

    fn conversion_invariants(
        &mut self,
        f: Format,
        output: Term,
        input: &Typed,
        unsigned: bool,
    ) -> Result<(), String> {
        let nan = self.classification(f, output, "fp.isNaN")?;
        let valid = self.op(Op::Not, &[nan])?;
        let sign = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[output])?;
        let zero = self.classification(f, output, "fp.isZero")?;
        let input_term = input.term()?;
        match input.sort {
            Sort::Bits(width) => {
                self.constrain(valid)?;
                let bits_zero = self.bits(0, width)?;
                let input_zero = self.op(Op::Equal, &[input_term, bits_zero])?;
                let zero = self.op(Op::Equal, &[zero, input_zero])?;
                self.constrain(zero)?;
                let input_sign = if unsigned {
                    self.bits(0, 1)?
                } else {
                    self.op(Op::Extract(width - 1, width - 1), &[input_term])?
                };
                let sign = self.op(Op::Equal, &[sign, input_sign])?;
                self.constrain(sign)
            }
            Sort::Float(from) => {
                let input_nan = self.classification(from, input_term, "fp.isNaN")?;
                let nan = self.op(Op::Equal, &[nan, input_nan])?;
                self.constrain(nan)?;
                let input_sign = self.op(
                    Op::Extract(from.width() - 1, from.width() - 1),
                    &[input_term],
                )?;
                let sign = self.op(Op::Equal, &[sign, input_sign])?;
                self.implies(valid, sign)?;
                let input_zero = self.classification(from, input_term, "fp.isZero")?;
                self.implies(input_zero, zero)?;
                let input_inf = self.classification(from, input_term, "fp.isInfinite")?;
                let inf = self.classification(f, output, "fp.isInfinite")?;
                self.implies(input_inf, inf)
            }
            _ => Err("exact FP conversion invariant sort".into()),
        }
    }

    pub(super) fn bound_term(
        &mut self,
        blast: &Blast,
        id: Id,
        bindings: &[Term],
    ) -> Result<Term, String> {
        let mut terms = Vec::new();
        blast.extend_bound(&mut self.session, &mut terms, bindings, self.control)?;
        Ok(Blast::term(id, &terms))
    }
}
