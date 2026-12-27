use super::*;

/// The widest significand whose exact add, sub, mul, div and sqrt circuits enter the projection:
/// x87 extended precision, which the evaluator-differential tests cover.
const MAX_EXACT_ARITHMETIC_PRECISION: u32 = 64;

impl Projection<'_> {
    pub(super) fn relate_subtraction(
        &mut self,
        args: &[Typed],
        result: &Typed,
    ) -> Result<(), String> {
        let ([mode, x, y], Sort::Float(f)) = (args, result.sort) else {
            return Ok(());
        };
        if matches!(x.value, Some(Value::Float(_, bits)) if bits == 0 || bits == 1u128 << (f.width() - 1))
        {
            self.subtracted_from_zero
                .insert((f, result.term()?), y.clone());
        }
        let Some(addend) = self.subtracted_from_zero.get(&(f, y.term()?)).cloned() else {
            return Ok(());
        };
        // Subtracting a nonzero number from either zero negates it exactly.
        // A zero operand can change the sign of a zero result. NaNs agree
        // under SMT equality even though fp.eq is false on them.
        let sum = self.apply("fp.add", &[mode.clone(), x.clone(), addend])?;
        let same = self.equal(result, &sum, false)?;
        let a = self.classification(f, result.term()?, "fp.isZero")?;
        let b = self.classification(f, sum.term()?, "fp.isZero")?;
        let zeros = self.op(Op::And, &[a, b])?;
        let consistent = self.op(Op::Or, &[same, zeros])?;
        self.constrain(consistent)
    }

    pub(super) fn fused(
        &mut self,
        f: Format,
        mode: &Typed,
        args: &[Typed],
    ) -> Result<Typed, String> {
        let (x, y, z) = (args[0].term()?, args[1].term()?, args[2].term()?);
        let mut nan = self.classification(f, z, "fp.isNaN")?;
        for term in [x, y] {
            let operand_nan = self.classification(f, term, "fp.isNaN")?;
            nan = self.op(Op::Or, &[nan, operand_nan])?;
        }
        let xi = self.classification(f, x, "fp.isInfinite")?;
        let yi = self.classification(f, y, "fp.isInfinite")?;
        let zi = self.classification(f, z, "fp.isInfinite")?;
        let xz = self.classification(f, x, "fp.isZero")?;
        let yz = self.classification(f, y, "fp.isZero")?;
        let invalid_x = self.op(Op::And, &[xi, yz])?;
        let invalid_y = self.op(Op::And, &[yi, xz])?;
        let invalid = self.op(Op::Or, &[invalid_x, invalid_y])?;
        nan = self.op(Op::Or, &[nan, invalid])?;
        let xs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[x])?;
        let ys = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[y])?;
        let zs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[z])?;
        let product_sign = self.op(Op::XorBits, &[xs, ys])?;
        let matching_signs = self.op(Op::Equal, &[product_sign, zs])?;
        let opposite = self.op(Op::Not, &[matching_signs])?;
        let product_inf = self.op(Op::Or, &[xi, yi])?;
        let cancellation = self.and(&[product_inf, zi, opposite])?;
        nan = self.op(Op::Or, &[nan, cancellation])?;
        let output = self.fresh(Sort::Float(f))?;
        let result = output.term()?;
        let output_nan = self.classification(f, result, "fp.isNaN")?;
        let same = self.op(Op::Equal, &[output_nan, nan])?;
        self.constrain(same)?;
        let valid = self.op(Op::Not, &[output_nan])?;
        // Only input infinities classify the unrounded product as infinite.
        let output_inf = self.classification(f, result, "fp.isInfinite")?;
        let output_sign = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[result])?;
        let product_infinite = self.op(Op::And, &[valid, product_inf])?;
        self.implies(product_infinite, output_inf)?;
        let sign = self.op(Op::Equal, &[output_sign, product_sign])?;
        self.implies(product_infinite, sign)?;
        let same_addend = self.op(Op::Equal, &[result, z])?;
        let infinite_addend = self.op(Op::And, &[valid, zi])?;
        self.implies(infinite_addend, same_addend)?;
        let product_zero = self.op(Op::Or, &[xz, yz])?;
        let addend_zero = self.classification(f, z, "fp.isZero")?;
        let nonzero_addend = self.op(Op::Not, &[addend_zero])?;
        let identity = self.and(&[valid, product_zero, nonzero_addend])?;
        self.implies(identity, same_addend)?;
        let both_zero = self.and(&[valid, product_zero, addend_zero])?;
        let output_zero = self.classification(f, result, "fp.isZero")?;
        self.implies(both_zero, output_zero)?;
        let rtn = self.bits(3, 3)?;
        let down = self.op(Op::Equal, &[mode.term()?, rtn])?;
        let one = self.bits(1, 1)?;
        let zero = self.bits(0, 1)?;
        let cancellation_sign = self.op(Op::Ite, &[down, one, zero])?;
        let zero_sign = self.op(Op::Ite, &[matching_signs, zs, cancellation_sign])?;
        let sign = self.op(Op::Equal, &[output_sign, zero_sign])?;
        self.implies(both_zero, sign)?;
        Ok(output)
    }

    pub(super) fn remainder(&mut self, f: Format, a: &Typed, b: &Typed) -> Result<Typed, String> {
        let output = self.fresh(a.sort)?;
        let (x, y, z) = (a.term()?, b.term()?, output.term()?);
        let xn = self.classification(f, x, "fp.isNaN")?;
        let yn = self.classification(f, y, "fp.isNaN")?;
        let xi = self.classification(f, x, "fp.isInfinite")?;
        let yi = self.classification(f, y, "fp.isInfinite")?;
        let xz = self.classification(f, x, "fp.isZero")?;
        let yz = self.classification(f, y, "fp.isZero")?;
        let nan = self.op(Op::Or, &[xn, yn])?;
        let invalid = self.op(Op::Or, &[xi, yz])?;
        let nan = self.op(Op::Or, &[nan, invalid])?;
        let zn = self.classification(f, z, "fp.isNaN")?;
        let same_nan = self.op(Op::Equal, &[nan, zn])?;
        self.constrain(same_nan)?;
        let zi = self.classification(f, z, "fp.isInfinite")?;
        let finite = self.op(Op::Not, &[zi])?;
        self.constrain(finite)?;
        let valid = self.op(Op::Not, &[nan])?;
        let identity = self.op(Op::Or, &[xz, yi])?;
        let identity = self.op(Op::And, &[valid, identity])?;
        let same = self.op(Op::Equal, &[x, z])?;
        self.implies(identity, same)?;
        let zz = self.classification(f, z, "fp.isZero")?;
        let xs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[x])?;
        let zs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[z])?;
        let same_sign = self.op(Op::Equal, &[xs, zs])?;
        self.implies(zz, same_sign)?;
        let mask = self.bits((1u128 << (f.width() - 1)) - 1, f.width())?;
        let xm = self.op(Op::AndBits, &[x, mask])?;
        let zm = self.op(Op::AndBits, &[z, mask])?;
        let bounded = self.op(Op::Ule, &[zm, xm])?;
        self.implies(valid, bounded)?;
        let ym = self.op(Op::AndBits, &[y, mask])?;
        let leading = self.bits(1u128 << (f.precision - 1), f.width())?;
        let threshold = self.bits(2u128 << (f.precision - 1), f.width())?;
        let normal_half = self.op(Op::Uge, &[ym, threshold])?;
        let decremented = self.op(Op::Subtract, &[ym, leading])?;
        let one = self.bits(1, f.width())?;
        let shifted = self.op(Op::Lshr, &[ym, one])?;
        let half = self.op(Op::Ite, &[normal_half, decremented, shifted])?;
        let finite_divisor = self.op(Op::Not, &[yi])?;
        let finite_valid = self.op(Op::And, &[valid, finite_divisor])?;
        let bounded = self.op(Op::Ule, &[zm, half])?;
        self.implies(finite_valid, bounded)?;
        let small_dividend = self.op(Op::Ule, &[xm, half])?;
        let identity = self.op(Op::And, &[finite_valid, small_dividend])?;
        self.implies(identity, same)?;
        Ok(output)
    }

    pub(super) fn implies(&mut self, condition: Term, conclusion: Term) -> Result<(), String> {
        let invariant = self.op(Op::Implies, &[condition, conclusion])?;
        self.constrain(invariant)
    }

    fn addend_bound(
        &mut self,
        f: Format,
        output: Term,
        base: Term,
        sign: Term,
        valid: Term,
    ) -> Result<(), String> {
        let one = self.bits(1, 1)?;
        let negative = self.op(Op::Equal, &[sign, one])?;
        let increasing = self.less(f, base, output)?;
        let decreasing = self.less(f, output, base)?;
        let forbidden = self.op(Op::Ite, &[negative, increasing, decreasing])?;
        let allowed = self.op(Op::Not, &[forbidden])?;
        self.implies(valid, allowed)
    }

    pub(super) fn minimum(
        &mut self,
        f: Format,
        name: &str,
        a: &Typed,
        b: &Typed,
    ) -> Result<Typed, String> {
        let (x, y) = (a.term()?, b.term()?);
        let xn = self.classification(f, x, "fp.isNaN")?;
        let yn = self.classification(f, y, "fp.isNaN")?;
        let less = if name == "fp.min" {
            self.less(f, x, y)?
        } else {
            self.less(f, y, x)?
        };
        let ordered = self.op(Op::Ite, &[less, x, y])?;
        let ordered = self.op(Op::Ite, &[yn, x, ordered])?;
        let ordered = self.op(Op::Ite, &[xn, y, ordered])?;
        let xz = self.classification(f, x, "fp.isZero")?;
        let yz = self.classification(f, y, "fp.isZero")?;
        let zeros = self.op(Op::And, &[xz, yz])?;
        // SMT-LIB permits either operand for opposite signed zeros.
        let choice = self.fresh(Sort::Bool)?.term()?;
        let zero = self.op(Op::Ite, &[choice, x, y])?;
        let term = self.op(Op::Ite, &[zeros, zero, ordered])?;
        Ok(Typed {
            sort: a.sort,
            term: Some(term),
            value: None,
        })
    }

    pub(super) fn bounded_arithmetic(
        &mut self,
        name: &str,
        mode: &Typed,
        args: &[Typed],
    ) -> Result<Typed, String> {
        if self.exact
            && matches!(args[0].sort, Sort::Float(f) if f.precision <= MAX_EXACT_ARITHMETIC_PRECISION)
        {
            return self.exact_arithmetic(name, mode, args);
        }
        let output = self.arithmetic(name, args)?;
        if !self.refined {
            return Ok(output);
        }
        let Sort::Float(f) = output.sort else {
            unreachable!()
        };
        let (x, z) = (args[0].term()?, output.term()?);
        let zn = self.classification(f, z, "fp.isNaN")?;
        let valid = self.op(Op::Not, &[zn])?;
        let xs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[x])?;
        let zs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[z])?;
        let xz = self.classification(f, x, "fp.isZero")?;
        let xi = self.classification(f, x, "fp.isInfinite")?;
        let zz = self.classification(f, z, "fp.isZero")?;
        let zi = self.classification(f, z, "fp.isInfinite")?;
        if name == "fp.sqrt" {
            let sign = self.op(Op::Equal, &[zs, xs])?;
            self.implies(valid, sign)?;
            let zero = self.op(Op::Equal, &[zz, xz])?;
            self.implies(valid, zero)?;
            let inf = self.op(Op::Equal, &[zi, xi])?;
            self.implies(valid, inf)?;
            let mask = self.bits((1u128 << (f.width() - 1)) - 1, f.width())?;
            let xm = self.op(Op::AndBits, &[x, mask])?;
            let zm = self.op(Op::AndBits, &[z, mask])?;
            let one = self.bits((f.bias() as u128) << (f.precision - 1), f.width())?;
            let above = self.op(Op::Uge, &[xm, one])?;
            let low = self.op(Op::Ite, &[above, one, xm])?;
            let high = self.op(Op::Ite, &[above, xm, one])?;
            let low = self.op(Op::Uge, &[zm, low])?;
            let high = self.op(Op::Ule, &[zm, high])?;
            let bound = self.op(Op::And, &[low, high])?;
            self.implies(valid, bound)?;
            return Ok(output);
        }
        let y = args[1].term()?;
        let mut ys = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[y])?;
        let yz = self.classification(f, y, "fp.isZero")?;
        let yi = self.classification(f, y, "fp.isInfinite")?;
        let sign_mask = self.bits(1u128 << (f.width() - 1), f.width())?;
        let magnitude_mask = self.bits((1u128 << (f.width() - 1)) - 1, f.width())?;
        let xm = self.op(Op::AndBits, &[x, magnitude_mask])?;
        let ym = self.op(Op::AndBits, &[y, magnitude_mask])?;
        let zm = self.op(Op::AndBits, &[z, magnitude_mask])?;
        if matches!(name, "fp.add" | "fp.sub") {
            let effective_y = if name == "fp.sub" {
                let one = self.bits(1, 1)?;
                ys = self.op(Op::XorBits, &[ys, one])?;
                self.op(Op::XorBits, &[y, sign_mask])?
            } else {
                y
            };
            let same = self.op(Op::Equal, &[xs, ys])?;
            let equal_mag = self.op(Op::Equal, &[xm, ym])?;
            let greater = self.op(Op::Ugt, &[xm, ym])?;
            let winner = self.op(Op::Ite, &[greater, xs, ys])?;
            let rtn = self.bits(3, 3)?;
            let down = self.op(Op::Equal, &[mode.term()?, rtn])?;
            let one = self.bits(1, 1)?;
            let zero = self.bits(0, 1)?;
            let cancellation_sign = self.op(Op::Ite, &[down, one, zero])?;
            let opposite = self.op(Op::Ite, &[equal_mag, cancellation_sign, winner])?;
            let sign = self.op(Op::Ite, &[same, xs, opposite])?;
            let sign = self.op(Op::Equal, &[zs, sign])?;
            self.implies(valid, sign)?;
            let different = self.op(Op::Not, &[same])?;
            let cancellation = self.and(&[valid, different, equal_mag])?;
            self.implies(cancellation, zz)?;
            let both_zero = self.and(&[valid, xz, yz])?;
            self.implies(both_zero, zz)?;
            let any_inf = self.op(Op::Or, &[xi, yi])?;
            let infinite = self.op(Op::And, &[valid, any_inf])?;
            self.implies(infinite, zi)?;
            let non_xz = self.op(Op::Not, &[xz])?;
            let non_yz = self.op(Op::Not, &[yz])?;
            let x_identity = self.and(&[valid, yz, non_xz])?;
            let x_equal = self.op(Op::Equal, &[z, x])?;
            self.implies(x_identity, x_equal)?;
            let y_identity = self.and(&[valid, xz, non_yz])?;
            let y_equal = self.op(Op::Equal, &[z, effective_y])?;
            self.implies(y_identity, y_equal)?;
            let max = self.op(Op::Ite, &[greater, xm, ym])?;
            let larger = self.op(Op::Uge, &[zm, max])?;
            let smaller = self.op(Op::Ule, &[zm, max])?;
            let bound = self.op(Op::Ite, &[same, larger, smaller])?;
            self.implies(valid, bound)?;
            self.addend_bound(f, z, x, ys, valid)?;
            self.addend_bound(f, z, effective_y, xs, valid)?;
        } else {
            let sign = self.op(Op::XorBits, &[xs, ys])?;
            let sign = self.op(Op::Equal, &[zs, sign])?;
            self.implies(valid, sign)?;
            let (zero, infinite) = if name == "fp.mul" {
                (self.op(Op::Or, &[xz, yz])?, self.op(Op::Or, &[xi, yi])?)
            } else {
                (self.op(Op::Or, &[xz, yi])?, self.op(Op::Or, &[xi, yz])?)
            };
            let zero = self.op(Op::And, &[valid, zero])?;
            self.implies(zero, zz)?;
            let infinite = self.op(Op::And, &[valid, infinite])?;
            self.implies(infinite, zi)?;
            let one = self.bits((f.bias() as u128) << (f.precision - 1), f.width())?;
            let y_one = self.op(Op::Equal, &[ym, one])?;
            let sign = self.op(Op::ZeroExtend(f.width() - 1), &[ys])?;
            let shift = self.bits((f.width() - 1) as u128, f.width())?;
            let sign = self.op(Op::Shl, &[sign, shift])?;
            let identity = self.op(Op::XorBits, &[x, sign])?;
            let equal = self.op(Op::Equal, &[z, identity])?;
            let condition = self.op(Op::And, &[valid, y_one])?;
            self.implies(condition, equal)?;
            let above = self.op(Op::Uge, &[ym, one])?;
            let larger = self.op(Op::Uge, &[zm, xm])?;
            let smaller = self.op(Op::Ule, &[zm, xm])?;
            let (up, down) = if name == "fp.mul" {
                (larger, smaller)
            } else {
                (smaller, larger)
            };
            let bound = self.op(Op::Ite, &[above, up, down])?;
            self.implies(valid, bound)?;
            if name == "fp.mul" {
                let above = self.op(Op::Uge, &[xm, one])?;
                let larger = self.op(Op::Uge, &[zm, ym])?;
                let smaller = self.op(Op::Ule, &[zm, ym])?;
                let bound = self.op(Op::Ite, &[above, larger, smaller])?;
                self.implies(valid, bound)?;
            }
        }
        Ok(output)
    }
}
