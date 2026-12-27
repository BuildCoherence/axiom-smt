use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::{CheckStatus, Session};
use crate::term::floating_point::Format;
use crate::term::{BitVectorOperator as Op, Term};

const MAX_PREPARATION: usize = 131072;

#[cfg(test)]
thread_local! {
    static EVIDENCE_FAULT: std::cell::Cell<Option<UnsatEvidenceLevel>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(crate) fn force_evidence_for_test(level: UnsatEvidenceLevel) {
    EVIDENCE_FAULT.with(|fault| fault.set(Some(level)));
}

#[derive(Clone)]
struct Typed {
    sort: Sort,
    term: Option<Term>,
    value: Option<Value>,
}

impl Typed {
    fn term(&self) -> Result<Term, String> {
        self.term
            .ok_or("abstract FP requires a finite-sort term".into())
    }
}

#[derive(Clone)]
enum Origin {
    Promoted(Typed),
    Product(Typed, Typed),
    Sum(Typed, Typed),
    Average(Typed, Typed),
}

fn wide_product_guard(source: Format, wide: Format) -> bool {
    let source_bias = source.bias();
    let wide_bias = wide.bias();
    let source_precision = source.precision as i32;
    let wide_precision = wide.precision as i32;
    let emin_source = 1 - source_bias;
    let emin_wide = 1 - wide_bias;
    let emax_source = source_bias;
    let emax_wide = wide_bias;
    wide_precision >= 2 * source_precision
        && emin_wide <= 2 * (emin_source - (source_precision - 1))
        && emax_wide >= 2 * emax_source + 2
}

struct Projection<'a> {
    source: &'a Analysis<'a>,
    control: &'a CheckControl,
    session: Session,
    symbols: HashMap<String, Typed>,
    nullary: HashMap<String, Typed>,
    ordinal: usize,
    refined: bool,
    exact: bool,
    applications: HashMap<(String, Vec<(Sort, Term)>), Typed>,
    origins: Option<HashMap<(Format, Term), Origin>>,
    additions: HashMap<Term, (u8, Typed, Typed)>,
    subtracted_from_zero: HashMap<(Format, Term), Typed>,
}

impl<'a> Projection<'a> {
    fn new(source: &'a Analysis<'a>, control: &'a CheckControl) -> Result<Self, String> {
        let config = SessionConfig {
            logic: if source
                .declarations
                .iter()
                .any(|(_, s)| s.array_parts().is_some())
            {
                Logic::QfAbv
            } else {
                Logic::QfBv
            },
            ..SessionConfig::default()
        };
        let mut session = match control.runtime() {
            Some(runtime) => Session::try_with_runtime(config, runtime),
            None => Session::try_with_config(config),
        }
        .map_err(|e| format!("abstract BV session: {e:?}"))?;
        if config.logic == Logic::QfAbv {
            session.mark_fp_array_lowering();
        }
        let mut result = Self {
            source,
            control,
            session,
            symbols: HashMap::new(),
            nullary: HashMap::new(),
            ordinal: 0,
            refined: true,
            exact: false,
            applications: HashMap::new(),
            origins: None,
            additions: HashMap::new(),
            subtracted_from_zero: HashMap::new(),
        };
        for (name, sort) in &source.declarations {
            let value = result.fresh(*sort)?;
            if *sort == Sort::Rounding {
                let four = result.bits(4, 3)?;
                let valid = result.op(Op::Ule, &[value.term()?, four])?;
                result
                    .session
                    .assert(valid, None)
                    .map_err(|e| format!("rounding domain: {e:?}"))?;
            }
            result.symbols.insert(name.clone(), value);
        }
        Ok(result)
    }

    fn origin(&self, key: (Format, Term)) -> Option<Origin> {
        self.origins
            .as_ref()
            .and_then(|origins| origins.get(&key))
            .cloned()
    }

    fn record_origin(&mut self, key: (Format, Term), origin: Origin) {
        self.origins
            .get_or_insert_with(HashMap::new)
            .insert(key, origin);
    }

    fn promotion_pair(&self, wide: Format, a: &Typed, b: &Typed) -> Option<(Typed, Typed)> {
        let origins = self.origins.as_ref()?;
        let source_a = a
            .term
            .as_ref()
            .and_then(|term| origins.get(&(wide, *term)).cloned())?;
        let source_b = b
            .term
            .as_ref()
            .and_then(|term| origins.get(&(wide, *term)).cloned())?;
        match (source_a, source_b) {
            (Origin::Promoted(source_a), Origin::Promoted(source_b))
                if matches!(
                    (source_a.sort, source_b.sort),
                    (Sort::Float(source), Sort::Float(other))
                        if source == other && wide_product_guard(source, wide)
                ) =>
            {
                Some((source_a, source_b))
            }
            _ => None,
        }
    }

    fn average_guard(&mut self, f: Format, a: &Typed, b: &Typed) -> Result<Term, String> {
        let lower = self.bits(2u128 << (f.precision - 1), f.width())?;
        let mut guards = Vec::new();
        for value in [a, b] {
            let nan = self.classification(f, value.term()?, "fp.isNaN")?;
            let inf = self.classification(f, value.term()?, "fp.isInfinite")?;
            let exceptional = self.op(Op::Or, &[nan, inf])?;
            let finite = self.op(Op::Not, &[exceptional])?;
            let below = self.less(f, value.term()?, lower)?;
            let at_least = self.op(Op::Not, &[below])?;
            guards.push(self.and(&[finite, at_least])?);
        }
        self.and(&guards)
    }

    fn narrowed_average(
        &mut self,
        f: Format,
        mode: &Typed,
        wide: &Typed,
        a: Typed,
        b: Typed,
    ) -> Result<Typed, String> {
        let old = self.converted("to_fp", Sort::Float(f), mode, wide)?;
        let guard = self.average_guard(f, &a, &b)?;
        let two = self.literal(Value::Float(f, 1u128 << (f.width() - 2)))?;
        let half_a = self.apply("fp.div", &[mode.clone(), a, two.clone()])?;
        let half_b = self.apply("fp.div", &[mode.clone(), b, two])?;
        let direct = self.apply("fp.add", &[mode.clone(), half_a, half_b])?;
        let term = self.op(Op::Ite, &[guard, direct.term()?, old.term()?])?;
        Ok(Typed {
            sort: Sort::Float(f),
            term: Some(term),
            value: None,
        })
    }

    fn op(&mut self, op: Op, args: &[Term]) -> Result<Term, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        self.session
            .bit_vector_apply(op, args)
            .map_err(|e| format!("abstract BV operation: {e:?}"))
    }
    fn bits(&mut self, value: u128, width: u32) -> Result<Term, String> {
        self.session
            .bit_vector_literal(&value.to_string(), width)
            .map_err(|e| format!("abstract BV literal: {e:?}"))
    }
    fn boolean(&mut self, value: bool) -> Result<Term, String> {
        self.session
            .bool_const(value)
            .map_err(|e| format!("abstract Boolean literal: {e:?}"))
    }
    fn fresh(&mut self, sort: Sort) -> Result<Typed, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let native = match sort {
            Sort::Bool => self.session.bool_sort(),
            Sort::Bits(w) => self
                .session
                .bit_vector_sort(w)
                .map_err(|e| format!("abstract BV sort: {e:?}"))?,
            Sort::Float(f) => self
                .session
                .bit_vector_sort(f.width())
                .map_err(|e| format!("abstract FP representation: {e:?}"))?,
            Sort::Rounding => self
                .session
                .bit_vector_sort(3)
                .map_err(|e| format!("abstract rounding sort: {e:?}"))?,
            Sort::Array(_, _) | Sort::FloatArray(_, _) | Sort::BoolArray(_) => {
                let (i, e) = sort.array_parts().unwrap();
                let e = e.packed_width().unwrap();
                let i = self
                    .session
                    .bit_vector_sort(i)
                    .map_err(|e| format!("abstract array index: {e:?}"))?;
                let e = self
                    .session
                    .bit_vector_sort(e)
                    .map_err(|e| format!("abstract array element: {e:?}"))?;
                self.session
                    .intern_array_sort(i, e)
                    .map_err(|e| format!("abstract array sort: {e:?}"))?
            }
            Sort::Real => return Err("unbounded Real abstraction is unavailable".into()),
            Sort::NestedArray(_, _) => return Err("nested array abstraction is unavailable".into()),
        };
        let declaration = self
            .session
            .declare(format!("@fp-cert{}", self.ordinal), &[], native)
            .map_err(|e| format!("abstract declaration: {e:?}"))?;
        self.ordinal += 1;
        let term = self
            .session
            .apply(declaration, &[])
            .map_err(|e| format!("abstract variable: {e:?}"))?;
        Ok(Typed {
            sort,
            term: Some(term),
            value: None,
        })
    }
    fn literal(&mut self, value: Value) -> Result<Typed, String> {
        let term = match &value {
            Value::Boolean(v) => Some(self.boolean(*v)?),
            Value::Bits(w, v) => Some(
                self.session
                    .bit_vector_literal(&v.to_string(), *w)
                    .map_err(|e| format!("abstract literal: {e:?}"))?,
            ),
            Value::Float(f, bits) => Some(self.bits(*bits, f.width())?),
            Value::Rounding(v) => Some(self.bits(*v as u128, 3)?),
            Value::Real(_) => None,
            Value::Array(_) | Value::Nested(_) => {
                return Err("abstract constant arrays are unavailable".into())
            }
        };
        Ok(Typed {
            sort: value.sort(),
            term,
            value: Some(value),
        })
    }
    fn pack_element(&mut self, sort: Sort, term: Term) -> Result<Term, String> {
        match sort {
            Sort::Bool => {
                let one = self.bits(1, 1)?;
                let zero = self.bits(0, 1)?;
                self.op(Op::Ite, &[term, one, zero])
            }
            Sort::Float(f) => {
                let nan = self.classification(f, term, "fp.isNaN")?;
                let canonical = self.bits(
                    (((1u128 << f.exponent) - 1) << (f.precision - 1)) | 1,
                    f.width(),
                )?;
                self.op(Op::Ite, &[nan, canonical, term])
            }
            Sort::Bits(_) => Ok(term),
            _ => Err("unsupported packed FP array element".into()),
        }
    }
    fn and(&mut self, terms: &[Term]) -> Result<Term, String> {
        let mut result = self.boolean(true)?;
        for term in terms {
            result = self.op(Op::And, &[result, *term])?;
        }
        Ok(result)
    }
    fn classification(&mut self, f: Format, value: Term, name: &str) -> Result<Term, String> {
        let exponent = self.op(Op::Extract(f.width() - 2, f.precision - 1), &[value])?;
        let fraction = self.op(Op::Extract(f.precision - 2, 0), &[value])?;
        let zero_exp = self.bits(0, f.exponent)?;
        let ones_exp = self.bits((1u128 << f.exponent) - 1, f.exponent)?;
        let zero_frac = self.bits(0, f.precision - 1)?;
        let ez = self.op(Op::Equal, &[exponent, zero_exp])?;
        let eo = self.op(Op::Equal, &[exponent, ones_exp])?;
        let fz = self.op(Op::Equal, &[fraction, zero_frac])?;
        let nfz = self.op(Op::Not, &[fz])?;
        let nan = self.op(Op::And, &[eo, nfz])?;
        match name {
            "fp.isNaN" => Ok(nan),
            "fp.isZero" => self.op(Op::And, &[ez, fz]),
            "fp.isInfinite" => self.op(Op::And, &[eo, fz]),
            "fp.isSubnormal" => self.op(Op::And, &[ez, nfz]),
            "fp.isNormal" => {
                let ez = self.op(Op::Not, &[ez])?;
                let eo = self.op(Op::Not, &[eo])?;
                self.op(Op::And, &[ez, eo])
            }
            "fp.isNegative" | "fp.isPositive" => {
                let sign = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[value])?;
                let bit = self.bits(u128::from(name == "fp.isNegative"), 1)?;
                let sign = self.op(Op::Equal, &[sign, bit])?;
                let number = self.op(Op::Not, &[nan])?;
                self.op(Op::And, &[number, sign])
            }
            _ => Err("abstract FP predicate".into()),
        }
    }
    fn equal(&mut self, a: &Typed, b: &Typed, ieee: bool) -> Result<Term, String> {
        if a.sort != b.sort {
            return Err("abstract equality sorts".into());
        }
        let (x, y) = (a.term()?, b.term()?);
        let raw = self.op(Op::Equal, &[x, y])?;
        let Sort::Float(f) = a.sort else {
            return Ok(raw);
        };
        let xn = self.classification(f, x, "fp.isNaN")?;
        let yn = self.classification(f, y, "fp.isNaN")?;
        if !ieee {
            let both = self.op(Op::And, &[xn, yn])?;
            return self.op(Op::Or, &[raw, both]);
        }
        let xz = self.classification(f, x, "fp.isZero")?;
        let yz = self.classification(f, y, "fp.isZero")?;
        let zeros = self.op(Op::And, &[xz, yz])?;
        let eq = self.op(Op::Or, &[raw, zeros])?;
        let xn = self.op(Op::Not, &[xn])?;
        let yn = self.op(Op::Not, &[yn])?;
        self.and(&[xn, yn, eq])
    }
    fn less(&mut self, f: Format, x: Term, y: Term) -> Result<Term, String> {
        let xn = self.classification(f, x, "fp.isNaN")?;
        let yn = self.classification(f, y, "fp.isNaN")?;
        let nan = self.op(Op::Or, &[xn, yn])?;
        let number = self.op(Op::Not, &[nan])?;
        let xz = self.classification(f, x, "fp.isZero")?;
        let yz = self.classification(f, y, "fp.isZero")?;
        let zeros = self.op(Op::And, &[xz, yz])?;
        let nonzeros = self.op(Op::Not, &[zeros])?;
        let xs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[x])?;
        let ys = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[y])?;
        let same = self.op(Op::Equal, &[xs, ys])?;
        let one = self.bits(1, 1)?;
        let negative = self.op(Op::Equal, &[xs, one])?;
        let forward = self.op(Op::Ult, &[x, y])?;
        let reverse = self.op(Op::Ult, &[y, x])?;
        let same_sign = self.op(Op::Ite, &[negative, reverse, forward])?;
        let ordered = self.op(Op::Ite, &[same, same_sign, negative])?;
        self.and(&[number, nonzeros, ordered])
    }
    fn constrain(&mut self, condition: Term) -> Result<(), String> {
        self.session
            .assert(condition, None)
            .map(|_| ())
            .map_err(|e| format!("abstract FP invariant: {e:?}"))
    }
    fn integer_conversion(
        &mut self,
        f: Format,
        input: &Typed,
        unsigned: bool,
    ) -> Result<Typed, String> {
        let Sort::Bits(width) = input.sort else {
            return Err("abstract integer input".into());
        };
        if width <= f.precision && f.bias() >= width as i32 {
            let term = self.exact_integer(f, input.term()?, width, unsigned)?;
            return Ok(Typed {
                sort: Sort::Float(f),
                term: Some(term),
                value: None,
            });
        }
        if !self.refined {
            return self.fresh(Sort::Float(f));
        }
        let output = self.fresh(Sort::Float(f))?;
        let nan = self.classification(f, output.term()?, "fp.isNaN")?;
        let number = self.op(Op::Not, &[nan])?;
        self.constrain(number)?;
        let zero = self.bits(0, width)?;
        let input_zero = self.op(Op::Equal, &[input.term()?, zero])?;
        let output_zero = self.classification(f, output.term()?, "fp.isZero")?;
        let zero = self.op(Op::Equal, &[input_zero, output_zero])?;
        self.constrain(zero)?;
        let sign = if unsigned {
            self.bits(0, 1)?
        } else {
            self.op(Op::Extract(width - 1, width - 1), &[input.term()?])?
        };
        let output_sign = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[output.term()?])?;
        let sign = self.op(Op::Equal, &[sign, output_sign])?;
        self.constrain(sign)?;
        Ok(output)
    }
    fn arithmetic(&mut self, name: &str, args: &[Typed]) -> Result<Typed, String> {
        if !self.refined {
            return self.fresh(args[0].sort);
        }
        let Sort::Float(f) = args[0].sort else {
            return Err("abstract arithmetic input".into());
        };
        let x = args[0].term()?;
        let xn = self.classification(f, x, "fp.isNaN")?;
        let nan = if name == "fp.sqrt" {
            let negative = self.classification(f, x, "fp.isNegative")?;
            let zero = self.classification(f, x, "fp.isZero")?;
            let nonzero = self.op(Op::Not, &[zero])?;
            let invalid = self.op(Op::And, &[negative, nonzero])?;
            self.op(Op::Or, &[xn, invalid])?
        } else {
            let y = args[1].term()?;
            let yn = self.classification(f, y, "fp.isNaN")?;
            let any_nan = self.op(Op::Or, &[xn, yn])?;
            let xi = self.classification(f, x, "fp.isInfinite")?;
            let yi = self.classification(f, y, "fp.isInfinite")?;
            let invalid = match name {
                "fp.add" | "fp.sub" => {
                    let xs = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[x])?;
                    let ys = self.op(Op::Extract(f.width() - 1, f.width() - 1), &[y])?;
                    let same = self.op(Op::Equal, &[xs, ys])?;
                    let signs = if name == "fp.add" {
                        self.op(Op::Not, &[same])?
                    } else {
                        same
                    };
                    self.and(&[xi, yi, signs])?
                }
                "fp.mul" | "fp.div" => {
                    let xz = self.classification(f, x, "fp.isZero")?;
                    let yz = self.classification(f, y, "fp.isZero")?;
                    let (first, second) = if name == "fp.mul" {
                        (self.op(Op::And, &[xi, yz])?, self.op(Op::And, &[yi, xz])?)
                    } else {
                        (self.op(Op::And, &[xi, yi])?, self.op(Op::And, &[xz, yz])?)
                    };
                    self.op(Op::Or, &[first, second])?
                }
                _ => return Err("abstract arithmetic operator".into()),
            };
            self.op(Op::Or, &[any_nan, invalid])?
        };
        let output = self.fresh(Sort::Float(f))?;
        let output_nan = self.classification(f, output.term()?, "fp.isNaN")?;
        let invariant = self.op(Op::Equal, &[output_nan, nan])?;
        self.constrain(invariant)?;
        Ok(output)
    }
    fn exact_integer(
        &mut self,
        f: Format,
        input: Term,
        width: u32,
        unsigned: bool,
    ) -> Result<Term, String> {
        let zero = self.bits(0, width)?;
        let sign = if unsigned {
            self.boolean(false)?
        } else {
            self.op(Op::Slt, &[input, zero])?
        };
        let negated = self.op(Op::Negate, &[input])?;
        let magnitude = self.op(Op::Ite, &[sign, negated, input])?;
        let sign_bit = self.bits(1u128 << (f.width() - 1), f.width())?;
        let zero_fp = self.bits(0, f.width())?;
        let sign_bits = self.op(Op::Ite, &[sign, sign_bit, zero_fp])?;
        let mut result = zero_fp;
        for bit in 0..width {
            let position = self.op(Op::Extract(bit, bit), &[magnitude])?;
            let one = self.bits(1, 1)?;
            let present = self.op(Op::Equal, &[position, one])?;
            let leading = self.bits(1u128 << bit, width)?;
            let fraction = self.op(Op::Subtract, &[magnitude, leading])?;
            let fraction = if width < f.width() {
                self.op(Op::ZeroExtend(f.width() - width), &[fraction])?
            } else {
                fraction
            };
            let shift = self.bits((f.precision - 1 - bit) as u128, f.width())?;
            let fraction = self.op(Op::Shl, &[fraction, shift])?;
            let exponent = self.bits(
                ((bit as u128) + (f.bias() as u128)) << (f.precision - 1),
                f.width(),
            )?;
            let bits = self.op(Op::OrBits, &[exponent, fraction])?;
            let bits = self.op(Op::OrBits, &[bits, sign_bits])?;
            result = self.op(Op::Ite, &[present, bits, result])?;
        }
        Ok(result)
    }
    fn widen(&mut self, from: Format, to: Format, input: Term) -> Result<Term, String> {
        if from == to {
            return Ok(input);
        }
        let fraction = self.op(Op::Extract(from.precision - 2, 0), &[input])?;
        let exponent = self.op(Op::Extract(from.width() - 2, from.precision - 1), &[input])?;
        let sign = self.op(Op::Extract(from.width() - 1, from.width() - 1), &[input])?;
        let delta = to.bias() - from.bias();
        let extended = self.op(
            Op::ZeroExtend(to.width() - (from.precision - 1)),
            &[fraction],
        )?;
        let shift = self.bits((to.precision - from.precision) as u128, to.width())?;
        let padded = self.op(Op::Shl, &[extended, shift])?;
        let exp = self.op(Op::ZeroExtend(to.width() - from.exponent), &[exponent])?;
        let offset = self.bits(delta as u128, to.width())?;
        let exp = self.op(Op::Add, &[exp, offset])?;
        let shift = self.bits((to.precision - 1) as u128, to.width())?;
        let exp = self.op(Op::Shl, &[exp, shift])?;
        let normal = self.op(Op::OrBits, &[exp, padded])?;
        let mut subnormal = self.bits(0, to.width())?;
        for bit in 0..from.precision - 1 {
            let position = self.op(Op::Extract(bit, bit), &[fraction])?;
            let one = self.bits(1, 1)?;
            let present = self.op(Op::Equal, &[position, one])?;
            let target_exp = delta + bit as i32 - from.precision as i32 + 2;
            let value = if target_exp <= 0 {
                let shift = self.bits(
                    (delta as u32 + to.precision - from.precision) as u128,
                    to.width(),
                )?;
                self.op(Op::Shl, &[extended, shift])?
            } else {
                let leading = self.bits(1u128 << bit, to.width())?;
                let tail = self.op(Op::Subtract, &[extended, leading])?;
                let shift = self.bits((to.precision - 1 - bit) as u128, to.width())?;
                let tail = self.op(Op::Shl, &[tail, shift])?;
                let exp = self.bits((target_exp as u128) << (to.precision - 1), to.width())?;
                self.op(Op::OrBits, &[exp, tail])?
            };
            subnormal = self.op(Op::Ite, &[present, value, subnormal])?;
        }
        let zero_exp = self.bits(0, from.exponent)?;
        let sub = self.op(Op::Equal, &[exponent, zero_exp])?;
        let finite = self.op(Op::Ite, &[sub, subnormal, normal])?;
        let infinite = self.bits(
            ((1u128 << to.exponent) - 1) << (to.precision - 1),
            to.width(),
        )?;
        let nan_bits = self.bits(
            (((1u128 << to.exponent) - 1) << (to.precision - 1)) | 1,
            to.width(),
        )?;
        let is_nan = self.classification(from, input, "fp.isNaN")?;
        let special = self.op(Op::Ite, &[is_nan, nan_bits, infinite])?;
        let ones_exp = self.bits((1u128 << from.exponent) - 1, from.exponent)?;
        let exceptional = self.op(Op::Equal, &[exponent, ones_exp])?;
        let magnitude = self.op(Op::Ite, &[exceptional, special, finite])?;
        let sign = self.op(Op::ZeroExtend(to.width() - 1), &[sign])?;
        let shift = self.bits((to.width() - 1) as u128, to.width())?;
        let sign = self.op(Op::Shl, &[sign, shift])?;
        self.op(Op::OrBits, &[magnitude, sign])
    }
    // Keep conversion temporaries out of the recursive term translator's frame.
    fn float_conversion(
        &mut self,
        from: Format,
        f: Format,
        mode: &Typed,
        a: &Typed,
    ) -> Result<Typed, String> {
        if self.refined && f.exponent >= from.exponent && f.precision >= from.precision {
            let term = self.widen(from, f, a.term()?)?;
            if wide_product_guard(from, f) {
                self.record_origin((f, term), Origin::Promoted(a.clone()));
            }
            return Ok(Typed {
                sort: Sort::Float(f),
                term: Some(term),
                value: None,
            });
        }
        if self.refined && from.precision <= 64 && f.precision <= 64 {
            if let Some(origin) = a.term().ok().and_then(|term| self.origin((from, term))) {
                match origin {
                    Origin::Product(source_a, source_b)
                        if source_a.sort == Sort::Float(f) && source_b.sort == Sort::Float(f) =>
                    {
                        return self.apply("fp.mul", &[mode.clone(), source_a, source_b]);
                    }
                    Origin::Average(source_a, source_b)
                        if source_a.sort == Sort::Float(f)
                            && source_b.sort == Sort::Float(f)
                            && from.precision >= 2 * f.precision + 3
                            && wide_product_guard(f, from)
                            && mode.value == Some(Value::Rounding(0)) =>
                    {
                        return self.narrowed_average(f, mode, a, source_a, source_b);
                    }
                    _ => {}
                }
            }
            return self.converted("to_fp", Sort::Float(f), mode, a);
        }
        self.fresh(Sort::Float(f))
    }

    fn bv(&mut self, op: Op, args: &[Typed]) -> Result<Typed, String> {
        let (minimum, maximum) = op.arity();
        if args.len() < minimum || maximum.is_some_and(|maximum| args.len() > maximum) {
            return Err("abstract BV arity".into());
        }
        let sorts = args
            .iter()
            .map(|a| match a.sort {
                Sort::Bool => Ok(crate::elaboration::bv_syntax::Sort::Bool),
                Sort::Bits(w) => {
                    crate::elaboration::bv_syntax::Sort::bits(w).ok_or("abstract BV width")
                }
                _ => Err("abstract non-BV operand"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let sort = match op
            .result(&sorts)
            .map_err(|e| format!("abstract BV types: {e:?}"))?
        {
            crate::elaboration::bv_syntax::Sort::Bool => Sort::Bool,
            crate::elaboration::bv_syntax::Sort::BitVector(w) if w.get() <= 128 => {
                Sort::Bits(w.get())
            }
            _ => return Err("abstract BV result width".into()),
        };
        let terms = args
            .iter()
            .map(Typed::term)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Typed {
            sort,
            term: Some(self.op(op, &terms)?),
            value: None,
        })
    }
    fn term(
        &mut self,
        mut expr: &SExpr,
        locals: &HashMap<String, Typed>,
        depth: usize,
    ) -> Result<Typed, String> {
        let mut scope: Option<HashMap<String, Typed>> = None;
        loop {
            self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            if depth >= MAX_DEPTH {
                return Err("abstract FP depth".into());
            }
            let SExprKind::List(xs) = &expr.kind else {
                break;
            };
            let head = xs.first().ok_or("empty abstract term")?;
            if reserved(head, "!") && xs.len() >= 2 {
                expr = &xs[1];
                continue;
            }
            if !reserved(head, "let") || xs.len() != 3 {
                break;
            }
            if scope.is_none() {
                let mut next = HashMap::new();
                for (name, value) in locals {
                    self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                    next.insert(name.clone(), value.clone());
                }
                scope = Some(next);
            }
            let mut bindings = Vec::new();
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("abstract let".into());
                }
                let value = self.term(&pair[1], scope.as_ref().unwrap(), depth + 1)?;
                bindings.push((symbol(&pair[0])?.to_owned(), value));
            }
            scope.as_mut().unwrap().extend(bindings);
            expr = &xs[2];
        }
        self.term_inner(expr, scope.as_ref().unwrap_or(locals), depth)
    }
    fn term_inner(
        &mut self,
        expr: &SExpr,
        locals: &HashMap<String, Typed>,
        depth: usize,
    ) -> Result<Typed, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if depth >= MAX_DEPTH {
            return Err("abstract FP depth".into());
        }
        let source = self.source;
        if let Some(name) = atom(expr) {
            if let Some(value) = locals
                .get(name)
                .or_else(|| self.symbols.get(name))
                .or_else(|| self.nullary.get(name))
            {
                return Ok(value.clone());
            }
            if let Some(function) = source.env.functions.get(name) {
                if !function.parameters.is_empty() {
                    return Err("abstract function arity".into());
                }
                let value = self.term(&function.body, &HashMap::new(), depth + 1)?;
                if value.sort != function.result {
                    return Err("abstract function result".into());
                }
                self.nullary.insert(name.into(), value.clone());
                return Ok(value);
            }
        }
        let SExprKind::List(xs) = &expr.kind else {
            return self.literal(self.source.env.eval(expr, &HashMap::new(), self.control)?);
        };
        let head = xs.first().ok_or("empty abstract term")?;
        if reserved(head, "_") {
            return self.literal(self.source.env.eval(expr, &HashMap::new(), self.control)?);
        }
        let args = xs[1..]
            .iter()
            .map(|x| self.term(x, locals, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(function) = atom(head).and_then(|n| source.env.functions.get(n)) {
            if args.len() != function.parameters.len()
                || args
                    .iter()
                    .zip(&function.parameters)
                    .any(|(a, (_, s))| a.sort != *s)
            {
                return Err("abstract function arguments".into());
            }
            let mut locals = HashMap::new();
            for ((name, _), value) in function.parameters.iter().zip(args) {
                self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                locals.insert(name.clone(), value);
            }
            let value = self.term(&function.body, &locals, depth + 1)?;
            if value.sort != function.result {
                return Err("abstract function result".into());
            }
            return Ok(value);
        }
        if let Some(values) = args
            .iter()
            .map(|a| a.value.clone())
            .collect::<Option<Vec<_>>>()
        {
            if let Ok(value) = constant_call(&self.source.env, head, values, self.control) {
                return self.literal(value);
            }
            self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        }
        if let Some(name) = atom(head) {
            return self.apply(name, &args);
        }
        let indexed = items(head)?;
        if !indexed.first().is_some_and(|x| reserved(x, "_")) {
            return Err("abstract indexed operator".into());
        }
        let name = indexed
            .get(1)
            .and_then(atom)
            .ok_or("abstract operator name")?;
        let index = |i| {
            indexed
                .get(i)
                .ok_or("abstract index".to_string())
                .and_then(super::super::numeral)
        };
        if matches!(name, "to_fp" | "to_fp_unsigned") && indexed.len() == 4 {
            let f = Format::new(index(2)?, index(3)?)?;
            if let [a] = args.as_slice() {
                if name == "to_fp" && a.sort == Sort::Bits(f.width()) {
                    return Ok(Typed {
                        sort: Sort::Float(f),
                        term: a.term,
                        value: None,
                    });
                }
            }
            if let [mode, a] = args.as_slice() {
                if mode.sort != Sort::Rounding {
                    return Err("abstract rounding argument".into());
                }
                if name == "to_fp" {
                    if let Some(value @ Value::Real(_)) = &a.value {
                        let mut rounded = Vec::new();
                        for rounding in 0..5 {
                            let value = constant_call(
                                &self.source.env,
                                head,
                                vec![Value::Rounding(rounding), value.clone()],
                                self.control,
                            )?;
                            rounded.push(self.literal(value)?.term()?);
                        }
                        let mut term = rounded[4];
                        for rounding in (0..4).rev() {
                            let tag = self.bits(rounding as u128, 3)?;
                            let selected = self.op(Op::Equal, &[mode.term()?, tag])?;
                            term = self.op(Op::Ite, &[selected, rounded[rounding], term])?;
                        }
                        return Ok(Typed {
                            sort: Sort::Float(f),
                            term: Some(term),
                            value: None,
                        });
                    }
                }
                if matches!(a.sort, Sort::Bits(_)) {
                    if self.refined
                        && a.sort.width().unwrap() <= 64
                        && f.precision <= 64
                        && (a.sort.width().unwrap() > f.precision
                            || f.bias() < a.sort.width().unwrap() as i32)
                    {
                        return self.converted(name, Sort::Float(f), mode, a);
                    }
                    return self.integer_conversion(f, a, name == "to_fp_unsigned");
                }
                if let Sort::Float(from) = a.sort {
                    if name == "to_fp" {
                        return self.float_conversion(from, f, mode, a);
                    }
                }
            }
            return Err("abstract FP conversion".into());
        }
        if matches!(name, "fp.to_sbv" | "fp.to_ubv") && indexed.len() == 3 {
            let width = index(2)?;
            if !(1..=128).contains(&width)
                || !matches!(args.as_slice(), [a,b] if a.sort==Sort::Rounding && matches!(b.sort,Sort::Float(_)))
            {
                return Err("abstract integer conversion".into());
            }
            if self.refined
                && width <= 64
                && matches!(args[1].sort, Sort::Float(f) if f.precision <= 64)
            {
                return self.converted(name, Sort::Bits(width), &args[0], &args[1]);
            }
            return self.fresh(Sort::Bits(width));
        }
        let op = match (name, indexed.len()) {
            ("extract", 4) => Op::Extract(index(2)?, index(3)?),
            ("zero_extend", 3) => Op::ZeroExtend(index(2)?),
            ("sign_extend", 3) => Op::SignExtend(index(2)?),
            ("repeat", 3) => Op::Repeat(index(2)?),
            ("rotate_left", 3) => Op::RotateLeft(index(2)?),
            ("rotate_right", 3) => Op::RotateRight(index(2)?),
            _ => return Err("abstract indexed BV operation".into()),
        };
        self.bv(op, &args)
    }
    fn apply(&mut self, name: &str, args: &[Typed]) -> Result<Typed, String> {
        if !self.refined {
            return self.apply_inner(name, args);
        }
        let mut key = args
            .iter()
            .map(|a| Ok((a.sort, a.term()?)))
            .collect::<Result<Vec<_>, String>>()?;
        if matches!((name, args.len()), ("fp.add" | "fp.mul", 3) | ("fp.fma", 4))
            && matches!(key[1].0, Sort::Float(_))
            && key[1].0 == key[2].0
            && key[1].1.identity_key() > key[2].1.identity_key()
        {
            key.swap(1, 2);
        }
        let key = (name.to_owned(), key);
        if let Some(value) = self.applications.get(&key) {
            return Ok(value.clone());
        }
        let value = self.apply_inner(name, args)?;
        if name == "fp.add" && !self.exact {
            self.remember_add(args, &value);
        } else if name == "fp.sub" && !self.exact {
            self.relate_subtraction(args, &value)?;
        }
        self.applications.insert(key, value.clone());
        Ok(value)
    }
    fn apply_inner(&mut self, name: &str, args: &[Typed]) -> Result<Typed, String> {
        if matches!(name, "=" | "distinct") && args.len() >= 2 {
            let mut pairs = Vec::new();
            for i in 0..args.len() {
                for j in i + 1..args.len() {
                    let eq = self.equal(&args[i], &args[j], false)?;
                    pairs.push(if name == "distinct" {
                        self.op(Op::Not, &[eq])?
                    } else {
                        eq
                    });
                }
            }
            let term = self.and(&pairs)?;
            return Ok(Typed {
                sort: Sort::Bool,
                term: Some(term),
                value: None,
            });
        }
        if name == "ite" {
            if let [c, a, b] = args {
                if c.sort == Sort::Bool && a.sort == b.sort {
                    let term = self.op(Op::Ite, &[c.term()?, a.term()?, b.term()?])?;
                    return Ok(Typed {
                        sort: a.sort,
                        term: Some(term),
                        value: None,
                    });
                }
            }
            return Err("abstract ite types".into());
        }
        if matches!(name, "select" | "store") {
            if let Some(array) = args.first() {
                if let Some((index, element)) = array.sort.array_parts() {
                    if args.get(1).is_some_and(|a| a.sort == Sort::Bits(index))
                        && ((name == "select" && args.len() == 2)
                            || (name == "store" && args.len() == 3 && args[2].sort == element))
                    {
                        let native = self
                            .session
                            .term_sort(array.term()?)
                            .map_err(|e| format!("abstract array type: {e:?}"))?;
                        let declaration = self
                            .session
                            .array_operator(name, native)
                            .ok_or("abstract array operation")?;
                        let mut terms = args
                            .iter()
                            .map(Typed::term)
                            .collect::<Result<Vec<_>, _>>()?;
                        if name == "store" {
                            terms[2] = self.pack_element(element, terms[2])?;
                        }
                        let term = self
                            .session
                            .apply(declaration, &terms)
                            .map_err(|e| format!("abstract array application: {e:?}"))?;
                        let term = if name == "select" && element == Sort::Bool {
                            let one = self.bits(1, 1)?;
                            self.op(Op::Equal, &[term, one])?
                        } else {
                            term
                        };
                        return Ok(Typed {
                            sort: if name == "select" {
                                element
                            } else {
                                array.sort
                            },
                            term: Some(term),
                            value: None,
                        });
                    }
                }
            }
            return Err("abstract array arguments".into());
        }
        if name == "fp" {
            if let [s, e, m] = args {
                if let (Sort::Bits(1), Sort::Bits(ew), Sort::Bits(mw)) = (s.sort, e.sort, m.sort) {
                    let f = Format::new(ew, mw + 1)?;
                    let em = self.op(Op::Concat, &[e.term()?, m.term()?])?;
                    let term = self.op(Op::Concat, &[s.term()?, em])?;
                    return Ok(Typed {
                        sort: Sort::Float(f),
                        term: Some(term),
                        value: None,
                    });
                }
            }
            return Err("abstract FP triple".into());
        }
        if let [a] = args {
            if let Sort::Float(f) = a.sort {
                if matches!(name, "fp.neg" | "fp.abs") {
                    let mask = self.bits(
                        if name == "fp.neg" {
                            1u128 << (f.width() - 1)
                        } else {
                            (1u128 << (f.width() - 1)) - 1
                        },
                        f.width(),
                    )?;
                    let term = self.op(
                        if name == "fp.neg" {
                            Op::XorBits
                        } else {
                            Op::AndBits
                        },
                        &[a.term()?, mask],
                    )?;
                    return Ok(Typed {
                        sort: a.sort,
                        term: Some(term),
                        value: None,
                    });
                }
                if matches!(
                    name,
                    "fp.isNaN"
                        | "fp.isZero"
                        | "fp.isNormal"
                        | "fp.isSubnormal"
                        | "fp.isInfinite"
                        | "fp.isNegative"
                        | "fp.isPositive"
                ) {
                    let term = self.classification(f, a.term()?, name)?;
                    return Ok(Typed {
                        sort: Sort::Bool,
                        term: Some(term),
                        value: None,
                    });
                }
            }
        }
        if name == "fp.eq" {
            if let [a, b] = args {
                if matches!(a.sort, Sort::Float(_)) {
                    let term = self.equal(a, b, true)?;
                    return Ok(Typed {
                        sort: Sort::Bool,
                        term: Some(term),
                        value: None,
                    });
                }
            }
            return Err("abstract FP equality".into());
        }
        if let [mode, a, b] = args {
            if let (Sort::Rounding, Sort::Float(f), Sort::Float(g)) = (mode.sort, a.sort, b.sort) {
                if f == g && matches!(name, "fp.add" | "fp.sub" | "fp.mul" | "fp.div") {
                    if name == "fp.sub"
                        && mode.value == Some(Value::Rounding(0))
                        && a.value == Some(Value::Float(f, 1u128 << (f.width() - 1)))
                    {
                        let mask = self.bits(1u128 << (f.width() - 1), f.width())?;
                        let term = self.op(Op::XorBits, &[b.term()?, mask])?;
                        return Ok(Typed {
                            sort: a.sort,
                            term: Some(term),
                            value: None,
                        });
                    }
                    if self.origins.is_some() && mode.value == Some(Value::Rounding(0)) {
                        if name == "fp.add" {
                            if let Some((source_a, source_b)) = self.promotion_pair(f, a, b) {
                                let Sort::Float(source) = source_a.sort else {
                                    unreachable!();
                                };
                                if f.precision >= 2 * source.precision + 3 {
                                    let result = self.bounded_arithmetic(
                                        name,
                                        mode,
                                        &[a.clone(), b.clone()],
                                    )?;
                                    self.record_origin(
                                        (f, result.term()?),
                                        Origin::Sum(source_a, source_b),
                                    );
                                    return Ok(result);
                                }
                            }
                        } else if name == "fp.div"
                            && b.value == Some(Value::Float(f, 1u128 << (f.width() - 2)))
                        {
                            if let Some(Origin::Sum(source_a, source_b)) =
                                self.origin((f, a.term()?))
                            {
                                let result =
                                    self.bounded_arithmetic(name, mode, &[a.clone(), b.clone()])?;
                                self.record_origin(
                                    (f, result.term()?),
                                    Origin::Average(source_a, source_b),
                                );
                                return Ok(result);
                            }
                        }
                    }
                    if name == "fp.mul" {
                        let promotables = self.promotion_pair(f, a, b);
                        let result =
                            self.bounded_arithmetic(name, mode, &[a.clone(), b.clone()])?;
                        if let Some((source_a, source_b)) = promotables {
                            if let Some(term) = result.term {
                                self.record_origin((f, term), Origin::Product(source_a, source_b));
                            }
                        }
                        return Ok(result);
                    }
                    return self.bounded_arithmetic(name, mode, &[a.clone(), b.clone()]);
                }
            }
        }
        if let [mode, a] = args {
            if mode.sort == Sort::Rounding
                && matches!(a.sort, Sort::Float(_))
                && matches!(name, "fp.sqrt" | "fp.roundToIntegral")
            {
                if name == "fp.sqrt" {
                    return self.bounded_arithmetic(name, mode, std::slice::from_ref(a));
                }
                if self.exact && matches!(a.sort, Sort::Float(f) if f.precision <= 53) {
                    return self.exact_arithmetic(name, mode, std::slice::from_ref(a));
                }
                return self.fresh(a.sort);
            }
        }
        if let [mode, a, b, c] = args {
            if mode.sort == Sort::Rounding
                && matches!(a.sort, Sort::Float(_))
                && a.sort == b.sort
                && a.sort == c.sort
                && name == "fp.fma"
            {
                if self.exact && matches!(a.sort, Sort::Float(f) if f.precision <= 53) {
                    return self.exact_arithmetic(name, mode, &[a.clone(), b.clone(), c.clone()]);
                }
                if self.refined {
                    let Sort::Float(f) = a.sort else {
                        unreachable!()
                    };
                    return self.fused(f, mode, &[a.clone(), b.clone(), c.clone()]);
                }
                return self.fresh(a.sort);
            }
        }
        if let [a, b] = args {
            if let Sort::Float(f) = a.sort {
                if a.sort != b.sort {
                    return Err("abstract FP operand sorts".into());
                }
                if self.refined && matches!(name, "fp.min" | "fp.max") {
                    return self.minimum(f, name, a, b);
                }
                if self.refined && name == "fp.rem" {
                    return self.remainder(f, a, b);
                }
                if matches!(name, "fp.min" | "fp.max" | "fp.rem") {
                    return self.fresh(a.sort);
                }
                if matches!(name, "fp.lt" | "fp.leq" | "fp.gt" | "fp.geq") {
                    if !self.refined {
                        return self.fresh(Sort::Bool);
                    }
                    let (x, y) = if matches!(name, "fp.gt" | "fp.geq") {
                        (b.term()?, a.term()?)
                    } else {
                        (a.term()?, b.term()?)
                    };
                    let mut term = self.less(f, x, y)?;
                    if matches!(name, "fp.leq" | "fp.geq") {
                        let equal = self.equal(a, b, true)?;
                        term = self.op(Op::Or, &[term, equal])?;
                    }
                    match name {
                        "fp.leq" => self.directed_order(f, a, b, false, term)?,
                        "fp.geq" => self.directed_order(f, b, a, false, term)?,
                        "fp.gt" => self.directed_order(f, a, b, true, term)?,
                        "fp.lt" => self.directed_order(f, b, a, true, term)?,
                        _ => unreachable!(),
                    }
                    return Ok(Typed {
                        sort: Sort::Bool,
                        term: Some(term),
                        value: None,
                    });
                }
            }
        }
        self.bv(
            Op::parse(name).ok_or("unsupported abstract operation")?,
            args,
        )
    }
}

pub(crate) fn refute(commands: &[&SExpr], control: &CheckControl) -> Result<bool, String> {
    refute_modes(commands, control, &[(false, false), (true, false)])
}

pub(crate) fn check(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Outcome>, String> {
    Ok(solve_modes(
        commands,
        control,
        &[(false, false), (true, false)],
        Models::Check,
    )?
    .checked)
}

pub(crate) fn propose(
    commands: &[&SExpr],
    control: &CheckControl,
    refined_only: bool,
) -> Result<Vec<String>, String> {
    let modes: &[(bool, bool)] = if refined_only {
        &[(true, false)]
    } else {
        &[(false, false), (true, false)]
    };
    Ok(solve_modes(commands, control, modes, Models::Propose)?.candidates)
}

pub(crate) fn check_exact(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Outcome>, String> {
    Ok(solve_modes(commands, control, &[(true, true)], Models::Check)?.checked)
}

pub(crate) fn check_complete(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Outcome>, String> {
    Ok(solve_modes_inner(
        commands,
        control,
        &[(false, false), (true, false), (true, true)],
        Models::Check,
        false,
    )?
    .checked)
}

/// A search-order hint, independent of model and refutation authority.
/// Narrow scalar inputs keep the native candidate first; arrays and wider
/// bit-vector storage try the checked exact projection first.
pub(crate) fn exact_before_native(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<bool, String> {
    let preparation = control.within_work(MAX_PREPARATION);
    let source = Analysis::read(commands, &preparation)?;
    Ok(source.declarations.iter().any(|(_, sort)| {
        sort.array_parts().is_some() || matches!(sort, Sort::Bits(width) if *width > 32)
    }))
}

pub(crate) fn refute_exact(commands: &[&SExpr], control: &CheckControl) -> Result<bool, String> {
    refute_modes(commands, control, &[(true, true)])
}

fn refute_modes(
    commands: &[&SExpr],
    control: &CheckControl,
    modes: &[(bool, bool)],
) -> Result<bool, String> {
    Ok(matches!(
        solve_modes(commands, control, modes, Models::Ignore)?.checked,
        Some(Outcome::Unsat)
    ))
}

#[derive(Clone, Copy, PartialEq)]
enum Models {
    Ignore,
    Check,
    Propose,
}

#[derive(Default)]
struct Search {
    checked: Option<Outcome>,
    candidates: Vec<String>,
}

fn solve_modes(
    commands: &[&SExpr],
    control: &CheckControl,
    modes: &[(bool, bool)],
    models: Models,
) -> Result<Search, String> {
    solve_modes_inner(commands, control, modes, models, true)
}

fn solve_modes_inner(
    commands: &[&SExpr],
    control: &CheckControl,
    modes: &[(bool, bool)],
    models: Models,
    require_fp: bool,
) -> Result<Search, String> {
    let mut result = Search::default();
    let preparation = control.within_work(MAX_PREPARATION);
    let source = Analysis::read(commands, &preparation)?;
    if require_fp
        && !super::has_fp(commands, &preparation)?
        && !source
            .declarations
            .iter()
            .any(|(_, sort)| matches!(sort, Sort::Float(_) | Sort::FloatArray(_, _)))
    {
        return Ok(result);
    }
    #[cfg(test)]
    let evidence_fault = EVIDENCE_FAULT.with(|fault| fault.take());
    for &(refined, exact) in modes {
        let mut projection = Projection::new(&source, &preparation)?;
        projection.refined = refined;
        projection.exact = exact;
        for assertion in &source.assertions {
            let root = projection.term(assertion, &HashMap::new(), 0)?;
            if root.sort != Sort::Bool {
                return Err("abstract assertion sort".into());
            }
            projection
                .session
                .assert(root.term()?, None)
                .map_err(|e| format!("abstract BV assertion: {e:?}"))?;
        }
        preparation.poll().map_err(|e| format!("stopped: {e:?}"))?;
        #[allow(
            clippy::disallowed_methods,
            reason = "L: bounded untimed projection check fallback; explicit caller deadlines use remaining time"
        )]
        let status = projection
            .session
            .check(
                &[],
                CheckLimits {
                    timeout: Some(
                        control
                            .remaining()
                            .unwrap_or(std::time::Duration::from_secs(1)),
                    ),
                    cancellation: control.cancellation(),
                },
            )
            .map_err(|e| format!("abstract BV check: {e:?}"))?;
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let level = projection.session.unsat_evidence_level();
        #[cfg(test)]
        let level = evidence_fault.or(level);
        if status == CheckStatus::Unsat
            && level.is_some_and(|level| level.satisfies(UnsatEvidenceLevel::Lemma))
        {
            result.checked = Some(Outcome::Unsat);
            return Ok(result);
        }
        if models != Models::Ignore && status == CheckStatus::Sat {
            if let Ok(printed) = projection.model() {
                if models == Models::Propose {
                    result.candidates.push(printed);
                    return Ok(result);
                }
                if let Ok(env) = super::super::judge(commands, &printed, control) {
                    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                    result.checked = Some(Outcome::Sat(printed, Box::new(env)));
                    return Ok(result);
                }
                if let Ok(Some((printed, env))) =
                    super::super::quantified::repair_candidate(commands, &printed, control)
                {
                    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                    result.checked = Some(Outcome::Sat(printed, Box::new(env)));
                    return Ok(result);
                }
            }
        }
    }
    Ok(result)
}

impl Projection<'_> {
    fn model(&self) -> Result<String, String> {
        let handle = self
            .session
            .current_model_handle()
            .ok_or("missing abstract model")?;
        let mut arrays = if self
            .source
            .declarations
            .iter()
            .any(|(_, sort)| sort.array_parts().is_some())
        {
            let text = self
                .session
                .serialize_model(handle)
                .map_err(|e| format!("abstract array model: {e:?}"))?;
            super::super::model_values(&text, self.control)?
        } else {
            HashMap::new()
        };
        let mut printed = String::from("(");
        for (ordinal, (name, sort)) in self.source.declarations.iter().enumerate() {
            self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let value = if sort.array_parts().is_some() {
                let Value::Array(array) = arrays
                    .remove(&format!("@fp-cert{ordinal}"))
                    .ok_or("missing abstract array value")?
                else {
                    return Err("invalid abstract array value".into());
                };
                Value::Array(array.decode(*sort)?)
            } else {
                let term = self
                    .symbols
                    .get(name)
                    .ok_or("missing abstract constant")?
                    .term()?;
                let value = self
                    .session
                    .get_value(handle, term)
                    .map_err(|e| format!("abstract model value: {e:?}"))?;
                let text = self
                    .session
                    .serialize_value(handle, value)
                    .map_err(|e| format!("abstract model serialization: {e:?}"))?;
                Value::decoded(*sort, &text, self.control)?
            };
            printed.push_str(&format!(
                "\n (define-fun |{name}| () {} {})",
                sort.text(),
                value.text()
            ));
        }
        printed.push_str("\n)");
        Ok(printed)
    }
}

mod bounded;
mod directed;
mod exact;

#[cfg(test)]
mod tests;
