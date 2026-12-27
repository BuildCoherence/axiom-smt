use std::collections::HashMap;

use rug::{ops::Pow, Integer, Rational};

use crate::check_control::CheckControl;
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
use crate::term::floating_point::{
    Format, Sort, MAX_REAL_LITERAL_CHARS, REAL_NUMERATOR_BITS, ROUNDING_NAMES,
};

mod array;
pub(crate) mod constant_functions;
pub(crate) mod finite;
pub(crate) mod nested;
mod number;
pub(crate) mod quantified;
use array::{Array, Nested};
use number::Float;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Value {
    Boolean(bool),
    Real(Rational),
    Bits(u32, Integer),
    Float(Format, u128),
    Rounding(u8),
    Array(Array),
    /// Boxed: a nested array is rare and would widen every value.
    Nested(Box<Nested>),
}

impl Value {
    fn sort(&self) -> Sort {
        match self {
            Self::Boolean(_) => Sort::Bool,
            Self::Real(_) => Sort::Real,
            Self::Bits(w, _) => Sort::Bits(*w),
            Self::Float(f, _) => Sort::Float(*f),
            Self::Rounding(_) => Sort::Rounding,
            Self::Array(a) => a.sort(),
            Self::Nested(a) => a.sort(),
        }
    }
    pub(crate) fn text(&self) -> String {
        match self {
            Self::Boolean(v) => v.to_string(),
            Self::Real(v) => {
                let n = v.numer().clone().abs();
                let magnitude = if v.denom() == &1 {
                    format!("{n}.0")
                } else {
                    format!("(/ {n}.0 {}.0)", v.denom())
                };
                if v < &0 {
                    format!("(- {magnitude})")
                } else {
                    magnitude
                }
            }
            Self::Rounding(r) => ROUNDING_NAMES[*r as usize].into(),
            Self::Bits(w, v) => format!("(_ bv{v} {w})"),
            Self::Array(a) => a.text(),
            Self::Nested(a) => a.text(),
            Self::Float(f, bits) => {
                let sign = bits >> (f.width() - 1);
                let exponent = (bits >> (f.precision - 1)) & ((1 << f.exponent) - 1);
                let fraction = bits & ((1 << (f.precision - 1)) - 1);
                format!(
                    "(fp #b{sign} #b{exponent:0ew$b} #b{fraction:0pw$b})",
                    ew = f.exponent as usize,
                    pw = (f.precision - 1) as usize
                )
            }
        }
    }
    pub(crate) fn decoded(sort: Sort, text: &str, control: &CheckControl) -> Result<Self, String> {
        let forms = parse(text)?;
        if forms.len() != 1 {
            return Err("invalid BV model value".into());
        }
        let value = Environment::default().eval(&forms[0], &HashMap::new(), control)?;
        match (sort, value) {
            (Sort::Bool, v @ Self::Boolean(_)) | (Sort::Bits(_), v @ Self::Bits(_, _))
                if v.sort() == sort =>
            {
                Ok(v)
            }
            (sort, Self::Array(array)) if sort.array_parts().is_some() => {
                Ok(Self::Array(array.decode(sort)?))
            }
            (sort, Self::Nested(nested)) if nested.sort() == sort => Ok(Self::Nested(nested)),
            (Sort::Float(f), Self::Bits(w, v)) if w == f.width() => Ok(Self::Float(
                f,
                v.to_u128().ok_or("FP model value too wide")?,
            )),
            (Sort::Real, Self::Bits(width, v)) if width == 2 * REAL_NUMERATOR_BITS => {
                let n = signed(&(v.clone() >> REAL_NUMERATOR_BITS), REAL_NUMERATOR_BITS);
                let d = v & ((Integer::from(1) << REAL_NUMERATOR_BITS) - 1);
                if d == 0 {
                    return Err("zero rational model denominator".into());
                }
                Ok(Self::Real(Rational::from((n, d))))
            }
            (Sort::Rounding, Self::Bits(3, v)) if (0..=4).contains(&v) => {
                Ok(Self::Rounding(v.to_u32().unwrap() as u8))
            }
            _ => Err("BV model decoding sort mismatch".into()),
        }
    }
}

/// A printed model of a script whose nested constants were declared at their flattened sorts,
/// restated over the nested sorts: each such constant's flattened array becomes the nested
/// array it denotes. Only judging the result against the original script makes it a model.
pub(crate) fn unflatten_model(
    printed: &str,
    nested: &[(String, Sort)],
    control: &CheckControl,
) -> Result<String, String> {
    let models = parse(printed)?;
    let [model] = models.as_slice() else {
        return Err("missing printed FP model".into());
    };
    let empty = Environment::default();
    let mut text = String::from("(");
    for form in items(model)? {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(form)?;
        if xs.len() != 5 || atom(&xs[0]) != Some("define-fun") || !items(&xs[2])?.is_empty() {
            return Err("invalid FP model definition".into());
        }
        let name = symbol(&xs[1])?;
        let value = empty.eval(&xs[4], &HashMap::new(), control)?;
        let value = match nested.iter().find(|(n, _)| n == name) {
            Some((_, sort)) => {
                let flattened = sort.flattened().ok_or("nested array sort")?;
                let Value::Array(array) = value else {
                    return Err("flattened nested array value".into());
                };
                Value::Nested(Box::new(Nested::unflatten(
                    &array.decode(flattened)?,
                    *sort,
                )?))
            }
            None => value,
        };
        text.push_str(&format!(
            "\n (define-fun |{name}| () {} {})",
            value.sort().text(),
            value.text()
        ));
    }
    text.push_str("\n)");
    Ok(text)
}

pub(crate) fn parse(text: &str) -> Result<Vec<SExpr>, String> {
    let mut reader = SExprReader::new("fp-model");
    reader
        .feed(text.as_bytes())
        .map_err(|e| format!("model syntax: {e:?}"))?;
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(expr) = reader
        .next_form()
        .map_err(|e| format!("model syntax: {e:?}"))?
    {
        forms.push(expr);
    }
    Ok(forms)
}

pub(crate) fn atom(expr: &SExpr) -> Option<&str> {
    match &expr.kind {
        SExprKind::Atom(t)
            if matches!(
                t.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) =>
        {
            Some(&t.text)
        }
        _ => None,
    }
}
pub(crate) fn reserved(expr: &SExpr, text: &str) -> bool {
    matches!(&expr.kind, SExprKind::Atom(t) if t.kind == TokenKind::Reserved && t.text == text)
}

pub(crate) fn symbol(expr: &SExpr) -> Result<&str, String> {
    match &expr.kind {
        SExprKind::Atom(t)
            if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) =>
        {
            Ok(&t.text)
        }
        _ => Err("expected original identifier".into()),
    }
}

pub(crate) fn items(expr: &SExpr) -> Result<&[SExpr], String> {
    match &expr.kind {
        SExprKind::List(v) => Ok(v),
        _ => Err("expected list".into()),
    }
}
fn numeral(expr: &SExpr) -> Result<u32, String> {
    match &expr.kind {
        SExprKind::Atom(t) if t.kind == TokenKind::Numeral => {
            t.text.parse().map_err(|_| "expected numeral".into())
        }
        _ => Err("expected numeral".into()),
    }
}

fn bounded_width(width: Option<u32>) -> Result<u32, String> {
    width
        .filter(|w| (1..=128).contains(w))
        .ok_or("unsupported original BV width".into())
}

#[derive(Clone)]
struct Function {
    parameters: Vec<(String, Sort)>,
    result: Sort,
    body: SExpr,
}

#[derive(Default)]
pub(crate) struct Environment {
    values: HashMap<String, Value>,
    functions: HashMap<String, Function>,
    aliases: HashMap<String, Sort>,
    quantifiers: Vec<(crate::reader::SourceSpan, Vec<(String, Value)>)>,
    quantified_models: bool,
    quantified_samples: Vec<Value>,
}

impl Environment {
    pub(crate) fn read_sort(&self, expr: &SExpr) -> Result<Sort, String> {
        if let Ok(n) = symbol(expr) {
            return match n {
                "Bool" => Ok(Sort::Bool),
                "Real" => Ok(Sort::Real),
                "RoundingMode" => Ok(Sort::Rounding),
                "Float16" => Ok(Sort::Float(Format::new(5, 11)?)),
                "Float32" => Ok(Sort::Float(Format::new(8, 24)?)),
                "Float64" => Ok(Sort::Float(Format::new(11, 53)?)),
                "Float128" => Ok(Sort::Float(Format::new(15, 113)?)),
                _ => self
                    .aliases
                    .get(n)
                    .copied()
                    .ok_or("unknown original sort".into()),
            };
        }
        let xs = items(expr)?;
        if let [head, index, element] = xs {
            if atom(head) == Some("Array") {
                return match self.read_sort(index)? {
                    Sort::Bits(i) => Sort::array(i, self.read_sort(element)?),
                    _ => Err("original arrays require bit-vector indices".into()),
                };
            }
        }
        if !xs.first().is_some_and(|x| reserved(x, "_")) {
            return Err("unsupported original sort".into());
        }
        match xs.iter().map(atom).collect::<Vec<_>>().as_slice() {
            [Some("_"), Some("FloatingPoint"), _, _] => Ok(Sort::Float(Format::new(
                numeral(&xs[2])?,
                numeral(&xs[3])?,
            )?)),
            [Some("_"), Some("BitVec"), _] => {
                Ok(Sort::Bits(bounded_width(Some(numeral(&xs[2])?))?))
            }
            _ => Err("unsupported original sort".into()),
        }
    }

    pub(crate) fn eval(
        &self,
        expr: &SExpr,
        locals: &HashMap<String, Value>,
        control: &CheckControl,
    ) -> Result<Value, String> {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let SExprKind::Atom(token) = &expr.kind {
            match token.kind {
                TokenKind::Binary | TokenKind::Hexadecimal => {
                    let (radix, factor) = if token.kind == TokenKind::Binary {
                        (2, 1)
                    } else {
                        (16, 4)
                    };
                    let digits = &token.text[2..];
                    let width = u32::try_from(digits.len())
                        .ok()
                        .and_then(|n| n.checked_mul(factor))
                        .filter(|n| (1..=128).contains(n))
                        .ok_or("unsupported bit-vector literal width")?;
                    let value =
                        Integer::from_str_radix(digits, radix).map_err(|_| "invalid BV value")?;
                    return Ok(Value::Bits(width, value));
                }
                TokenKind::Numeral | TokenKind::Decimal => {
                    if token.text.len() > MAX_REAL_LITERAL_CHARS {
                        return Err("original Real literal is too large".into());
                    }
                    let mut numerator = token.text.clone();
                    let scale = numerator
                        .find('.')
                        .map(|point| {
                            let scale = numerator.len() - point - 1;
                            numerator.remove(point);
                            scale
                        })
                        .unwrap_or(0);
                    let n = Integer::from_str_radix(&numerator, 10)
                        .map_err(|_| "invalid original Real literal")?;
                    return Ok(Value::Real(Rational::from((
                        n,
                        Integer::from(10).pow(scale as u32),
                    ))));
                }
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {}
                _ => return Err("unsupported original atom".into()),
            }
        }
        if let Some(n) = atom(expr) {
            if let Some(value) = locals.get(n).or_else(|| self.values.get(n)) {
                return Ok(value.clone());
            }
            if self.functions.contains_key(n) {
                return self.call(n, &[], control);
            }
            let rounding = match n {
                "RNE" | "roundNearestTiesToEven" => Some(0),
                "RNA" | "roundNearestTiesToAway" => Some(1),
                "RTP" | "roundTowardPositive" => Some(2),
                "RTN" | "roundTowardNegative" => Some(3),
                "RTZ" | "roundTowardZero" => Some(4),
                _ => None,
            };
            if let Some(r) = rounding {
                return Ok(Value::Rounding(r));
            }
            if n == "true" || n == "false" {
                return Ok(Value::Boolean(n == "true"));
            }
            return Err(format!("unknown original symbol {n}"));
        }
        let xs = items(expr)?;
        let Some(head) = xs.first() else {
            return Err("empty original term".into());
        };
        if reserved(head, "exists") || reserved(head, "forall") {
            let assigned = self.quantifiers.iter().find(|(span, _)| span == &expr.span);
            let Some((_, bindings)) = assigned else {
                if self.quantified_models {
                    return quantified::evaluate(self, expr, locals, control).map(Value::Boolean);
                }
                return Err("missing original quantifier witnesses".into());
            };
            let mut next = locals.clone();
            next.extend(bindings.iter().cloned());
            let value = self.eval(&xs[2], &next, control)?;
            if value != Value::Boolean(reserved(head, "exists")) {
                return Err("original quantifier witness does not establish its polarity".into());
            }
            return Ok(value);
        }
        if reserved(head, "let") {
            if xs.len() != 3 {
                return Err("invalid original let".into());
            }
            let mut next = locals.clone();
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid original binding".into());
                }
                next.insert(
                    symbol(&pair[0])?.into(),
                    self.eval(&pair[1], locals, control)?,
                );
            }
            return self.eval(&xs[2], &next, control);
        }
        if reserved(head, "!") && xs.len() >= 2 {
            return self.eval(&xs[1], locals, control);
        }
        if reserved(head, "_") {
            if xs.len() == 3 {
                if let Some(n) = atom(&xs[1]).and_then(|s| s.strip_prefix("bv")) {
                    let w = numeral(&xs[2])?;
                    bounded_width(Some(w))?;
                    let value = Integer::from_str_radix(n, 10).map_err(|_| "invalid BV numeral")?;
                    return Ok(Value::Bits(w, value & ((Integer::from(1) << w) - 1)));
                }
            }
            if xs.len() == 4 {
                let f = Format::new(numeral(&xs[2])?, numeral(&xs[3])?)?;
                let n = atom(&xs[1]).ok_or("invalid FP value")?;
                if matches!(n, "+zero" | "-zero" | "+oo" | "-oo" | "NaN") {
                    let value = Float::special(f, n);
                    return Ok(Value::Float(f, value.bits));
                }
            }
            return Err("unsupported original value".into());
        }
        let args = xs[1..]
            .iter()
            .map(|x| self.eval(x, locals, control))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(n) = atom(head) {
            if self.functions.contains_key(n) {
                return self.call(n, &args, control);
            }
            if matches!(n, "bvadd" | "bvmul" | "bvand" | "bvor" | "bvxor") && args.len() >= 2 {
                let mut result = args[0].clone();
                for value in &args[1..] {
                    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                    result = evaluate_bv(n, &[result, value.clone()])?;
                }
                return Ok(result);
            }
            return apply(n, &args);
        }
        let indexed = items(head)?;
        if let [qualifier, operator, sort] = indexed {
            if reserved(qualifier, "as") && atom(operator) == Some("const") {
                let constant = self.read_sort(sort)?;
                if let (Some((index, inner)), [Value::Array(default)]) =
                    (constant.nested_parts(), args.as_slice())
                {
                    if default.sort() == inner {
                        return Ok(Value::Nested(Box::new(Nested {
                            index,
                            default: default.clone(),
                            rows: Default::default(),
                        })));
                    }
                }
                if let (Some((index, element)), [default]) =
                    (constant.array_parts(), args.as_slice())
                {
                    return Ok(Value::Array(Array {
                        index,
                        element,
                        default: Array::pack(element, default)?,
                        rows: Default::default(),
                    }));
                }
                return Err("invalid original constant array".into());
            }
        }
        if !indexed.first().is_some_and(|x| reserved(x, "_")) || indexed.len() < 3 {
            return Err("unsupported original operator".into());
        }
        let n = atom(&indexed[1]).ok_or("missing indexed operator")?;
        if matches!(n, "to_fp" | "to_fp_unsigned") && indexed.len() == 4 {
            let f = Format::new(numeral(&indexed[2])?, numeral(&indexed[3])?)?;
            let value = match args.as_slice() {
                [Value::Bits(w, bits)] if n == "to_fp" && *w == f.width() => Float {
                    format: f,
                    bits: bits.to_u128().ok_or("FP bit pattern too wide")?,
                },
                [Value::Rounding(rm), Value::Float(old, bits)] if n == "to_fp" => Float {
                    format: *old,
                    bits: *bits,
                }
                .convert(f, *rm)?,
                [Value::Rounding(rm), Value::Bits(w, bits)] => {
                    let mut number = bits.clone();
                    if n == "to_fp" && bits.get_bit(*w - 1) {
                        number -= Integer::from(1) << *w;
                    }
                    Float::round(f, *rm, Rational::from(number), false)?
                }
                [Value::Rounding(rm), Value::Real(value)] if n == "to_fp" => {
                    Float::round(f, *rm, value.clone(), false)?
                }
                _ => return Err("unsupported original conversion".into()),
            };
            return Ok(Value::Float(f, value.bits));
        }
        if matches!(n, "fp.to_sbv" | "fp.to_ubv") && indexed.len() == 3 {
            let width = bounded_width(Some(numeral(&indexed[2])?))?;
            let [Value::Rounding(rm), Value::Float(format, bits)] = args.as_slice() else {
                return Err("original FP integer conversion arguments".into());
            };
            let value = Float {
                format: *format,
                bits: *bits,
            }
            .round_integer(*rm)?;
            let signed = n == "fp.to_sbv";
            let limit = Integer::from(1) << (width - u32::from(signed));
            let lower = if signed {
                -limit.clone()
            } else {
                Integer::from(0)
            };
            if value < lower || value >= limit {
                return Err("out-of-range FP integer conversion".into());
            }
            return Ok(Value::Bits(
                width,
                value & ((Integer::from(1) << width) - 1),
            ));
        }
        indexed_bv(n, &indexed[2..], &args)
    }

    fn call(&self, n: &str, args: &[Value], control: &CheckControl) -> Result<Value, String> {
        let f = &self.functions[n];
        if f.parameters.len() != args.len()
            || f.parameters
                .iter()
                .zip(args)
                .any(|((_, s), v)| *s != v.sort())
        {
            return Err("original function arguments".into());
        }
        let locals = f
            .parameters
            .iter()
            .zip(args)
            .map(|((n, _), v)| (n.clone(), v.clone()))
            .collect();
        let value = self.eval(&f.body, &locals, control)?;
        if value.sort() != f.result {
            return Err("original function result".into());
        }
        Ok(value)
    }
}

fn equal(a: &Value, b: &Value, ieee: bool) -> bool {
    match (a, b) {
        (Value::Array(a), Value::Array(b)) => a.equal(b),
        (Value::Nested(a), Value::Nested(b)) => a.equal(b),
        (Value::Float(f, a), Value::Float(g, b)) if f == g => Float {
            format: *f,
            bits: *a,
        }
        .equal(
            Float {
                format: *g,
                bits: *b,
            },
            ieee,
        ),
        _ => a == b,
    }
}

fn apply(n: &str, args: &[Value]) -> Result<Value, String> {
    if args.first().is_some_and(|v| matches!(v, Value::Real(_)))
        && matches!(n, "+" | "-" | "*" | "/" | "<" | "<=" | ">" | ">=")
    {
        let values = args
            .iter()
            .map(|v| {
                if let Value::Real(r) = v {
                    Ok(r.clone())
                } else {
                    Err("original Real operand")
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        if matches!(n, "<" | "<=" | ">" | ">=") {
            if values.len() < 2 {
                return Err("original Real comparison arity".into());
            }
            return Ok(Value::Boolean(values.windows(2).all(|v| match n {
                "<" => v[0] < v[1],
                "<=" => v[0] <= v[1],
                ">" => v[0] > v[1],
                _ => v[0] >= v[1],
            })));
        }
        if values.len() == 1 && n == "-" {
            return Ok(Value::Real(-values[0].clone()));
        }
        if values.len() < 2 {
            return Err("original Real arithmetic arity".into());
        }
        let mut value = values[0].clone();
        for next in &values[1..] {
            match n {
                "+" => value += next,
                "-" => value -= next,
                "*" => value *= next,
                "/" if next != &0 => value /= next,
                "/" => return Err("underspecified Real division by zero".into()),
                _ => unreachable!(),
            }
        }
        return Ok(Value::Real(value));
    }
    if matches!(n, "select" | "store") {
        match (n, args) {
            ("select", [Value::Array(a), Value::Bits(width, index)]) if *width == a.index => {
                return Ok(a.value(a.select(index)));
            }
            ("select", [Value::Nested(a), Value::Bits(width, index)]) if *width == a.index => {
                return Ok(Value::Array(a.select(index).clone()));
            }
            ("store", [Value::Nested(a), Value::Bits(width, index), Value::Array(row)])
                if *width == a.index && row.sort() == a.default.sort() =>
            {
                let mut result = a.clone();
                result.rows.insert(index.clone(), row.clone());
                return Ok(Value::Nested(result));
            }
            ("store", [Value::Array(a), Value::Bits(iw, index), value])
                if *iw == a.index && value.sort() == a.element =>
            {
                let mut result = a.clone();
                result
                    .rows
                    .insert(index.clone(), Array::pack(a.element, value)?);
                return Ok(Value::Array(result));
            }
            _ => return Err("invalid original array operation".into()),
        }
    }
    if n == "fp" {
        if let [Value::Bits(1, s), Value::Bits(e, x), Value::Bits(p, m)] = args {
            let f = Format::new(*e, p + 1)?;
            let bits = (s.clone() << (e + p)) | (x.clone() << *p) | m;
            return Ok(Value::Float(f, bits.to_u128().ok_or("FP triple too wide")?));
        }
        return Err("invalid original FP triple".into());
    }
    if n == "ite" {
        if let [Value::Boolean(c), a, b] = args {
            if a.sort() == b.sort() {
                return Ok(if *c { a } else { b }.clone());
            }
        }
        return Err("invalid original ite".into());
    }
    if matches!(n, "=" | "distinct") {
        if args.len() < 2 || args.iter().any(|v| v.sort() != args[0].sort()) {
            return Err("invalid original equality".into());
        }
        let mut result = true;
        for i in 0..args.len() {
            for j in i + 1..args.len() {
                result &= equal(&args[i], &args[j], false) == (n == "=");
            }
        }
        return Ok(Value::Boolean(result));
    }
    if matches!(n, "not" | "and" | "or" | "xor" | "=>") {
        let a = args
            .iter()
            .map(|v| {
                if let Value::Boolean(b) = v {
                    Ok(*b)
                } else {
                    Err("original Boolean operand")
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let result = match n {
            "not" if a.len() == 1 => !a[0],
            "and" => a.iter().all(|v| *v),
            "or" => a.iter().any(|v| *v),
            "xor" if a.len() >= 2 => a.iter().fold(false, |a, b| a ^ b),
            "=>" if a.len() >= 2 => a[..a.len() - 1].iter().any(|v| !v) || a[a.len() - 1],
            _ => return Err("original Boolean arity".into()),
        };
        return Ok(Value::Boolean(result));
    }
    if let Some(Value::Float(f, bits)) = args.first() {
        let a = Float {
            format: *f,
            bits: *bits,
        };
        if args.len() == 1 {
            let result = match n {
                "fp.isNaN" => a.nan(),
                "fp.isInfinite" => a.inf(),
                "fp.isZero" => a.zero(),
                "fp.isNormal" => a.normal(),
                "fp.isSubnormal" => a.subnormal(),
                "fp.isPositive" => !a.nan() && !a.sign(),
                "fp.isNegative" => !a.nan() && a.sign(),
                "fp.to_real" if !a.nan() && !a.inf() => return Ok(Value::Real(a.rational())),
                "fp.abs" => return Ok(Value::Float(*f, a.abs().bits)),
                "fp.neg" => return Ok(Value::Float(*f, a.neg().bits)),
                _ => return Err("unsupported original FP unary operator".into()),
            };
            return Ok(Value::Boolean(result));
        }
        if let [_, Value::Float(g, other)] = args {
            if f != g {
                return Err("original FP sort mismatch".into());
            }
            let b = Float {
                format: *g,
                bits: *other,
            };
            let cmp = a.compare(b);
            use std::cmp::Ordering::{Equal, Greater, Less};
            let result = match n {
                "fp.eq" => a.equal(b, true),
                "fp.lt" => cmp == Some(Less),
                "fp.leq" => matches!(cmp, Some(Less | Equal)),
                "fp.gt" => cmp == Some(Greater),
                "fp.geq" => matches!(cmp, Some(Greater | Equal)),
                "fp.rem" => return Ok(Value::Float(*f, a.remainder(b)?.bits)),
                "fp.min" | "fp.max" => {
                    if a.nan() {
                        return Ok(args[1].clone());
                    }
                    if b.nan() {
                        return Ok(args[0].clone());
                    }
                    if a.zero() && b.zero() && a.sign() != b.sign() {
                        return Err("underspecified min/max signed zero".into());
                    }
                    return Ok(if (n == "fp.min" && cmp == Some(Less))
                        || (n == "fp.max" && cmp == Some(Greater))
                    {
                        &args[0]
                    } else {
                        &args[1]
                    }
                    .clone());
                }
                _ => return Err("unsupported original FP binary operator".into()),
            };
            return Ok(Value::Boolean(result));
        }
    }
    if let [Value::Rounding(rm), Value::Float(f, x)] = args {
        let a = Float {
            format: *f,
            bits: *x,
        };
        let result = match n {
            "fp.sqrt" => a.sqrt(*rm)?,
            "fp.roundToIntegral" => a.round_integral(*rm)?,
            _ => return Err("unsupported original rounded FP unary operator".into()),
        };
        return Ok(Value::Float(*f, result.bits));
    }
    if let [Value::Rounding(rm), Value::Float(f, x), Value::Float(g, y)] = args {
        let result = Float {
            format: *f,
            bits: *x,
        }
        .arithmetic(
            n,
            *rm,
            Float {
                format: *g,
                bits: *y,
            },
        )?;
        return Ok(Value::Float(*f, result.bits));
    }
    if let [Value::Rounding(rm), Value::Float(f, x), Value::Float(g, y), Value::Float(h, z)] = args
    {
        if n == "fp.fma" {
            let result = Float {
                format: *f,
                bits: *x,
            }
            .fma(
                *rm,
                Float {
                    format: *g,
                    bits: *y,
                },
                Float {
                    format: *h,
                    bits: *z,
                },
            )?;
            return Ok(Value::Float(*f, result.bits));
        }
    }
    evaluate_bv(n, args)
}

fn signed(bits: &Integer, width: u32) -> Integer {
    if bits.get_bit(width - 1) {
        bits.clone() - (Integer::from(1) << width)
    } else {
        bits.clone()
    }
}

fn evaluate_bv(n: &str, args: &[Value]) -> Result<Value, String> {
    let Some(Value::Bits(w, a)) = args.first() else {
        return Err("unsupported original operator".into());
    };
    let width = *w;
    let modulus = Integer::from(1) << width;
    let mask: Integer = modulus.clone() - 1;
    if args.len() == 1 {
        return match n {
            "bvnot" => Ok(Value::Bits(width, !a.clone() & mask)),
            "bvneg" => Ok(Value::Bits(width, -a.clone() & mask)),
            _ => Err("unsupported original BV unary operator".into()),
        };
    }
    let [_, Value::Bits(other_width, b)] = args else {
        return Err("original BV arity".into());
    };
    if n == "concat" {
        return Ok(Value::Bits(
            bounded_width(width.checked_add(*other_width))?,
            (a.clone() << *other_width) | b,
        ));
    }
    if *other_width != width {
        return Err("original BV width mismatch".into());
    }
    if matches!(
        n,
        "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge"
    ) {
        let cmp = if n.starts_with("bvs") {
            signed(a, width).cmp(&signed(b, width))
        } else {
            a.cmp(b)
        };
        return Ok(Value::Boolean(match &n[3..] {
            "lt" => cmp.is_lt(),
            "le" => !cmp.is_gt(),
            "gt" => cmp.is_gt(),
            "ge" => !cmp.is_lt(),
            _ => unreachable!(),
        }));
    }
    let result = match n {
        "bvand" => Integer::from(a & b),
        "bvor" => Integer::from(a | b),
        "bvxor" => Integer::from(a ^ b),
        "bvnand" => !Integer::from(a & b),
        "bvnor" => !Integer::from(a | b),
        "bvxnor" => !Integer::from(a ^ b),
        "bvadd" => Integer::from(a + b),
        "bvsub" => Integer::from(a - b),
        "bvmul" => Integer::from(a * b),
        "bvudiv" => {
            if b == &0 {
                mask.clone()
            } else {
                Integer::from(a / b)
            }
        }
        "bvurem" => {
            if b == &0 {
                a.clone()
            } else {
                Integer::from(a % b)
            }
        }
        "bvsdiv" | "bvsrem" | "bvsmod" => {
            let a = signed(a, width);
            let b = signed(b, width);
            if b == 0 {
                if n != "bvsdiv" {
                    a
                } else if a < 0 {
                    Integer::from(1)
                } else {
                    mask.clone()
                }
            } else {
                match n {
                    "bvsdiv" => a / b,
                    "bvsrem" => a % b,
                    "bvsmod" => a.div_rem_floor(b).1,
                    _ => unreachable!(),
                }
            }
        }
        "bvshl" => {
            if b >= &width {
                Integer::from(0)
            } else {
                a.clone() << b.to_u32().unwrap()
            }
        }
        "bvlshr" => {
            if b >= &width {
                Integer::from(0)
            } else {
                a.clone() >> b.to_u32().unwrap()
            }
        }
        "bvashr" => signed(a, width) >> b.to_u32().unwrap_or(width).min(width),
        "bvcomp" => return Ok(Value::Bits(1, Integer::from(a == b))),
        _ => return Err(format!("unsupported original BV operator {n}")),
    };
    Ok(Value::Bits(width, result & mask))
}

fn indexed_bv(n: &str, indices: &[SExpr], args: &[Value]) -> Result<Value, String> {
    let [Value::Bits(width, bits)] = args else {
        return Err("original indexed BV arity".into());
    };
    let index = indices
        .first()
        .map(numeral)
        .transpose()?
        .ok_or("missing BV index")?;
    match (n, indices.len()) {
        ("extract", 2) => {
            let low = numeral(&indices[1])?;
            if low > index || index >= *width {
                return Err("original extract bounds".into());
            }
            let w = index - low + 1;
            Ok(Value::Bits(
                w,
                (bits.clone() >> low) & ((Integer::from(1) << w) - 1),
            ))
        }
        ("zero_extend" | "sign_extend", 1) => {
            let extended = bounded_width(width.checked_add(index))?;
            let value = if n == "zero_extend" {
                bits.clone()
            } else {
                signed(bits, *width) & ((Integer::from(1) << extended) - 1)
            };
            Ok(Value::Bits(extended, value))
        }
        ("repeat", 1) if index > 0 => {
            let repeated = bounded_width(width.checked_mul(index))?;
            let mut result = Integer::from(0);
            for _ in 0..index {
                result = (result << *width) | bits;
            }
            Ok(Value::Bits(repeated, result))
        }
        ("rotate_left" | "rotate_right", 1) => {
            let amount = index % width;
            let left = if n == "rotate_left" {
                amount
            } else {
                (width - amount) % width
            };
            let mask = (Integer::from(1) << *width) - 1;
            Ok(Value::Bits(
                *width,
                ((bits.clone() << left) | (bits.clone() >> (width - left))) & mask,
            ))
        }
        _ => Err("unsupported indexed BV operator".into()),
    }
}

pub(crate) fn model_values(
    printed: &str,
    control: &CheckControl,
) -> Result<HashMap<String, Value>, String> {
    read_model(printed, None, control)
}

fn read_model(
    printed: &str,
    mut functions: Option<&mut HashMap<String, Function>>,
    control: &CheckControl,
) -> Result<HashMap<String, Value>, String> {
    let models = parse(printed)?;
    if models.len() != 1 {
        return Err("missing printed FP model".into());
    }
    let mut model = HashMap::new();
    let empty = Environment::default();
    for form in items(&models[0])? {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(form)?;
        if xs.len() != 5 || atom(&xs[0]) != Some("define-fun") {
            return Err("invalid FP model definition".into());
        }
        let n = symbol(&xs[1])?.to_owned();
        let expected = empty.read_sort(&xs[3])?;
        let params = items(&xs[2])?;
        if !params.is_empty() {
            let map = functions
                .as_deref_mut()
                .ok_or("unexpected FP model function")?;
            let f = constant_functions::read(params, expected, &xs[4], control)?;
            if map.insert(n, f).is_some() {
                return Err("duplicate FP model function".into());
            }
            continue;
        }
        let value = empty.eval(&xs[4], &HashMap::new(), control)?;
        if value.sort() != expected || model.insert(n, value).is_some() {
            return Err("invalid FP model binding".into());
        }
    }
    Ok(model)
}

pub(crate) fn judge(
    commands: &[&SExpr],
    printed: &str,
    control: &CheckControl,
) -> Result<Environment, String> {
    judge_inner(commands, printed, &[], &[], Evaluation::Model, control)
}

enum Evaluation {
    Model,
    Witnesses,
    Flat,
}

/// Eagerly evaluate nullary definitions in declaration order. This avoids
/// recursively replaying a long definition chain at each assertion.
pub(crate) fn judge_flat(
    commands: &[&SExpr],
    printed: &str,
    control: &CheckControl,
) -> Result<Environment, String> {
    judge_inner(commands, printed, &[], &[], Evaluation::Flat, control)
}

fn judge_with_samples(
    commands: &[&SExpr],
    printed: &str,
    samples: &[Value],
    control: &CheckControl,
) -> Result<Environment, String> {
    judge_inner(commands, printed, &[], samples, Evaluation::Model, control)
}

pub(crate) fn printed_model(values: HashMap<String, Value>) -> String {
    let mut entries = values.into_iter().collect::<Vec<_>>();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut printed = String::from("(");
    for (name, value) in entries {
        printed.push_str(&format!(
            "\n (define-fun |{name}| () {} {})",
            value.sort().text(),
            value.text()
        ));
    }
    printed.push_str("\n)");
    printed
}

pub(crate) fn judge_projected_witnesses(
    commands: &[&SExpr],
    printed: &str,
    names: &[String],
    control: &CheckControl,
) -> Result<(String, Environment), String> {
    let mut values = model_values(printed, control)?;
    let witnesses = names
        .iter()
        .map(|name| values.remove(name).ok_or("missing projected witness"))
        .collect::<Result<Vec<_>, _>>()?;
    let printed = printed_model(values);
    let env = judge_with_witnesses(commands, &printed, &witnesses, control)?;
    Ok((printed, env))
}

pub(crate) fn judge_with_witnesses(
    commands: &[&SExpr],
    printed: &str,
    witnesses: &[Value],
    control: &CheckControl,
) -> Result<Environment, String> {
    judge_inner(
        commands,
        printed,
        witnesses,
        &[],
        Evaluation::Witnesses,
        control,
    )
}

fn judge_inner(
    commands: &[&SExpr],
    printed: &str,
    witnesses: &[Value],
    samples: &[Value],
    evaluation: Evaluation,
    control: &CheckControl,
) -> Result<Environment, String> {
    let mut functions = HashMap::new();
    let mut model = read_model(
        printed,
        matches!(evaluation, Evaluation::Model).then_some(&mut functions),
        control,
    )?;
    let mut env = Environment {
        quantified_models: matches!(evaluation, Evaluation::Model),
        quantified_samples: samples.to_vec(),
        ..Environment::default()
    };
    let quantified = !witnesses.is_empty();
    let mut witnesses = witnesses.iter();
    for command in commands {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        let head = xs
            .first()
            .and_then(atom)
            .ok_or("missing original command")?;
        match (head, xs.len()) {
            ("define-sort", 4) if items(&xs[2])?.is_empty() => {
                let value = env.read_sort(&xs[3])?;
                env.aliases.insert(symbol(&xs[1])?.into(), value);
            }
            ("declare-const", 3) | ("declare-fun", 4) => {
                let n = symbol(&xs[1])?;
                let sort = env.read_sort(xs.last().unwrap())?;
                if env.functions.contains_key(n) || env.values.contains_key(n) {
                    return Err("duplicate original FP declaration".into());
                }
                if head == "declare-fun" && !items(&xs[2])?.is_empty() {
                    let f = functions.remove(n).ok_or("missing original FP function")?;
                    let params = items(&xs[2])?;
                    if sort != f.result || params.len() != f.parameters.len() {
                        return Err("original FP function signature".into());
                    }
                    for (arg, (_, expected)) in params.iter().zip(&f.parameters) {
                        if env.read_sort(arg)? != *expected {
                            return Err("original FP function parameter".into());
                        }
                    }
                    env.functions.insert(n.into(), f);
                    continue;
                }
                let value = model.remove(n).ok_or("model missing original constant")?;
                if value.sort() != sort || env.values.insert(n.into(), value).is_some() {
                    return Err("original model sort mismatch".into());
                }
            }
            ("define-fun", 5) => {
                let name = symbol(&xs[1])?;
                if env.values.contains_key(name) || env.functions.contains_key(name) {
                    return Err("duplicate original FP definition".into());
                }
                let mut parameters = Vec::new();
                for param in items(&xs[2])? {
                    let pair = items(param)?;
                    if pair.len() != 2 {
                        return Err("original parameter".into());
                    }
                    parameters.push((symbol(&pair[0])?.into(), env.read_sort(&pair[1])?));
                }
                let result = env.read_sort(&xs[3])?;
                if matches!(evaluation, Evaluation::Flat) {
                    if !parameters.is_empty() {
                        return Err("invalid flat FP definition".into());
                    }
                    let value = env.eval(&xs[4], &HashMap::new(), control)?;
                    if value.sort() != result {
                        return Err("original function result".into());
                    }
                    env.values.insert(name.into(), value);
                    continue;
                }
                env.functions.insert(
                    name.into(),
                    Function {
                        parameters,
                        result,
                        body: xs[4].clone(),
                    },
                );
            }
            ("assert", 2) => {
                if quantified {
                    quantified::assign(&mut env, &xs[1], Some(true), &mut witnesses, control)?;
                }
                if env.eval(&xs[1], &HashMap::new(), control)? != Value::Boolean(true) {
                    return Err("false original FP assertion".into());
                }
            }
            _ => return Err("unsupported original command".into()),
        }
    }
    if !model.is_empty() || !functions.is_empty() {
        return Err("extra model constants".into());
    }
    if witnesses.next().is_some() {
        return Err("extra original quantifier witnesses".into());
    }
    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
    Ok(env)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod fma_tests;

#[cfg(test)]
mod integer_tests;

#[cfg(test)]
mod quantified_tests;

#[cfg(test)]
pub(crate) fn arithmetic_value(f: Format, n: &str, rm: u8, a: u128, b: u128) -> u128 {
    Float { format: f, bits: a }
        .arithmetic(n, rm, Float { format: f, bits: b })
        .unwrap()
        .bits
}

#[cfg(test)]
pub(crate) fn unary_value(f: Format, n: &str, rm: u8, a: u128) -> u128 {
    let a = Float { format: f, bits: a };
    match n {
        "fp.sqrt" => a.sqrt(rm),
        "fp.roundToIntegral" => a.round_integral(rm),
        _ => unreachable!(),
    }
    .unwrap()
    .bits
}

#[cfg(test)]
pub(crate) fn fma_value(f: Format, rm: u8, a: u128, b: u128, c: u128) -> u128 {
    Float { format: f, bits: a }
        .fma(
            rm,
            Float { format: f, bits: b },
            Float { format: f, bits: c },
        )
        .unwrap()
        .bits
}

#[cfg(test)]
pub(crate) fn integer_value(
    f: Format,
    rm: u8,
    bits: u128,
    width: u32,
    signed: bool,
) -> Result<Integer, String> {
    let operator = if signed { "fp.to_sbv" } else { "fp.to_ubv" };
    let forms = parse(&format!(
        "((_ {operator} {width}) {} ((_ to_fp {} {}) (_ bv{bits} {})))",
        ROUNDING_NAMES[rm as usize],
        f.exponent,
        f.precision,
        f.width()
    ))?;
    let value = Environment::default().eval(
        &forms[0],
        &HashMap::new(),
        &CheckControl::new(&crate::query::CheckLimits::default()),
    )?;
    match value {
        Value::Bits(_, integer) => Ok(integer),
        _ => unreachable!(),
    }
}
