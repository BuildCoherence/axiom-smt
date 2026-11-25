use rug::Integer;

use super::super::model::Value;
use super::{reserved, symbol};
use crate::certify::bv_eval::{self as eval, BvKind as K, BvPayload as P, BvSort};
use crate::reader::{SExpr, SExprKind, TokenKind};

fn numeral(e: &SExpr) -> Result<u32, String> {
    match &e.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Numeral => {
            token.text.parse().map_err(|_| "invalid index".into())
        }
        _ => Err("an index numeral expected".into()),
    }
}

pub(super) fn literal(kind: TokenKind, text: &str) -> Result<Option<(Integer, u32)>, String> {
    let radix = match kind {
        TokenKind::Binary => 2,
        TokenKind::Hexadecimal => 16,
        _ => return Ok(None),
    };
    let digits = text.get(2..).ok_or("invalid BV literal")?;
    let width = u32::try_from(digits.len())
        .ok()
        .and_then(|n| n.checked_mul(if radix == 16 { 4 } else { 1 }))
        .ok_or("BV literal width")?;
    let value = Integer::from_str_radix(digits, radix).map_err(|_| "invalid BV literal")?;
    Ok(Some((value, width)))
}

pub(super) fn array_index_width(head: &SExpr) -> Result<Option<u32>, String> {
    let SExprKind::List(items) = &head.kind else {
        return Err("constant array head".into());
    };
    let Some(SExpr {
        kind: SExprKind::List(sort),
        ..
    }) = items.get(2)
    else {
        return Err("constant array sort".into());
    };
    let Some(index) = sort.get(1) else {
        return Err("constant array index".into());
    };
    match &index.kind {
        SExprKind::Atom(_) if symbol(index) == Some("Int") => Ok(None),
        SExprKind::List(bits)
            if bits.len() == 3
                && reserved(&bits[0]) == Some("_")
                && symbol(&bits[1]) == Some("BitVec") =>
        {
            Ok(Some(numeral(&bits[2])?))
        }
        _ => Err("constant array index sort".into()),
    }
}

pub(super) fn evaluate(head: &SExpr, args: &[Value]) -> Result<Option<Value>, String> {
    let (name, indices) = match &head.kind {
        SExprKind::Atom(_) => (symbol(head).ok_or("operator symbol")?, Vec::new()),
        SExprKind::List(items) => {
            if items.len() < 3 || reserved(&items[0]) != Some("_") {
                return Err("indexed operator".into());
            }
            (
                symbol(&items[1]).ok_or("indexed operator name")?,
                items[2..]
                    .iter()
                    .map(numeral)
                    .collect::<Result<Vec<_>, _>>()?,
            )
        }
    };
    if let Some(digits) = name
        .strip_prefix("bv")
        .filter(|s| !indices.is_empty() && !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    {
        let [width] = indices.as_slice() else {
            return Err("BV numeral width".into());
        };
        checked_width(*width)?;
        let value: Integer = digits.parse().map_err(|_| "BV numeral")?;
        return Ok(Some(Value::BitVec(
            value % (Integer::from(1) << *width),
            *width,
        )));
    }
    if matches!(name, "bv2nat" | "ubv_to_int") {
        let [Value::BitVec(value, _)] = args else {
            return Err("unsigned conversion operand".into());
        };
        return Ok(Some(Value::Number(value.clone().into())));
    }
    if matches!(name, "int2bv" | "nat2bv") {
        let [width] = indices.as_slice() else {
            return Err("integer conversion width".into());
        };
        checked_width(*width)?;
        let [Value::Number(value)] = args else {
            return Err("integer conversion operand".into());
        };
        if value.denom() != &1 {
            return Err("nonintegral conversion operand".into());
        }
        let bound = Integer::from(1) << *width;
        let mut remainder = Integer::from(value.numer() % &bound);
        if remainder < 0 {
            remainder += bound;
        }
        return Ok(Some(Value::BitVec(remainder, *width)));
    }
    // Source decoding stays separate from the candidate's operator table.
    let kind = match name {
        "bvadd" => K::BvAdd,
        "bvsub" => K::BvSub,
        "bvneg" => K::BvNeg,
        "bvmul" => K::BvMul,
        "bvult" => K::BvUlt,
        "bvule" => K::BvUle,
        "bvugt" => K::BvUgt,
        "bvuge" => K::BvUge,
        "bvslt" => K::BvSlt,
        "bvsle" => K::BvSle,
        "bvsgt" => K::BvSgt,
        "bvsge" => K::BvSge,
        "bvand" => K::BvAnd,
        "bvor" => K::BvOr,
        "bvxor" => K::BvXor,
        "bvnot" => K::BvNot,
        "bvnand" => K::BvNand,
        "bvnor" => K::BvNor,
        "bvxnor" => K::BvXnor,
        "bvcomp" => K::BvComp,
        "concat" => K::Concat,
        "extract" => K::Extract,
        "zero_extend" => K::ZeroExtend,
        "sign_extend" => K::SignExtend,
        "repeat" => K::Repeat,
        "rotate_left" => K::RotateLeft,
        "rotate_right" => K::RotateRight,
        "bvshl" => K::BvShl,
        "bvlshr" => K::Bvlshr,
        "bvashr" => K::BvAshr,
        "bvudiv" => K::BvUdiv,
        "bvurem" => K::BvUrem,
        "bvsdiv" => K::BvSdiv,
        "bvsrem" => K::BvSrem,
        "bvsmod" => K::BvSmod,
        _ => return Ok(None),
    };
    let width = match args.first() {
        Some(Value::BitVec(_, w)) => *w,
        _ => return Err("BV operand".into()),
    };
    let mut output = BvSort::BitVec { width };
    let payload = match (kind, indices.as_slice()) {
        (K::Extract, [high, low]) => {
            output = BvSort::BitVec {
                width: high
                    .checked_sub(*low)
                    .and_then(|n| n.checked_add(1))
                    .ok_or("extract bounds")?,
            };
            P::Extract {
                high: *high,
                low: *low,
            }
        }
        (K::ZeroExtend | K::SignExtend, [amount]) => {
            output = BvSort::BitVec {
                width: width.checked_add(*amount).ok_or("extension width")?,
            };
            P::ExtendAmount(*amount)
        }
        (K::Repeat, [count]) => {
            output = BvSort::BitVec {
                width: width.checked_mul(*count).ok_or("repeat width")?,
            };
            P::RepeatCount(*count)
        }
        (K::RotateLeft | K::RotateRight, [amount]) => P::RotateAmount(*amount),
        (
            K::Extract | K::ZeroExtend | K::SignExtend | K::Repeat | K::RotateLeft | K::RotateRight,
            _,
        ) => return Err("indexed operator parameters".into()),
        (_, []) => P::None,
        _ => return Err("unexpected operator indices".into()),
    };
    if kind == K::Concat {
        let Some(Value::BitVec(_, low)) = args.get(1) else {
            return Err("concat operand".into());
        };
        output = BvSort::BitVec {
            width: width.checked_add(*low).ok_or("concat width")?,
        };
    }
    if kind == K::BvComp {
        output = BvSort::BitVec { width: 1 };
    }
    if matches!(
        kind,
        K::BvUlt | K::BvUle | K::BvUgt | K::BvUge | K::BvSlt | K::BvSle | K::BvSgt | K::BvSge
    ) {
        output = BvSort::Boolean;
    }
    let mut nodes = Vec::new();
    let mut values = Vec::new();
    for arg in args {
        let Value::BitVec(n, w) = arg else {
            return Err("BV operand".into());
        };
        nodes.push(eval::BvNode::variable(BvSort::BitVec { width: *w }));
        values.push(Some(eval::Value::Word(
            eval::Word::try_from_int(*w, n.clone()).map_err(|e| format!("{e:?}"))?,
        )));
    }
    nodes.push(eval::BvNode::op(
        kind,
        output,
        &(0..args.len() as u32).collect::<Vec<_>>(),
        payload,
    ));
    values.push(None);
    let problem = eval::BvProblem::new(nodes, values, vec![], vec![]);
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let values =
        eval::evaluate_values(&problem, &control, usize::MAX).map_err(|e| format!("{e:?}"))?;
    Ok(Some(match values.last().ok_or("BV result")? {
        eval::Value::Bool(b) => Value::Bool(*b),
        eval::Value::Word(eval::Word::Narrow { width, bits }) => {
            Value::BitVec(Integer::from(*bits), *width)
        }
        eval::Value::Word(eval::Word::Wide { width, value }) => {
            Value::BitVec(value.clone(), *width)
        }
    }))
}

fn checked_width(width: u32) -> Result<(), String> {
    if width == 0 || width > crate::engine::bv_query::MAX_BV_WIDTH {
        return Err("unsupported BV width".into());
    }
    Ok(())
}

pub(super) fn check_type(value: &Value, sort: &SExpr) -> Result<(), String> {
    if !has_bv(value) && !bv_sort(sort) {
        return Ok(());
    }
    typed(value, sort)
}

fn has_bv(value: &Value) -> bool {
    match value {
        Value::BitVec(..) => true,
        Value::Array(a) => {
            a.index_width.is_some() || has_bv(&a.default) || a.entries.values().any(has_bv)
        }
        _ => false,
    }
}

fn bv_sort(sort: &SExpr) -> bool {
    let mut pending = vec![sort];
    while let Some(sort) = pending.pop() {
        match &sort.kind {
            SExprKind::Atom(_) if symbol(sort) == Some("BitVec") => return true,
            SExprKind::List(items) => pending.extend(items),
            _ => {}
        }
    }
    false
}

pub(super) fn typed(value: &Value, sort: &SExpr) -> Result<(), String> {
    match (&sort.kind, value) {
        (SExprKind::Atom(_), Value::Bool(_)) if symbol(sort) == Some("Bool") => Ok(()),
        (SExprKind::Atom(_), Value::Number(n))
            if symbol(sort) == Some("Int") && n.denom() == &1 =>
        {
            Ok(())
        }
        (SExprKind::Atom(_), Value::Number(_)) if symbol(sort) == Some("Real") => Ok(()),
        (SExprKind::List(items), Value::BitVec(n, width))
            if items.len() == 3
                && reserved(&items[0]) == Some("_")
                && symbol(&items[1]) == Some("BitVec") =>
        {
            let expected = numeral(&items[2])?;
            if *width == expected && *n >= 0 && n.significant_bits() <= expected {
                Ok(())
            } else {
                Err("BV model width differs from its declaration".into())
            }
        }
        (SExprKind::List(items), Value::Array(array))
            if items.len() == 3 && symbol(&items[0]) == Some("Array") =>
        {
            let expected = match &items[1].kind {
                SExprKind::Atom(_) if symbol(&items[1]) == Some("Int") => None,
                SExprKind::List(bits)
                    if bits.len() == 3
                        && reserved(&bits[0]) == Some("_")
                        && symbol(&bits[1]) == Some("BitVec") =>
                {
                    Some(numeral(&bits[2])?)
                }
                _ => return Err("an unresolved BV array domain".into()),
            };
            if array.index_width != expected {
                return Err("array model domain differs from its declaration".into());
            }
            typed(&array.default, &items[2])?;
            for (index, value) in &array.entries {
                if index.denom() != &1
                    || expected.is_some_and(|w| *index < 0 || index.numer().significant_bits() > w)
                {
                    return Err("array model index outside its domain".into());
                }
                typed(value, &items[2])?;
            }
            Ok(())
        }
        _ => Err("a BV model value has another declared sort".into()),
    }
}
