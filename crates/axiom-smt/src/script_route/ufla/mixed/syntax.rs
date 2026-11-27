use rug::Integer;

use super::super::sort::Aliases;
use super::super::term::{atom, list, Arena, Head, Id, Sort};
use crate::certify::bv_eval::{BvKind as K, BvPayload as P};
use crate::reader::{SExpr, SExprKind, TokenKind};

const MAX_WIDTH: u32 = crate::engine::bv_query::MAX_BV_WIDTH;

fn width(text: &str) -> Result<u32, String> {
    text.parse::<u32>()
        .ok()
        .filter(|&w| w > 0 && w <= MAX_WIDTH)
        .ok_or_else(|| "unsupported bit-vector width".into())
}

pub(in crate::script_route::ufla) fn sort(
    e: &SExpr,
    aliases: &Aliases,
    real: bool,
) -> Result<Sort, String> {
    if let Some([a, b, w]) = list(e) {
        if matches!(&a.kind, SExprKind::Atom(t) if t.kind == TokenKind::Reserved && t.text == "_")
            && atom(b) == Some("BitVec")
            && matches!(&w.kind, SExprKind::Atom(t) if t.kind == TokenKind::Numeral)
        {
            return Ok(Sort::BitVec(width(&token(w)?)?));
        }
        if atom(a) == Some("Array") {
            let index = sort(b, aliases, real)?;
            let element = sort(w, aliases, real)?;
            if !matches!(index, Sort::Int | Sort::BitVec(_)) {
                return Err("unsupported mixed array index".into());
            }
            return Ok(Sort::Array(Box::new(index), Box::new(element)));
        }
    }
    aliases.sort(e, real)
}

fn token(e: &SExpr) -> Result<String, String> {
    match &e.kind {
        SExprKind::Atom(t) => Ok(t.text.clone()),
        _ => Err("an atom expected".into()),
    }
}

pub(in crate::script_route::ufla) fn literal(
    kind: TokenKind,
    text: &str,
) -> Result<Option<(Integer, u32)>, String> {
    let radix = match kind {
        TokenKind::Binary => 2,
        TokenKind::Hexadecimal => 16,
        _ => return Ok(None),
    };
    let digits = &text[2..];
    let w = u32::try_from(digits.len())
        .ok()
        .and_then(|n| n.checked_mul(if radix == 16 { 4 } else { 1 }))
        .ok_or("bit-vector literal too wide")?;
    width(&w.to_string())?;
    let n = Integer::from_str_radix(digits, radix).map_err(|_| "malformed bit-vector literal")?;
    Ok(Some((n, w)))
}

pub(super) fn head(e: &SExpr) -> Result<Head, String> {
    if let SExprKind::Atom(t) = &e.kind {
        if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
            return Ok(Head::Symbol(t.text.clone()));
        }
        return Err("an operator that is not a symbol".into());
    }
    let items = list(e).ok_or("malformed operator")?;
    if !matches!(items.first().map(|e| &e.kind), Some(SExprKind::Atom(t)) if t.kind == TokenKind::Reserved && t.text == "_")
    {
        return Err("qualified operator".into());
    }
    if !matches!(items.get(1).map(|e| &e.kind), Some(SExprKind::Atom(t)) if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) && !t.text.chars().any(char::is_whitespace))
    {
        return Err("an indexed operator that is not a symbol".into());
    }
    if !items
        .iter()
        .skip(2)
        .all(|e| matches!(&e.kind, SExprKind::Atom(t) if t.kind == TokenKind::Numeral))
    {
        return Err("an index that is not a numeral".into());
    }
    Ok(Head::Indexed(format!(
        "({})",
        items
            .iter()
            .map(token)
            .collect::<Result<Vec<_>, _>>()?
            .join(" ")
    )))
}

pub(super) fn indexed(head: &Head) -> Option<(&str, Vec<u32>)> {
    let mut fields = head
        .indexed_text()?
        .strip_prefix("(_ ")?
        .strip_suffix(')')?
        .split_whitespace();
    let name = fields.next()?;
    let numbers = fields.map(str::parse).collect::<Result<Vec<_>, _>>().ok()?;
    Some((name, numbers))
}

pub(super) fn decimal_constant(name: &Head) -> Result<Option<Integer>, String> {
    let Some((name, widths)) = indexed(name) else {
        return Ok(None);
    };
    let Some(digits) = name.strip_prefix("bv") else {
        return Ok(None);
    };
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(None);
    }
    let [w] = widths.as_slice() else {
        return Err("malformed bit-vector numeral".into());
    };
    width(&w.to_string())?;
    let value: Integer = digits.parse().map_err(|_| "malformed bit-vector numeral")?;
    Ok(Some(value % (Integer::from(1) << *w)))
}

pub(in crate::script_route::ufla) fn application(
    head_expr: &SExpr,
    args: &[Id],
    arena: &Arena,
) -> Result<Option<(Head, Sort)>, String> {
    let name = head(head_expr)?;
    let sorts: Vec<Sort> = args.iter().map(|&a| arena.sort(a).clone()).collect();
    if decimal_constant(&name)?.is_some() {
        if !args.is_empty() {
            return Err("bit-vector numeral applied to arguments".into());
        }
        let (_, w) = indexed(&name).ok_or("bit-vector numeral")?;
        return Ok(Some((name, Sort::BitVec(w[0]))));
    }
    if matches!(name.as_str(), "bv2nat" | "ubv_to_int") {
        if !matches!(sorts.as_slice(), [Sort::BitVec(_)]) {
            return Err("unsigned conversion argument".into());
        }
        return Ok(Some((name, Sort::Int)));
    }
    if let Some(("int2bv" | "nat2bv", widths)) = indexed(&name) {
        let [w] = widths.as_slice() else {
            return Err("conversion width".into());
        };
        width(&w.to_string())?;
        if sorts != [Sort::Int] {
            return Err("integer conversion argument".into());
        }
        return Ok(Some((name, Sort::BitVec(*w))));
    }
    if operation(&name).is_some() {
        let sort = result(&name, &sorts)?;
        return Ok(Some((name, sort)));
    }
    Ok(None)
}

pub(super) fn operation(head: &Head) -> Option<(K, P)> {
    let (name, indices) = indexed(head).unwrap_or((head.as_str(), vec![]));
    let payload = match (name, indices.as_slice()) {
        ("extract", [high, low]) => P::Extract {
            high: *high,
            low: *low,
        },
        ("zero_extend" | "sign_extend", [n]) => P::ExtendAmount(*n),
        ("repeat", [n]) => P::RepeatCount(*n),
        ("rotate_left" | "rotate_right", [n]) => P::RotateAmount(*n),
        (_, []) => P::None,
        _ => return None,
    };
    let kind = match name {
        "bvneg" => K::BvNeg,
        "bvadd" => K::BvAdd,
        "bvsub" => K::BvSub,
        "bvmul" => K::BvMul,
        "bvult" => K::BvUlt,
        "bvule" => K::BvUle,
        "bvugt" => K::BvUgt,
        "bvuge" => K::BvUge,
        "bvslt" => K::BvSlt,
        "bvsle" => K::BvSle,
        "bvsgt" => K::BvSgt,
        "bvsge" => K::BvSge,
        "bvnot" => K::BvNot,
        "bvand" => K::BvAnd,
        "bvor" => K::BvOr,
        "bvxor" => K::BvXor,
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
        _ => return None,
    };
    Some((kind, payload))
}

pub(super) fn result(name: &Head, sorts: &[Sort]) -> Result<Sort, String> {
    let (kind, payload) = operation(name).ok_or("unsupported BV operator")?;
    let widths = sorts
        .iter()
        .map(|s| match s {
            Sort::BitVec(w) => Ok(*w),
            _ => Err("bit-vector operand expected"),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let unary = matches!(
        kind,
        K::BvNeg
            | K::BvNot
            | K::Extract
            | K::ZeroExtend
            | K::SignExtend
            | K::Repeat
            | K::RotateLeft
            | K::RotateRight
    );
    if widths.len() != if unary { 1 } else { 2 } {
        return Err("bit-vector operator arity".into());
    }
    let w = widths[0];
    if !unary && kind != K::Concat && widths[1] != w {
        return Err("bit-vector operand width mismatch".into());
    }
    let out = match payload {
        P::Extract { high, low } if high >= low && high < w => high - low + 1,
        P::Extract { .. } => return Err("bit-vector extraction bounds".into()),
        P::ExtendAmount(n) => w.checked_add(n).ok_or("bit-vector width overflow")?,
        P::RepeatCount(n) => w.checked_mul(n).ok_or("bit-vector width overflow")?,
        _ if kind == K::Concat => w
            .checked_add(widths[1])
            .ok_or("bit-vector width overflow")?,
        _ if kind == K::BvComp => 1,
        _ => w,
    };
    width(&out.to_string())?;
    Ok(
        if matches!(
            kind,
            K::BvUlt | K::BvUle | K::BvUgt | K::BvUge | K::BvSlt | K::BvSle | K::BvSgt | K::BvSge
        ) {
            Sort::Bool
        } else {
            Sort::BitVec(out)
        },
    )
}
