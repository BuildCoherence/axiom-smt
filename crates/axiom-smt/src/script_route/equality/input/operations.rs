use super::{Operator, Result, Sort};

const BOOLEAN: &[&str] = &["and", "or", "not", "xor", "=>"];
const RELATIONS: &[&str] = &["=", "distinct", "ite"];
const ARITHMETIC: &[&str] = &[
    "+",
    "-",
    "*",
    "/",
    "div",
    "mod",
    "abs",
    "to_real",
    "to_int",
    "is_int",
    "divisible",
    "<",
    ">",
    "<=",
    ">=",
];
const BV_UNARY: &[&str] = &["bvnot", "bvneg"];
const BV_BINARY: &[&str] = &[
    "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor", "bvadd", "bvsub", "bvmul", "bvudiv",
    "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr",
];
const BV_RELATIONS: &[&str] = &[
    "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
];
const BV_INDEXED: &[&str] = &[
    "extract",
    "zero_extend",
    "sign_extend",
    "repeat",
    "rotate_left",
    "rotate_right",
];

pub(super) fn word_operator(name: &str) -> bool {
    [
        BOOLEAN,
        RELATIONS,
        BV_UNARY,
        BV_BINARY,
        BV_RELATIONS,
        BV_INDEXED,
    ]
    .iter()
    .any(|table| table.contains(&name))
        || name == "concat"
}

pub(super) fn known(name: &str) -> bool {
    word_operator(name)
        || ARITHMETIC.contains(&name)
        || matches!(name, "select" | "store" | "ubv_to_int" | "int_to_bv")
}

const FP_UNARY: &[&str] = &["fp.abs", "fp.neg"];
const FP_BINARY: &[&str] = &["fp.rem", "fp.min", "fp.max"];
const FP_ROUNDED: &[(&str, usize)] = &[
    ("fp.add", 2),
    ("fp.sub", 2),
    ("fp.mul", 2),
    ("fp.div", 2),
    ("fp.fma", 3),
    ("fp.sqrt", 1),
    ("fp.roundToIntegral", 1),
];
const FP_RELATIONS: &[&str] = &["fp.leq", "fp.lt", "fp.geq", "fp.gt", "fp.eq"];
const FP_CLASSES: &[&str] = &[
    "fp.isNormal",
    "fp.isSubnormal",
    "fp.isZero",
    "fp.isInfinite",
    "fp.isNaN",
    "fp.isNegative",
    "fp.isPositive",
];
const FP_SPECIAL: &[&str] = &["+zero", "-zero", "+oo", "-oo", "NaN"];

/// The canonical rounding-mode constant `name` abbreviates or spells out.
pub(super) fn rounding(name: &str) -> Option<&'static str> {
    [
        ("RNE", "roundNearestTiesToEven"),
        ("RNA", "roundNearestTiesToAway"),
        ("RTP", "roundTowardPositive"),
        ("RTN", "roundTowardNegative"),
        ("RTZ", "roundTowardZero"),
    ]
    .into_iter()
    .find(|(short, long)| name == *short || name == *long)
    .map(|(short, _)| short)
}

/// Whether `name` is floating-point vocabulary, read only in a floating-point logic.
pub(super) fn floating(name: &str) -> bool {
    name.starts_with("fp.")
        || rounding(name).is_some()
        || FP_SPECIAL.contains(&name)
        || matches!(name, "fp" | "to_fp" | "to_fp_unsigned")
}

/// The result of an uninterpreted floating-point operation, if `sorts` and `indices` fit it.
fn float_result(name: &str, indices: &[u32], sorts: &[Sort]) -> Option<Sort> {
    let format = |exponent: u32, significand: u32| {
        (exponent >= 2 && significand >= 2).then_some(Sort::Float(exponent, significand))
    };
    if FP_SPECIAL.contains(&name) {
        let [exponent, significand] = indices else {
            return None;
        };
        return sorts
            .is_empty()
            .then(|| format(*exponent, *significand))
            .flatten();
    }
    if rounding(name) == Some(name) {
        return (indices.is_empty() && sorts.is_empty()).then_some(Sort::RoundingMode);
    }
    if matches!(name, "to_fp" | "to_fp_unsigned") {
        let [exponent, significand] = indices else {
            return None;
        };
        let fits = match sorts {
            [Sort::BitVec(width)] => {
                name == "to_fp" && exponent.checked_add(*significand) == Some(*width)
            }
            [Sort::RoundingMode, Sort::BitVec(_)] => true,
            [Sort::RoundingMode, Sort::Float(..) | Sort::Real | Sort::Int] => name == "to_fp",
            _ => false,
        };
        return fits.then(|| format(*exponent, *significand)).flatten();
    }
    if let ("fp.to_ubv" | "fp.to_sbv", [width]) = (name, indices) {
        return match sorts {
            [Sort::RoundingMode, Sort::Float(..)] if *width > 0 => Some(Sort::BitVec(*width)),
            _ => None,
        };
    }
    if !indices.is_empty() {
        return None;
    }
    if name == "fp" {
        let [Sort::BitVec(1), Sort::BitVec(exponent), Sort::BitVec(trailing)] = sorts else {
            return None;
        };
        return format(*exponent, trailing.checked_add(1)?);
    }
    let (rounded, operands) = match FP_ROUNDED.iter().find(|(n, _)| *n == name) {
        Some((_, count)) => match sorts.split_first() {
            Some((Sort::RoundingMode, operands)) if operands.len() == *count => (true, operands),
            _ => return None,
        },
        None => (false, sorts),
    };
    let first @ Sort::Float(..) = operands.first()? else {
        return None;
    };
    if operands.iter().any(|sort| sort != first) {
        return None;
    }
    if rounded
        || (FP_UNARY.contains(&name) && operands.len() == 1)
        || (FP_BINARY.contains(&name) && operands.len() == 2)
    {
        Some(first.clone())
    } else if (FP_RELATIONS.contains(&name) && operands.len() >= 2)
        || (FP_CLASSES.contains(&name) && operands.len() == 1)
    {
        Some(Sort::Bool)
    } else if name == "fp.to_real" && operands.len() == 1 {
        Some(Sort::Real)
    } else {
        None
    }
}

pub(super) fn check(name: &str, indices: &[u32], sorts: &[Sort]) -> Result<(Operator, Sort)> {
    if let Some(result) = float_result(name, indices, sorts) {
        return Ok((Operator::Theory(name.into(), indices.to_vec()), result));
    }
    let core = BOOLEAN.contains(&name) || RELATIONS.contains(&name);
    let result = if BOOLEAN.contains(&name) {
        if sorts.iter().any(|s| *s != Sort::Bool) {
            return Err("input Boolean argument".into());
        }
        let valid = match name {
            "not" => sorts.len() == 1,
            "xor" | "=>" => sorts.len() >= 2,
            _ => true,
        };
        if !valid {
            return Err("input Boolean arity".into());
        }
        Sort::Bool
    } else if name == "ite" {
        let [Sort::Bool, yes, no] = sorts else {
            return Err("input conditional arity".into());
        };
        if yes != no {
            return Err("input conditional branch sorts".into());
        }
        yes.clone()
    } else if matches!(name, "=" | "distinct") {
        if sorts.len() < 2 || sorts.windows(2).any(|pair| pair[0] != pair[1]) {
            return Err("input relation sorts".into());
        }
        Sort::Bool
    } else if name == "ubv_to_int" {
        if !matches!(sorts, [Sort::BitVec(width)] if *width > 0) {
            return Err("input unsigned conversion operand".into());
        }
        Sort::Int
    } else if name == "int_to_bv" {
        if sorts != [Sort::Int] {
            return Err("input integer conversion operand".into());
        }
        let [width] = indices else {
            return Err("input integer conversion index".into());
        };
        if *width == 0 {
            return Err("input integer conversion width".into());
        }
        return Ok((
            Operator::Theory(name.into(), indices.to_vec()),
            Sort::BitVec(*width),
        ));
    } else if ARITHMETIC.contains(&name) {
        match name {
            "to_real" | "abs" | "divisible" if sorts == [Sort::Int] => match name {
                "to_real" => Sort::Real,
                "divisible" => Sort::Bool,
                _ => Sort::Int,
            },
            "to_int" | "is_int" if sorts == [Sort::Real] => {
                if name == "to_int" {
                    Sort::Int
                } else {
                    Sort::Bool
                }
            }
            "div" | "mod" if sorts == [Sort::Int, Sort::Int] => Sort::Int,
            "+" | "-" | "*" | "/" | "<" | ">" | "<=" | ">=" => {
                let first = sorts.first().ok_or("input arithmetic operands")?;
                if !matches!(first, Sort::Int | Sort::Real)
                    || sorts.iter().any(|s| s != first)
                    || (name != "-" && sorts.len() < 2)
                    || (name == "/" && *first != Sort::Real)
                {
                    return Err("input arithmetic signature".into());
                }
                if matches!(name, "<" | ">" | "<=" | ">=") {
                    Sort::Bool
                } else {
                    first.clone()
                }
            }
            _ => return Err("input numeric conversion signature".into()),
        }
    } else if name == "concat" {
        let [Sort::BitVec(left), Sort::BitVec(right)] = sorts else {
            return Err("input concat signature".into());
        };
        Sort::BitVec(left.checked_add(*right).ok_or("input concat capacity")?)
    } else if BV_INDEXED.contains(&name) {
        let [Sort::BitVec(width)] = sorts else {
            return Err("input indexed operand".into());
        };
        let result = match (name, indices) {
            ("extract", [high, low]) if low <= high && high < width => high - low + 1,
            ("zero_extend" | "sign_extend", [amount]) => width
                .checked_add(*amount)
                .ok_or("input extension capacity")?,
            ("repeat", [count]) if *count > 0 => {
                width.checked_mul(*count).ok_or("input repeat capacity")?
            }
            ("rotate_left" | "rotate_right", [_]) => *width,
            _ => return Err("input operator indices".into()),
        };
        return Ok((
            Operator::Theory(name.into(), indices.to_vec()),
            Sort::BitVec(result),
        ));
    } else if BV_UNARY.contains(&name) {
        let [sort @ Sort::BitVec(_)] = sorts else {
            return Err("input unary bit-vector signature".into());
        };
        sort.clone()
    } else if BV_BINARY.contains(&name) || BV_RELATIONS.contains(&name) {
        let [left @ Sort::BitVec(_), right] = sorts else {
            return Err("input binary bit-vector signature".into());
        };
        if left != right {
            return Err("input bit-vector widths".into());
        }
        if BV_RELATIONS.contains(&name) {
            Sort::Bool
        } else {
            left.clone()
        }
    } else {
        return Err("input unsupported operator".into());
    };
    if name == "divisible" {
        if !matches!(indices, [value] if *value != 0) {
            return Err("input divisibility index".into());
        }
    } else if !indices.is_empty() {
        return Err("input unexpected indices".into());
    }
    Ok((
        if core {
            Operator::Core(name.into())
        } else {
            Operator::Theory(name.into(), indices.to_vec())
        },
        result,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conversion_operations_validate_their_own_signatures() {
        assert_eq!(
            check("ubv_to_int", &[], &[Sort::BitVec(8)]).unwrap(),
            (Operator::Theory("ubv_to_int".into(), vec![]), Sort::Int)
        );
        assert_eq!(
            check("int_to_bv", &[16], &[Sort::Int]).unwrap(),
            (
                Operator::Theory("int_to_bv".into(), vec![16]),
                Sort::BitVec(16)
            )
        );
        for (name, indices, sorts) in [
            ("ubv_to_int", vec![8], vec![Sort::BitVec(8)]),
            ("ubv_to_int", vec![], vec![]),
            ("ubv_to_int", vec![], vec![Sort::Int]),
            ("ubv_to_int", vec![], vec![Sort::Real]),
            ("ubv_to_int", vec![], vec![Sort::Bool]),
            ("ubv_to_int", vec![], vec![Sort::BitVec(0)]),
            ("ubv_to_int", vec![], vec![Sort::BitVec(8), Sort::BitVec(8)]),
            ("int_to_bv", vec![], vec![Sort::Int]),
            ("int_to_bv", vec![0], vec![Sort::Int]),
            ("int_to_bv", vec![8, 8], vec![Sort::Int]),
            ("int_to_bv", vec![8], vec![]),
            ("int_to_bv", vec![8], vec![Sort::Real]),
            ("int_to_bv", vec![8], vec![Sort::BitVec(8)]),
            ("int_to_bv", vec![8], vec![Sort::Bool]),
            ("int_to_bv", vec![8], vec![Sort::Int, Sort::Int]),
        ] {
            assert!(
                check(name, &indices, &sorts).is_err(),
                "{name} {indices:?} {sorts:?}"
            );
        }
    }
}
