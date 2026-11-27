use super::{ErrorKind, ExpectedSort, Sort};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Operator {
    Not,
    And,
    Or,
    Xor,
    Implies,
    Equal,
    Distinct,
    Ite,
    Concat,
    Extract(u32, u32),
    NotBits,
    Negate,
    AndBits,
    OrBits,
    XorBits,
    Nand,
    Nor,
    Xnor,
    Add,
    Subtract,
    Multiply,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    Smod,
    Shl,
    Lshr,
    Ashr,
    Comp,
    Repeat(u32),
    ZeroExtend(u32),
    SignExtend(u32),
    RotateLeft(u32),
    RotateRight(u32),
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
    Nego,
    Uaddo,
    Saddo,
    Usubo,
    Ssubo,
    Umulo,
    Smulo,
    Sdivo,
}

impl Operator {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "not" => Self::Not,
            "and" => Self::And,
            "or" => Self::Or,
            "xor" => Self::Xor,
            "=>" => Self::Implies,
            "=" => Self::Equal,
            "distinct" => Self::Distinct,
            "ite" => Self::Ite,
            "concat" => Self::Concat,
            "bvnot" => Self::NotBits,
            "bvneg" => Self::Negate,
            "bvand" => Self::AndBits,
            "bvor" => Self::OrBits,
            "bvxor" => Self::XorBits,
            "bvnand" => Self::Nand,
            "bvnor" => Self::Nor,
            "bvxnor" => Self::Xnor,
            "bvadd" => Self::Add,
            "bvsub" => Self::Subtract,
            "bvmul" => Self::Multiply,
            "bvudiv" => Self::Udiv,
            "bvurem" => Self::Urem,
            "bvsdiv" => Self::Sdiv,
            "bvsrem" => Self::Srem,
            "bvsmod" => Self::Smod,
            "bvshl" => Self::Shl,
            "bvlshr" => Self::Lshr,
            "bvashr" => Self::Ashr,
            "bvcomp" => Self::Comp,
            "bvult" => Self::Ult,
            "bvule" => Self::Ule,
            "bvugt" => Self::Ugt,
            "bvuge" => Self::Uge,
            "bvslt" => Self::Slt,
            "bvsle" => Self::Sle,
            "bvsgt" => Self::Sgt,
            "bvsge" => Self::Sge,
            "bvnego" => Self::Nego,
            "bvuaddo" => Self::Uaddo,
            "bvsaddo" => Self::Saddo,
            "bvusubo" => Self::Usubo,
            "bvssubo" => Self::Ssubo,
            "bvumulo" => Self::Umulo,
            "bvsmulo" => Self::Smulo,
            "bvsdivo" => Self::Sdivo,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Not => "not",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Implies => "=>",
            Self::Equal => "=",
            Self::Distinct => "distinct",
            Self::Ite => "ite",
            Self::Concat => "concat",
            Self::Extract(..) => "extract",
            Self::NotBits => "bvnot",
            Self::Negate => "bvneg",
            Self::AndBits => "bvand",
            Self::OrBits => "bvor",
            Self::XorBits => "bvxor",
            Self::Nand => "bvnand",
            Self::Nor => "bvnor",
            Self::Xnor => "bvxnor",
            Self::Add => "bvadd",
            Self::Subtract => "bvsub",
            Self::Multiply => "bvmul",
            Self::Udiv => "bvudiv",
            Self::Urem => "bvurem",
            Self::Sdiv => "bvsdiv",
            Self::Srem => "bvsrem",
            Self::Smod => "bvsmod",
            Self::Shl => "bvshl",
            Self::Lshr => "bvlshr",
            Self::Ashr => "bvashr",
            Self::Comp => "bvcomp",
            Self::Repeat(_) => "repeat",
            Self::ZeroExtend(_) => "zero_extend",
            Self::SignExtend(_) => "sign_extend",
            Self::RotateLeft(_) => "rotate_left",
            Self::RotateRight(_) => "rotate_right",
            Self::Ult => "bvult",
            Self::Ule => "bvule",
            Self::Ugt => "bvugt",
            Self::Uge => "bvuge",
            Self::Slt => "bvslt",
            Self::Sle => "bvsle",
            Self::Sgt => "bvsgt",
            Self::Sge => "bvsge",
            Self::Nego => "bvnego",
            Self::Uaddo => "bvuaddo",
            Self::Saddo => "bvsaddo",
            Self::Usubo => "bvusubo",
            Self::Ssubo => "bvssubo",
            Self::Umulo => "bvumulo",
            Self::Smulo => "bvsmulo",
            Self::Sdivo => "bvsdivo",
        }
    }

    pub(crate) fn left_associative(self) -> bool {
        matches!(
            self,
            Self::And
                | Self::Or
                | Self::Xor
                | Self::Concat
                | Self::AndBits
                | Self::OrBits
                | Self::XorBits
                | Self::Add
                | Self::Multiply
        )
    }

    pub(crate) fn arity(self) -> (usize, Option<usize>) {
        match self {
            Self::Not
            | Self::NotBits
            | Self::Negate
            | Self::Extract(..)
            | Self::Repeat(_)
            | Self::ZeroExtend(_)
            | Self::SignExtend(_)
            | Self::RotateLeft(_)
            | Self::RotateRight(_)
            | Self::Nego => (1, Some(1)),
            Self::Ite => (3, Some(3)),
            Self::Implies | Self::Equal | Self::Distinct => (2, None),
            op if op.left_associative() => (2, None),
            _ => (2, Some(2)),
        }
    }

    pub(crate) fn result(self, sorts: &[Sort]) -> Result<Sort, ErrorKind> {
        let first = sorts[0];
        match self {
            Self::Not | Self::And | Self::Or | Self::Xor | Self::Implies => {
                for &sort in sorts {
                    expect_sort(ExpectedSort::Bool, sort)?;
                }
                return Ok(Sort::Bool);
            }
            Self::Equal | Self::Distinct => {
                for &sort in &sorts[1..] {
                    same_sort(first, sort)?;
                }
                return Ok(Sort::Bool);
            }
            Self::Ite => {
                expect_sort(ExpectedSort::Bool, first)?;
                same_sort(sorts[1], sorts[2])?;
                return Ok(sorts[1]);
            }
            _ => {}
        }
        let width = expect_bits(first)?;
        for &sort in &sorts[1..] {
            expect_bits(sort)?;
            if self != Self::Concat {
                same_sort(first, sort)?;
            }
        }
        let result = match self {
            Self::Concat => width.checked_add(expect_bits(sorts[1])?),
            Self::Extract(high, low) => {
                if high < low || high >= width {
                    return Err(ErrorKind::IndexOutOfRange { width, high, low });
                }
                high.checked_sub(low).and_then(|n| n.checked_add(1))
            }
            Self::Repeat(count) => {
                if count == 0 {
                    return Err(ErrorKind::InvalidCount {
                        form: "repeat".into(),
                        value: "0".into(),
                    });
                }
                width.checked_mul(count)
            }
            Self::ZeroExtend(count) | Self::SignExtend(count) => width.checked_add(count),
            Self::Comp => Some(1),
            Self::Ult
            | Self::Ule
            | Self::Ugt
            | Self::Uge
            | Self::Slt
            | Self::Sle
            | Self::Sgt
            | Self::Sge
            | Self::Nego
            | Self::Uaddo
            | Self::Saddo
            | Self::Usubo
            | Self::Ssubo
            | Self::Umulo
            | Self::Smulo
            | Self::Sdivo => return Ok(Sort::Bool),
            _ => Some(width),
        }
        .ok_or_else(|| ErrorKind::WidthOverflow {
            form: self.name().into(),
        })?;
        Ok(Sort::bits(result).expect("positive operand width and validated indices"))
    }
}

pub(super) fn expect_sort(expected: ExpectedSort, found: Sort) -> Result<(), ErrorKind> {
    let admitted = match expected {
        ExpectedSort::Bool => found == Sort::Bool,
        ExpectedSort::BitVector => matches!(found, Sort::BitVector(_)),
        ExpectedSort::Exact(sort) => {
            same_sort(sort, found)?;
            true
        }
    };
    if admitted {
        Ok(())
    } else {
        Err(ErrorKind::SortMismatch { expected, found })
    }
}

fn expect_bits(sort: Sort) -> Result<u32, ErrorKind> {
    expect_sort(ExpectedSort::BitVector, sort)?;
    let Sort::BitVector(width) = sort else {
        unreachable!()
    };
    Ok(width.get())
}

pub(super) fn same_sort(expected: Sort, found: Sort) -> Result<(), ErrorKind> {
    if expected == found {
        return Ok(());
    }
    if let (Sort::BitVector(left), Sort::BitVector(right)) = (expected, found) {
        Err(ErrorKind::WidthMismatch {
            expected: left.get(),
            found: right.get(),
        })
    } else {
        Err(ErrorKind::SortMismatch {
            expected: ExpectedSort::Exact(expected),
            found,
        })
    }
}
