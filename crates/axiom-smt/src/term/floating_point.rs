#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Format {
    pub(crate) exponent: u32,
    pub(crate) precision: u32,
}

impl Format {
    pub(crate) fn new(exponent: u32, precision: u32) -> Result<Self, String> {
        if !(2..=15).contains(&exponent) || precision < 2 || precision > 128 - exponent {
            return Err("unsupported floating-point format".into());
        }
        Ok(Self {
            exponent,
            precision,
        })
    }

    pub(crate) fn width(self) -> u32 {
        self.exponent + self.precision
    }

    pub(crate) fn bias(self) -> i32 {
        (1 << (self.exponent - 1)) - 1
    }

    pub(crate) fn text(self) -> String {
        format!("(_ FloatingPoint {} {})", self.exponent, self.precision)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Sort {
    Bool,
    Bits(u32),
    Float(Format),
    Rounding,
    Real,
    Array(u32, u32),
    FloatArray(u32, Format),
    BoolArray(u32),
    /// An array from bit-vector indices of the given width to arrays of a scalar array sort.
    NestedArray(u32, ScalarArray),
}

/// An array sort whose elements are scalars: the inner sort of a [`Sort::NestedArray`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ScalarArray {
    Bits(u32, u32),
    Float(u32, Format),
    Bool(u32),
}

impl ScalarArray {
    pub(crate) fn sort(self) -> Sort {
        match self {
            Self::Bits(index, element) => Sort::Array(index, element),
            Self::Float(index, format) => Sort::FloatArray(index, format),
            Self::Bool(index) => Sort::BoolArray(index),
        }
    }
}

impl Sort {
    pub(crate) fn width(self) -> Option<u32> {
        match self {
            Self::Bool => None,
            Self::Bits(w) => Some(w),
            Self::Float(f) => Some(f.width()),
            Self::Rounding => Some(3),
            Self::Array(_, _)
            | Self::FloatArray(_, _)
            | Self::BoolArray(_)
            | Self::NestedArray(_, _)
            | Self::Real => None,
        }
    }

    pub(crate) fn text(self) -> String {
        match self {
            Self::Bool => "Bool".into(),
            Self::Bits(w) => format!("(_ BitVec {w})"),
            Self::Float(f) => f.text(),
            Self::Rounding => "RoundingMode".into(),
            Self::Real => "Real".into(),
            Self::Array(index, element) => {
                format!("(Array (_ BitVec {index}) (_ BitVec {element}))")
            }
            Self::FloatArray(index, element) => {
                format!("(Array (_ BitVec {index}) {})", element.text())
            }
            Self::BoolArray(index) => format!("(Array (_ BitVec {index}) Bool)"),
            Self::NestedArray(index, inner) => {
                format!("(Array (_ BitVec {index}) {})", inner.sort().text())
            }
        }
    }

    pub(crate) fn array(index: u32, element: Self) -> Result<Self, String> {
        match element {
            Self::Bits(width) => Ok(Self::Array(index, width)),
            Self::Float(format) => Ok(Self::FloatArray(index, format)),
            Self::Bool => Ok(Self::BoolArray(index)),
            Self::Array(inner, element) => {
                Ok(Self::NestedArray(index, ScalarArray::Bits(inner, element)))
            }
            Self::FloatArray(inner, format) => {
                Ok(Self::NestedArray(index, ScalarArray::Float(inner, format)))
            }
            Self::BoolArray(inner) => Ok(Self::NestedArray(index, ScalarArray::Bool(inner))),
            _ => Err("unsupported FP array element sort".into()),
        }
    }

    /// The outer index width and inner array sort of a nested array.
    pub(crate) fn nested_parts(self) -> Option<(u32, Sort)> {
        match self {
            Self::NestedArray(index, inner) => Some((index, inner.sort())),
            _ => None,
        }
    }

    /// The scalar array a nested array denotes over the concatenation of its outer and inner
    /// indices, outer index high: `(select (select m i) j)` is the flattened array at `(concat i j)`.
    pub(crate) fn flattened(self) -> Option<Sort> {
        let (index, inner) = self.nested_parts()?;
        let (inner_index, element) = inner.array_parts()?;
        let width = index.checked_add(inner_index)?;
        Self::array(width, element).ok()
    }

    pub(crate) fn array_parts(self) -> Option<(u32, Self)> {
        match self {
            Self::Array(index, element) => Some((index, Self::Bits(element))),
            Self::FloatArray(index, format) => Some((index, Self::Float(format))),
            Self::BoolArray(index) => Some((index, Self::Bool)),
            _ => None,
        }
    }

    pub(crate) fn packed_width(self) -> Option<u32> {
        if self == Self::Bool {
            Some(1)
        } else {
            self.width()
        }
    }
}

pub(crate) const ROUNDING_NAMES: [&str; 5] = ["RNE", "RNA", "RTP", "RTN", "RTZ"];

pub(crate) fn rounding(name: &str) -> Option<u128> {
    match name {
        "RNE" | "roundNearestTiesToEven" => Some(0),
        "RNA" | "roundNearestTiesToAway" => Some(1),
        "RTP" | "roundTowardPositive" => Some(2),
        "RTN" | "roundTowardNegative" => Some(3),
        "RTZ" | "roundTowardZero" => Some(4),
        _ => None,
    }
}

pub(crate) const REAL_NUMERATOR_BITS: u32 = 64;
pub(crate) const MAX_REAL_LITERAL_CHARS: usize = 1024;
