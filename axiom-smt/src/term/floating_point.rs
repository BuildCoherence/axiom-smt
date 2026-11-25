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
}

impl Sort {
    pub(crate) fn width(self) -> Option<u32> {
        match self {
            Self::Bool => None,
            Self::Bits(w) => Some(w),
            Self::Float(f) => Some(f.width()),
            Self::Rounding => Some(3),
            Self::Array(_, _) | Self::Real => None,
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
