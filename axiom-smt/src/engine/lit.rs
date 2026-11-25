use std::fmt;
use std::ops::Not;

/// Dense Boolean variable index.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var(pub u32);

impl Var {
    #[inline]
    pub fn index(self) -> usize {
        self.0 as usize
    }

    #[inline]
    pub fn lit(self, negated: bool) -> Lit {
        Lit(self.0 << 1 | negated as u32)
    }

    #[inline]
    pub fn pos(self) -> Lit {
        self.lit(false)
    }

    #[inline]
    #[allow(
        clippy::should_implement_trait,
        reason = "Var::pos and Var::neg name the two literal constructors symmetrically."
    )]
    pub fn neg(self) -> Lit {
        self.lit(true)
    }
}

impl fmt::Debug for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

/// Literal encoded as `2 * var + negated`; `index` addresses literal-indexed arrays.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit(pub u32);

impl Lit {
    #[inline]
    pub fn var(self) -> Var {
        Var(self.0 >> 1)
    }

    #[inline]
    pub fn is_negated(self) -> bool {
        self.0 & 1 == 1
    }

    #[inline]
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// DIMACS-style signed integer, `var + 1` with the literal's sign.
    pub fn to_dimacs(self) -> i64 {
        let magnitude = i64::from(self.var().0) + 1;
        if self.is_negated() {
            -magnitude
        } else {
            magnitude
        }
    }
}

impl From<Lit> for crate::certify::SatLiteral {
    fn from(lit: Lit) -> Self {
        Self {
            variable: lit.var().0,
            positive: !lit.is_negated(),
        }
    }
}

impl Not for Lit {
    type Output = Lit;

    #[inline]
    fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
}

impl fmt::Debug for Lit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_dimacs())
    }
}

/// Three-valued truth value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum LBool {
    False = 0,
    True = 1,
    Undef = 2,
}

impl LBool {
    #[inline]
    pub fn from_bool(value: bool) -> LBool {
        if value {
            LBool::True
        } else {
            LBool::False
        }
    }

    #[inline]
    pub fn is_true(self) -> bool {
        self == LBool::True
    }

    #[inline]
    pub fn is_false(self) -> bool {
        self == LBool::False
    }

    #[inline]
    pub fn is_undef(self) -> bool {
        self == LBool::Undef
    }
}

impl Not for LBool {
    type Output = LBool;

    #[inline]
    fn not(self) -> LBool {
        match self {
            LBool::False => LBool::True,
            LBool::True => LBool::False,
            LBool::Undef => LBool::Undef,
        }
    }
}
