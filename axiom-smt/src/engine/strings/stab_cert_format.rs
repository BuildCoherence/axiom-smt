//! Untrusted residual syntax and finite antichain closure evidence.

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Term {
    Empty,
    Epsilon,
    All,
    Class(u32, u32),
    Union(Vec<usize>),
    Inter(Vec<usize>),
    Concat(Vec<usize>),
    Comp(usize),
    Star(usize),
    Repeat(usize, u32, u32),
    State(usize, u32),
    Word(usize, usize),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Tuple {
    pub(super) positive: Vec<usize>,
    pub(super) negative: Vec<Vec<usize>>,
}

#[derive(Clone, Debug)]
pub(super) struct Certificate {
    pub(super) terms: Vec<Term>,
    pub(super) words: Vec<Vec<crate::regular_language::CodePoint>>,
    pub(super) components: Vec<(Vec<usize>, bool)>,
    pub(super) members: Vec<Tuple>,
}
