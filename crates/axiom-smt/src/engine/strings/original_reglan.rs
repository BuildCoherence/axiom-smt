use super::{StrKind, StrNode, StrPayload, StrSort, Table};
use crate::engine::strings::RegExpr;
use crate::regular_language::CodePoint;

impl Table<'_> {
    pub(super) fn language_relation(
        &mut self,
        name: &str,
        operands: &[u32],
    ) -> Result<Option<u32>, String> {
        if !matches!(name, "=" | "distinct")
            || operands.len() < 2
            || operands
                .iter()
                .any(|&id| self.sort_of(id) != Some(StrSort::RegLan))
        {
            return Ok(None);
        }
        let mut fuel = crate::engine::strings::script::MAX_EXPANDED_NODES;
        let roots = operands
            .iter()
            .map(|&id| self.language(id, &mut fuel, 0))
            .collect::<Result<Vec<_>, _>>()?;
        let mut truth = true;
        for (i, left) in roots.iter().enumerate() {
            let end = if name == "=" {
                (i + 2).min(roots.len())
            } else {
                roots.len()
            };
            for right in &roots[i + 1..end] {
                let equal =
                    crate::engine::strings::reglan_relation::compare(left, right, self.control)
                        .map_err(|reason| format!("original language relation: {reason:?}"))?;
                truth &= if name == "=" { equal } else { !equal };
            }
        }
        Ok(Some(self.push(StrNode::literal(
            StrKind::BoolLit,
            StrSort::Bool,
            StrPayload::Bool(truth),
        ))))
    }

    fn language(&self, id: u32, fuel: &mut usize, depth: usize) -> Result<RegExpr, String> {
        self.control
            .poll()
            .map_err(|reason| format!("{reason:?}"))?;
        *fuel = fuel.checked_sub(1).ok_or("original language work bound")?;
        if depth > crate::engine::strings::script::MAX_NESTING {
            return Err("original language depth bound".into());
        }
        let node = self
            .nodes
            .get(id as usize)
            .ok_or("original language node")?;
        let word = |value: &crate::certify::strings::Word| {
            value
                .points()
                .iter()
                .map(|&point| {
                    CodePoint::new(point).ok_or_else(|| "original language code point".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()
        };
        let read = |id, fuel: &mut usize| self.language(id, fuel, depth + 1).map(Box::new);
        match (node.kind(), node.payload(), node.args()) {
            (StrKind::ReNone, _, []) => Ok(RegExpr::None),
            (StrKind::ReAll, _, []) => Ok(RegExpr::All),
            (StrKind::ReAllChar, _, []) => Ok(RegExpr::AllChar),
            (StrKind::ReToRe, StrPayload::Word(w), []) => Ok(RegExpr::ToRe { word: word(w)? }),
            (StrKind::ReRange, StrPayload::ReRange(lo, hi), []) => {
                let (lo, hi) = (word(lo)?, word(hi)?);
                Ok(match (lo.as_slice(), hi.as_slice()) {
                    ([lo], [hi]) => RegExpr::Range { lo: *lo, hi: *hi },
                    _ => RegExpr::None,
                })
            }
            (
                kind @ (StrKind::ReComp | StrKind::ReStar | StrKind::RePlus | StrKind::ReOpt),
                _,
                [arg],
            ) => {
                let child = read(*arg, fuel)?;
                Ok(match kind {
                    StrKind::ReComp => RegExpr::Comp(child),
                    StrKind::ReStar => RegExpr::Star(child),
                    StrKind::RePlus => RegExpr::Plus(child),
                    _ => RegExpr::Opt(child),
                })
            }
            (StrKind::RePow, StrPayload::RePow(n), [arg]) => Ok(RegExpr::Pow {
                exponent: n
                    .as_small()
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or("original language repetition bound")?,
                base: read(*arg, fuel)?,
            }),
            (StrKind::ReLoop, StrPayload::ReLoop(lo, hi), [arg]) => Ok(RegExpr::Loop {
                lower: lo
                    .as_small()
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or("original language loop bound")?,
                upper: hi
                    .as_small()
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or("original language loop bound")?,
                base: read(*arg, fuel)?,
            }),
            (
                kind @ (StrKind::ReUnion | StrKind::ReInter | StrKind::ReConcat | StrKind::ReDiff),
                _,
                [first, second, rest @ ..],
            ) => {
                let mut acc = self.language(*first, fuel, depth + 1)?;
                for right in std::iter::once(second).chain(rest) {
                    let (e0, e1) = (Box::new(acc), read(*right, fuel)?);
                    acc = match kind {
                        StrKind::ReUnion => RegExpr::Union { e0, e1 },
                        StrKind::ReInter => RegExpr::Inter { e0, e1 },
                        StrKind::ReConcat => RegExpr::Concat { e0, e1 },
                        _ => RegExpr::Diff { e0, e1 },
                    };
                }
                Ok(acc)
            }
            _ => Err("original language constructor".into()),
        }
    }
}
