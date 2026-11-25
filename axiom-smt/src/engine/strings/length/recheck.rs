//! The witness re-check: the original script lowered to the independent
//! evaluator's node table, the words and integers as its model, and the
//! evaluator's verdict on every assertion.

use crate::certify::string_eval::{
    evaluate, StrEvalResult, StrKind, StrNode, StrPayload, StrSort, StrValue, WorkBudget,
};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::engine::strings::RegExpr;
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

use super::{Formula, IntRelation, IntTerm, Piece, Script};

struct Table {
    nodes: Vec<StrNode>,
}

impl Table {
    fn push(&mut self, node: StrNode) -> u32 {
        self.nodes.push(node);
        self.nodes.len() as u32 - 1
    }

    fn op(&mut self, kind: StrKind, sort: StrSort, args: Vec<u32>) -> u32 {
        self.push(StrNode::op(kind, sort, args))
    }

    fn word(&mut self, word: &[CodePoint]) -> u32 {
        let points: Vec<u32> = word.iter().map(|c| c.as_u32()).collect();
        self.push(StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::from(&points[..])),
        ))
    }

    fn int(&mut self, value: ExactInteger) -> u32 {
        self.push(StrNode::literal(
            StrKind::IntLit,
            StrSort::Int,
            StrPayload::Int(value),
        ))
    }

    /// `kind` over the operands, folded left two at a time; one operand
    /// is itself, none is the integer `empty`.
    fn fold(&mut self, kind: StrKind, sort: StrSort, args: Vec<u32>, empty: i64) -> u32 {
        let mut it = args.into_iter();
        let Some(mut acc) = it.next() else {
            return self.int(ExactInteger::from(empty));
        };
        for next in it {
            acc = self.op(kind, sort, vec![acc, next]);
        }
        acc
    }

    fn term(&mut self, script: &Script, term: &IntTerm) -> u32 {
        match term {
            IntTerm::Const(c) => self.int(c.clone()),
            IntTerm::Len(x) => self.op(StrKind::StrLen, StrSort::Int, vec![*x]),
            IntTerm::Var(i) => script.string_vars + *i,
            IntTerm::Add(parts) | IntTerm::Sub(parts) | IntTerm::Mul(parts) => {
                let args: Vec<u32> = parts.iter().map(|p| self.term(script, p)).collect();
                let (kind, empty) = match term {
                    IntTerm::Add(_) => (StrKind::IntAdd, 0),
                    IntTerm::Sub(_) => (StrKind::IntSub, 0),
                    _ => (StrKind::IntMul, 1),
                };
                self.fold(kind, StrSort::Int, args, empty)
            }
            IntTerm::Neg(inner) => {
                let arg = self.term(script, inner);
                self.op(StrKind::IntNeg, StrSort::Int, vec![arg])
            }
        }
    }

    fn language(&mut self, e: &RegExpr) -> u32 {
        let word =
            |w: &[CodePoint]| Word::from(&w.iter().map(|c| c.as_u32()).collect::<Vec<_>>()[..]);
        let re = |kind, args| StrNode::op(kind, StrSort::RegLan, args);
        match e {
            RegExpr::None => self.push(re(StrKind::ReNone, vec![])),
            RegExpr::All => self.push(re(StrKind::ReAll, vec![])),
            RegExpr::AllChar => self.push(re(StrKind::ReAllChar, vec![])),
            RegExpr::ToRe { word: w } => self.push(StrNode::op_with_payload(
                StrKind::ReToRe,
                StrSort::RegLan,
                vec![],
                StrPayload::Word(word(w)),
            )),
            RegExpr::Range { lo, hi } => self.push(StrNode::op_with_payload(
                StrKind::ReRange,
                StrSort::RegLan,
                vec![],
                StrPayload::ReRange(word(&[*lo]), word(&[*hi])),
            )),
            RegExpr::Comp(a) | RegExpr::Star(a) | RegExpr::Plus(a) | RegExpr::Opt(a) => {
                let arg = self.language(a);
                let kind = match e {
                    RegExpr::Comp(_) => StrKind::ReComp,
                    RegExpr::Star(_) => StrKind::ReStar,
                    RegExpr::Plus(_) => StrKind::RePlus,
                    _ => StrKind::ReOpt,
                };
                self.push(re(kind, vec![arg]))
            }
            RegExpr::Diff { e0, e1 }
            | RegExpr::Union { e0, e1 }
            | RegExpr::Inter { e0, e1 }
            | RegExpr::Concat { e0, e1 } => {
                let args = vec![self.language(e0), self.language(e1)];
                let kind = match e {
                    RegExpr::Diff { .. } => StrKind::ReDiff,
                    RegExpr::Union { .. } => StrKind::ReUnion,
                    RegExpr::Inter { .. } => StrKind::ReInter,
                    _ => StrKind::ReConcat,
                };
                self.push(re(kind, args))
            }
            RegExpr::Pow { exponent, base } => {
                let arg = self.language(base);
                self.push(StrNode::op_with_payload(
                    StrKind::RePow,
                    StrSort::RegLan,
                    vec![arg],
                    StrPayload::RePow(ExactInteger::from(i64::from(*exponent))),
                ))
            }
            RegExpr::Loop { lower, upper, base } => {
                let arg = self.language(base);
                self.push(StrNode::op_with_payload(
                    StrKind::ReLoop,
                    StrSort::RegLan,
                    vec![arg],
                    StrPayload::ReLoop(
                        ExactInteger::from(i64::from(*lower)),
                        ExactInteger::from(i64::from(*upper)),
                    ),
                ))
            }
        }
    }

    fn formula(&mut self, script: &Script, f: &Formula) -> u32 {
        match f {
            Formula::Bool(b) => self.push(StrNode::literal(
                StrKind::BoolLit,
                StrSort::Bool,
                StrPayload::Bool(*b),
            )),
            Formula::InRe { var, language } => {
                let lang = self.language(language);
                self.op(StrKind::StrInRe, StrSort::Bool, vec![*var, lang])
            }
            Formula::InConcat { pieces, language } => {
                let args: Vec<u32> = pieces
                    .iter()
                    .map(|piece| match piece {
                        Piece::Var(var) => *var,
                        Piece::Word(word) => self.word(word),
                    })
                    .collect();
                let term = match args[..] {
                    [] => self.word(&[]),
                    _ => self.fold(StrKind::StrConcat, StrSort::String, args, 0),
                };
                let lang = self.language(language);
                self.op(StrKind::StrInRe, StrSort::Bool, vec![term, lang])
            }
            Formula::WordIs { var, word } => {
                let lit = self.word(word);
                self.op(StrKind::Equal, StrSort::Bool, vec![*var, lit])
            }
            Formula::Compare(left, relation, right) => {
                let args = vec![self.term(script, left), self.term(script, right)];
                let kind = match relation {
                    IntRelation::Le => StrKind::IntLe,
                    IntRelation::Lt => StrKind::IntLt,
                    IntRelation::Ge => StrKind::IntGe,
                    IntRelation::Gt => StrKind::IntGt,
                    IntRelation::Eq => StrKind::Equal,
                    IntRelation::Distinct => StrKind::Distinct,
                };
                self.op(kind, StrSort::Bool, args)
            }
            Formula::Not(inner) => {
                let arg = self.formula(script, inner);
                self.op(StrKind::Not, StrSort::Bool, vec![arg])
            }
            Formula::And(parts) | Formula::Or(parts) => {
                if parts.is_empty() {
                    let b = matches!(f, Formula::And(_));
                    return self.formula(script, &Formula::Bool(b));
                }
                let args: Vec<u32> = parts.iter().map(|p| self.formula(script, p)).collect();
                if args.len() == 1 {
                    return args[0];
                }
                let kind = if matches!(f, Formula::And(_)) {
                    StrKind::And
                } else {
                    StrKind::Or
                };
                self.op(kind, StrSort::Bool, args)
            }
        }
    }
}

/// The evaluator's verdict on the original script under the words of
/// the string variables and the integers of the integer variables.
pub(super) fn recheck(
    script: &Script,
    words: &[Vec<CodePoint>],
    integers: &[ExactInteger],
    budget: WorkBudget,
    control: &CheckControl,
) -> StrEvalResult {
    let mut table = Table { nodes: Vec::new() };
    let mut model: Vec<Option<StrValue>> = Vec::new();
    for word in words {
        table.push(StrNode::constant(StrSort::String));
        let points: Vec<u32> = word.iter().map(|c| c.as_u32()).collect();
        model.push(Some(StrValue::Word(Word::from(&points[..]))));
    }
    for value in integers {
        table.push(StrNode::constant(StrSort::Int));
        model.push(Some(StrValue::Int(value.clone())));
    }
    let roots: Vec<u32> = script
        .assertions
        .iter()
        .map(|f| table.formula(script, f))
        .collect();
    model.resize(table.nodes.len(), None);
    evaluate(&table.nodes, &model, &roots, &[], control, budget)
}
