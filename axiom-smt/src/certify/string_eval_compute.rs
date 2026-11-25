//! The value of each node under the model: the word, integer, and
//! membership kernels, and equality over each sort.

use super::{
    is_re_constructor, NotBuiltOperation, StrEvalResult, StrIncompleteReason, StrKind, StrNode,
    StrPayload, StrRefusalReason, StrValue,
};
use crate::certify::regex_membership::{Re, RegexBudget, RegexError, RegexInvalid};
use crate::certify::strings::{
    at, concat, contains, from_code, from_int, indexof, is_digit, le, length, lt, prefixof,
    replace, replace_all, substr, suffixof, to_code, to_int, StringError, Word, WordBudget,
};
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;

fn regex_error(node: u32, bound: usize, error: RegexError) -> StrEvalResult {
    match error {
        RegexError::Stopped(reason) => StrEvalResult::Stopped(reason),
        RegexError::Invalid(reason) => StrEvalResult::Refused {
            node,
            reason: match reason {
                RegexInvalid::NaryTooFew => StrRefusalReason::OperandCount,
                RegexInvalid::RangeEndpointNotSingleton => StrRefusalReason::PayloadWrongKind,
                RegexInvalid::ChildNotLower => StrRefusalReason::ForwardOperand,
            },
        },
        RegexError::Incomplete { .. } => StrEvalResult::Incomplete {
            node,
            reason: StrIncompleteReason::WorkBound { bound },
        },
    }
}

#[cfg(test)]
#[test]
fn regex_invalid_structure_keeps_its_refusal_kind() {
    for (invalid, reason) in [
        (RegexInvalid::NaryTooFew, StrRefusalReason::OperandCount),
        (
            RegexInvalid::RangeEndpointNotSingleton,
            StrRefusalReason::PayloadWrongKind,
        ),
        (
            RegexInvalid::ChildNotLower,
            StrRefusalReason::ForwardOperand,
        ),
    ] {
        assert_eq!(
            regex_error(7, 100, RegexError::Invalid(invalid)),
            StrEvalResult::Refused { node: 7, reason }
        );
    }
}

/// A word kernel's result occupies at most four MiB of code-point storage.
const MAX_WORD_LENGTH: usize = 1 << 20;

/// The membership kernel's table of the regular-language sub-table,
/// built on first use.
pub(super) fn re_table_of<'a>(
    table: &[StrNode],
    slot: &'a mut Option<(Re, Vec<u32>)>,
) -> &'a (Re, Vec<u32>) {
    slot.get_or_insert_with(|| {
        // The contract validated every constructor node: child order and
        // operand counts; the construction cannot fail.
        build_re_table(table)
            .unwrap_or_else(|e| unreachable!("constructor nodes are contract-checked: {e:?}"))
    })
}

/// Builds the membership kernel's node table for the regular-language
/// sub-table: the constructor nodes, in table order, with the
/// constructor's children mapped onto the sub-table's ids. Every
/// constructor precedes its parent in the table, so the map is
/// complete before it is read.
fn build_re_table(table: &[StrNode]) -> Result<(Re, Vec<u32>), RegexError> {
    let mut re = Re::new();
    let mut id = vec![u32::MAX; table.len()];
    for (idx, node) in table.iter().enumerate() {
        if !is_re_constructor(node.kind()) {
            continue;
        }
        let children: Vec<u32> = node.args().iter().map(|&a| id[a as usize]).collect();
        let rid = match node.kind() {
            StrKind::ReNone => re.none(),
            StrKind::ReAll => re.all(),
            StrKind::ReAllChar => re.allchar(),
            StrKind::ReToRe => match node.payload() {
                StrPayload::Word(w) => re.to_re(w.clone()),
                _ => unreachable!("payload shape checked by check_contract"),
            },
            StrKind::ReRange => match node.payload() {
                StrPayload::ReRange(lo, hi) => re.range(lo.clone(), hi.clone()),
                _ => unreachable!("payload shape checked by check_contract"),
            },
            StrKind::ReConcat => re.concat(children),
            StrKind::ReUnion => re.union(children),
            StrKind::ReInter => re.inter(children),
            StrKind::ReStar => re.star(children[0]),
            StrKind::RePlus => re.plus(children[0]),
            StrKind::ReOpt => re.opt(children[0]),
            StrKind::ReComp => re.comp(children[0]),
            StrKind::ReDiff => re.diff(children[0], children[1]),
            StrKind::RePow => match node.payload() {
                StrPayload::RePow(n) => re.pow(children[0], n.clone()),
                _ => unreachable!("payload shape checked by check_contract"),
            },
            StrKind::ReLoop => match node.payload() {
                StrPayload::ReLoop(n1, n2) => re.loop_(children[0], n1.clone(), n2.clone()),
                _ => unreachable!("payload shape checked by check_contract"),
            },
            _ => unreachable!("constructor kinds only"),
        }?;
        id[idx] = rid;
    }
    Ok((re, id))
}

/// Whether two payloads carry equal values; the kinds that carry no
/// payload carry no difference.
fn payload_equal(p: &StrPayload, q: &StrPayload) -> bool {
    match (p, q) {
        (StrPayload::Word(w1), StrPayload::Word(w2)) => w1 == w2,
        (StrPayload::ReRange(l1, h1), StrPayload::ReRange(l2, h2)) => l1 == l2 && h1 == h2,
        (StrPayload::RePow(n1), StrPayload::RePow(n2)) => n1 == n2,
        (StrPayload::ReLoop(n1, m1), StrPayload::ReLoop(n2, m2)) => n1 == n2 && m1 == m2,
        _ => true,
    }
}

/// Structural equality of two constructor structures: the kinds, the
/// payloads, and the children, in lockstep, each pair visited once;
/// the walk is iterative, the pair set bounds shared structures.
fn re_equal(table: &[StrNode], a: u32, b: u32) -> bool {
    let mut stack = vec![(a, b)];
    let mut seen = std::collections::HashSet::new();
    while let Some((x, y)) = stack.pop() {
        let key = (u64::from(x) << 32) | u64::from(y);
        if !seen.insert(key) {
            continue;
        }
        let nx = &table[x as usize];
        let ny = &table[y as usize];
        if nx.kind() != ny.kind() || !payload_equal(nx.payload(), ny.payload()) {
            return false;
        }
        if nx.args().len() != ny.args().len() {
            return false;
        }
        for (&ca, &cb) in nx.args().iter().zip(ny.args()) {
            stack.push((ca, cb));
        }
    }
    true
}
/// Computes the value of node `i` under the model, once every operand
/// has its value; the kernels' stops and refusals pass through typed,
/// naming the node. Validated inputs remain in the alphabet; word kernels
/// enforce the result-length bound.
pub(super) fn compute_value(
    table: &[StrNode],
    values: &[Option<StrValue>],
    model: &[Option<StrValue>],
    i: u32,
    re_table: &mut Option<(Re, Vec<u32>)>,
    control: &CheckControl,
    work: (&mut u128, usize),
) -> Result<StrValue, StrEvalResult> {
    let (remaining, work_limit) = work;
    let node = &table[i as usize];
    let word_budget = WordBudget::new(MAX_WORD_LENGTH);
    let string_err = |e: StringError| match e {
        StringError::Stopped(r) => StrEvalResult::Stopped(r),
        StringError::Incomplete { .. } => StrEvalResult::Incomplete {
            node: i,
            reason: StrIncompleteReason::WordLength {
                bound: MAX_WORD_LENGTH,
            },
        },
        StringError::Invalid(_) => {
            unreachable!("validated inputs cannot refuse here")
        }
    };
    let v = |j: u32| -> &StrValue {
        values[j as usize]
            .as_ref()
            .expect("operands precede their node in table order")
    };
    let value_bool = |j: u32| match v(j) {
        StrValue::Bool(b) => *b,
        _ => unreachable!("operand sort checked by check_contract"),
    };
    let value_int = |j: u32| -> &ExactInteger {
        match v(j) {
            StrValue::Int(n) => n,
            _ => unreachable!("operand sort checked by check_contract"),
        }
    };
    let value_word = |j: u32| -> &Word {
        match v(j) {
            StrValue::Word(w) => w,
            _ => unreachable!("operand sort checked by check_contract"),
        }
    };
    let value_lang = |j: u32| -> u32 {
        match v(j) {
            StrValue::RegLan(r) => *r,
            _ => unreachable!("operand sort checked by check_contract"),
        }
    };
    let args = node.args();
    let undecided = || StrEvalResult::Incomplete {
        node: i,
        reason: StrIncompleteReason::LanguageEquality,
    };
    match node.kind() {
        StrKind::BoolConst | StrKind::IntConst | StrKind::StringConst => {
            Ok(model[i as usize].clone().expect("validated model value"))
        }
        StrKind::RegLanConst => Err(StrEvalResult::Refused {
            node: i,
            reason: StrRefusalReason::RegLanConstant,
        }),
        StrKind::BoolLit => match node.payload() {
            StrPayload::Bool(b) => Ok(StrValue::Bool(*b)),
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::IntLit => match node.payload() {
            StrPayload::Int(n) => Ok(StrValue::Int(n.clone())),
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::WordLit => match node.payload() {
            StrPayload::Word(w) => Ok(StrValue::Word(w.clone())),
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::Not => Ok(StrValue::Bool(!value_bool(args[0]))),
        StrKind::And => Ok(StrValue::Bool(args.iter().all(|&a| value_bool(a)))),
        StrKind::Or => Ok(StrValue::Bool(args.iter().any(|&a| value_bool(a)))),
        StrKind::Xor => Ok(StrValue::Bool(
            args.iter().filter(|&&a| value_bool(a)).count() % 2 == 1,
        )),
        StrKind::Implies => Ok(StrValue::Bool(!value_bool(args[0]) || value_bool(args[1]))),
        StrKind::Ite => {
            let branch = if value_bool(args[0]) {
                args[1]
            } else {
                args[2]
            };
            Ok(v(branch).clone())
        }
        StrKind::Equal => {
            // One decided difference makes the equality false whatever
            // the undecided pairs are.
            let mut any_undecided = false;
            for &a in &args[1..] {
                match relation(table, v(args[0]), v(a)) {
                    Relation::Different => return Ok(StrValue::Bool(false)),
                    Relation::Undecided => any_undecided = true,
                    Relation::Equal => {}
                }
            }
            if any_undecided {
                Err(undecided())
            } else {
                Ok(StrValue::Bool(true))
            }
        }
        StrKind::Distinct => {
            // One decided equal pair makes the distinctness false
            // whatever the undecided pairs are.
            let mut any_undecided = false;
            for a in 0..args.len() {
                for b in a + 1..args.len() {
                    match relation(table, v(args[a]), v(args[b])) {
                        Relation::Equal => return Ok(StrValue::Bool(false)),
                        Relation::Undecided => any_undecided = true,
                        Relation::Different => {}
                    }
                }
            }
            if any_undecided {
                Err(undecided())
            } else {
                Ok(StrValue::Bool(true))
            }
        }
        StrKind::IntAdd => Ok(StrValue::Int(value_int(args[0]).add(value_int(args[1])))),
        StrKind::IntSub => Ok(StrValue::Int(value_int(args[0]).sub(value_int(args[1])))),
        StrKind::IntNeg => Ok(StrValue::Int(value_int(args[0]).neg())),
        StrKind::IntMul => Ok(StrValue::Int(value_int(args[0]).mul(value_int(args[1])))),
        StrKind::IntDiv | StrKind::IntMod => {
            let divisor = value_int(args[1]);
            if divisor.is_zero() {
                return Err(StrEvalResult::Incomplete {
                    node: i,
                    reason: StrIncompleteReason::ZeroDivisor,
                });
            }
            let (quotient, remainder) = value_int(args[0]).to_rug().div_rem_euc(divisor.to_rug());
            let value = if node.kind() == StrKind::IntDiv {
                quotient
            } else {
                remainder
            };
            Ok(StrValue::Int(ExactInteger::from_rug(value)))
        }
        StrKind::IntLt => Ok(StrValue::Bool(value_int(args[0]) < value_int(args[1]))),
        StrKind::IntLe => Ok(StrValue::Bool(value_int(args[0]) <= value_int(args[1]))),
        StrKind::IntGt => Ok(StrValue::Bool(value_int(args[0]) > value_int(args[1]))),
        StrKind::IntGe => Ok(StrValue::Bool(value_int(args[0]) >= value_int(args[1]))),
        StrKind::StrConcat => {
            // A balanced fold: each round copies every letter at most
            // once, so the work is the total length times the rounds.
            let join = |pair: &[&Word]| -> Result<Word, StrEvalResult> {
                match pair {
                    [s, t] => concat(s, t, &word_budget, control).map_err(string_err),
                    [s] => Ok((*s).clone()),
                    _ => unreachable!("chunks of at most two"),
                }
            };
            let operands: Vec<&Word> = args.iter().map(|&a| value_word(a)).collect();
            let mut round: Vec<Word> = operands.chunks(2).map(join).collect::<Result<_, _>>()?;
            while round.len() > 1 {
                let refs: Vec<&Word> = round.iter().collect();
                round = refs.chunks(2).map(join).collect::<Result<_, _>>()?;
            }
            Ok(StrValue::Word(round.pop().expect("at least two operands")))
        }
        StrKind::StrLen => {
            let n = length(value_word(args[0]), control).map_err(string_err)?;
            Ok(StrValue::Int(n))
        }
        StrKind::StrAt => {
            let w = at(
                value_word(args[0]),
                value_int(args[1]),
                &word_budget,
                control,
            )
            .map_err(string_err)?;
            Ok(StrValue::Word(w))
        }
        StrKind::StrSubstr => {
            let w = substr(
                value_word(args[0]),
                value_int(args[1]),
                value_int(args[2]),
                &word_budget,
                control,
            )
            .map_err(string_err)?;
            Ok(StrValue::Word(w))
        }
        StrKind::StrIndexof => {
            let n = indexof(
                value_word(args[0]),
                value_word(args[1]),
                value_int(args[2]),
                control,
            )
            .map_err(string_err)?;
            Ok(StrValue::Int(n))
        }
        StrKind::StrContains => {
            let b =
                contains(value_word(args[0]), value_word(args[1]), control).map_err(string_err)?;
            Ok(StrValue::Bool(b))
        }
        StrKind::StrPrefixof => {
            let b =
                prefixof(value_word(args[0]), value_word(args[1]), control).map_err(string_err)?;
            Ok(StrValue::Bool(b))
        }
        StrKind::StrSuffixof => {
            let b =
                suffixof(value_word(args[0]), value_word(args[1]), control).map_err(string_err)?;
            Ok(StrValue::Bool(b))
        }
        StrKind::StrLt => {
            let b = lt(value_word(args[0]), value_word(args[1]), control).map_err(string_err)?;
            Ok(StrValue::Bool(b))
        }
        StrKind::StrLe => {
            let b = le(value_word(args[0]), value_word(args[1]), control).map_err(string_err)?;
            Ok(StrValue::Bool(b))
        }
        StrKind::StrReplace => {
            let w = replace(
                value_word(args[0]),
                value_word(args[1]),
                value_word(args[2]),
                &word_budget,
                control,
            )
            .map_err(string_err)?;
            Ok(StrValue::Word(w))
        }
        StrKind::StrReplaceAll => {
            let w = replace_all(
                value_word(args[0]),
                value_word(args[1]),
                value_word(args[2]),
                &word_budget,
                control,
            )
            .map_err(string_err)?;
            Ok(StrValue::Word(w))
        }
        StrKind::StrIsDigit => {
            let b = is_digit(value_word(args[0]), control).map_err(string_err)?;
            Ok(StrValue::Bool(b))
        }
        StrKind::StrToInt => {
            let n = to_int(value_word(args[0]), control).map_err(string_err)?;
            Ok(StrValue::Int(n))
        }
        StrKind::StrFromInt => {
            let w = from_int(value_int(args[0]), &word_budget, control).map_err(string_err)?;
            Ok(StrValue::Word(w))
        }
        StrKind::StrToCode => {
            let n = to_code(value_word(args[0]), control).map_err(string_err)?;
            Ok(StrValue::Int(n))
        }
        StrKind::StrFromCode => {
            let w = from_code(value_int(args[0]), &word_budget, control).map_err(string_err)?;
            Ok(StrValue::Word(w))
        }
        StrKind::StrInRe => {
            let word = value_word(args[0]);
            let root = value_lang(args[1]);
            let (re, id) = re_table_of(table, re_table);
            let available = usize::try_from(*remaining).unwrap_or(usize::MAX);
            let run = re
                .membership_with_evidence(
                    id[root as usize],
                    word,
                    RegexBudget::new(available),
                    control,
                )
                .map_err(|error| regex_error(i, work_limit, error))?;
            *remaining -= run.work as u128;
            Ok(StrValue::Bool(run.member))
        }
        StrKind::StrReplaceRe => Err(StrEvalResult::Incomplete {
            node: i,
            reason: StrIncompleteReason::NotBuilt {
                operation: NotBuiltOperation::ReplaceRe,
            },
        }),
        StrKind::StrReplaceReAll => Err(StrEvalResult::Incomplete {
            node: i,
            reason: StrIncompleteReason::NotBuilt {
                operation: NotBuiltOperation::ReplaceReAll,
            },
        }),
        StrKind::ReNone
        | StrKind::ReAll
        | StrKind::ReAllChar
        | StrKind::ReToRe
        | StrKind::ReRange
        | StrKind::ReConcat
        | StrKind::ReUnion
        | StrKind::ReInter
        | StrKind::ReStar
        | StrKind::RePlus
        | StrKind::ReOpt
        | StrKind::ReComp
        | StrKind::ReDiff
        | StrKind::RePow
        | StrKind::ReLoop => Ok(StrValue::RegLan(i)),
    }
}

/// The decided relation of two values of one sort.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Relation {
    Equal,
    Different,
    /// Two languages whose equality the structure does not decide.
    Undecided,
}

/// The relation of two values of one sort, the sort checked by the
/// contract: words, integers, and Booleans by value; languages equal
/// when their constructor structures are identical, two `str.to_re`
/// singletons by their words, every other pair undecided, since two
/// structures that differ may denote one language.
fn relation(table: &[StrNode], v1: &StrValue, v2: &StrValue) -> Relation {
    let by_value = |same: bool| {
        if same {
            Relation::Equal
        } else {
            Relation::Different
        }
    };
    match (v1, v2) {
        (StrValue::Bool(b1), StrValue::Bool(b2)) => by_value(b1 == b2),
        (StrValue::Int(n1), StrValue::Int(n2)) => by_value(n1 == n2),
        (StrValue::Word(w1), StrValue::Word(w2)) => by_value(w1 == w2),
        (StrValue::RegLan(r1), StrValue::RegLan(r2)) => {
            if re_equal(table, *r1, *r2) {
                return Relation::Equal;
            }
            let (n1, n2) = (&table[*r1 as usize], &table[*r2 as usize]);
            match (n1.kind(), n1.payload(), n2.kind(), n2.payload()) {
                (StrKind::ReToRe, StrPayload::Word(w1), StrKind::ReToRe, StrPayload::Word(w2)) => {
                    by_value(w1 == w2)
                }
                _ => Relation::Undecided,
            }
        }
        _ => unreachable!("operand sort checked by check_contract"),
    }
}
