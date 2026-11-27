//! The structural validation of the table, the model, and the roots,
//! and the kinds' operand and payload contract.

use super::{
    is_constant, is_re_constructor, word_in_alphabet, StrKind, StrNode, StrPayload,
    StrRefusalReason, StrSort, StrValue,
};

/// Validates the table, the model, and the roots: the first structural
/// violation, the model's length, then nodes in table order and then the
/// roots, naming the node or the constant, or `Ok(())`. A model with a
/// slot past the table is refused at that slot, a slot no node owns; a
/// model value for a node that is not a constant is malformed; a
/// constant without a model value is missing; a model word above the
/// alphabet is refused; a root at or past the table, or not Boolean, is
/// a refusal, never a false original.
pub(super) fn validate(
    table: &[StrNode],
    model: &[Option<StrValue>],
    assertions: &[u32],
    assumptions: &[u32],
) -> Result<(), (u32, StrRefusalReason)> {
    let n = table.len();
    if n > u32::MAX as usize {
        return Err((0, StrRefusalReason::TableTooLong));
    }
    if model.len() > n {
        return Err((n as u32, StrRefusalReason::ModelLength));
    }
    for (i, node) in table.iter().enumerate() {
        let i = i as u32;
        for &arg in node.args() {
            if arg >= n as u32 {
                return Err((i, StrRefusalReason::OperandOutOfTable));
            }
            if arg >= i {
                return Err((i, StrRefusalReason::ForwardOperand));
            }
        }
        check_contract(
            i,
            node,
            |j| table[j as usize].sort(),
            |j| table[j as usize].kind(),
        )?;
        match model.get(i as usize).and_then(Option::as_ref) {
            None if is_constant(node.kind()) => {
                return Err((i, StrRefusalReason::ModelValueMissing));
            }
            Some(_) if !is_constant(node.kind()) => {
                return Err((i, StrRefusalReason::ModelValueOnNonConstant));
            }
            Some(v) => check_model_value(i, node.kind(), v)?,
            None => {}
        }
    }
    for &root in assertions.iter().chain(assumptions.iter()) {
        if root >= n as u32 {
            return Err((root, StrRefusalReason::RootOutOfTable));
        }
        if table[root as usize].sort() != StrSort::Bool {
            return Err((root, StrRefusalReason::RootNotBoolean));
        }
    }
    Ok(())
}

/// Checks the model value against the constant's sort; a word value is
/// also checked against the alphabet, code point by code point.
fn check_model_value(
    i: u32,
    kind: StrKind,
    value: &StrValue,
) -> Result<(), (u32, StrRefusalReason)> {
    match (kind, value) {
        (StrKind::BoolConst, StrValue::Bool(_)) | (StrKind::IntConst, StrValue::Int(_)) => Ok(()),
        (StrKind::StringConst, StrValue::Word(word)) => {
            if word_in_alphabet(word) {
                Ok(())
            } else {
                Err((i, StrRefusalReason::ModelValueOutOfAlphabet))
            }
        }
        _ => Err((i, StrRefusalReason::ModelValueSortMismatch)),
    }
}

/// The kind's contract: the operand count, the operand sorts, a
/// constructor node where a language constructor's operand requires
/// one, the declared result sort, and the payload; the first
/// violation, naming the node.
fn check_contract(
    i: u32,
    node: &StrNode,
    sort_of: impl Fn(u32) -> StrSort,
    kind_of: impl Fn(u32) -> StrKind,
) -> Result<(), (u32, StrRefusalReason)> {
    let args = node.args();
    let bad = |reason: StrRefusalReason| (i, reason);
    let no_args = || {
        if args.is_empty() {
            Ok(())
        } else {
            Err(bad(StrRefusalReason::OperandCount))
        }
    };
    let fixed = |wants: &[StrSort]| {
        if args.len() != wants.len() {
            return Err(bad(StrRefusalReason::OperandCount));
        }
        for (&arg, &want) in args.iter().zip(wants) {
            if sort_of(arg) != want {
                return Err(bad(StrRefusalReason::OperandSort));
            }
            if want == StrSort::RegLan && !is_re_constructor(kind_of(arg)) {
                return Err(bad(StrRefusalReason::OperandNotConstructor));
            }
        }
        Ok(())
    };
    let uniform = |min: usize, want: StrSort| {
        if args.len() < min {
            return Err(bad(StrRefusalReason::OperandCount));
        }
        for &arg in args {
            if sort_of(arg) != want {
                return Err(bad(StrRefusalReason::OperandSort));
            }
            if want == StrSort::RegLan && !is_re_constructor(kind_of(arg)) {
                return Err(bad(StrRefusalReason::OperandNotConstructor));
            }
        }
        Ok(())
    };
    let any_sort = |min: usize| {
        if args.len() < min {
            return Err(bad(StrRefusalReason::OperandCount));
        }
        let first = sort_of(args[0]);
        for &arg in &args[1..] {
            if sort_of(arg) != first {
                return Err(bad(StrRefusalReason::OperandSort));
            }
        }
        Ok(())
    };
    let result = |want: StrSort| {
        if node.sort() == want {
            Ok(())
        } else {
            Err(bad(StrRefusalReason::ResultSortMismatch))
        }
    };
    let payload = |want: &str| match node.payload() {
        StrPayload::None => Err(bad(StrRefusalReason::PayloadMissing)),
        other if !payload_is_shape(other, want) => Err(bad(StrRefusalReason::PayloadWrongKind)),
        _ => Ok(()),
    };
    let payload_word_check = || match node.payload() {
        StrPayload::Word(word) if word_in_alphabet(word) => Ok(()),
        StrPayload::Word(_) => Err(bad(StrRefusalReason::PayloadOutOfAlphabet)),
        StrPayload::None => Err(bad(StrRefusalReason::PayloadMissing)),
        _ => Err(bad(StrRefusalReason::PayloadWrongKind)),
    };
    let payload_range_check = || match node.payload() {
        StrPayload::ReRange(lo, hi) if word_in_alphabet(lo) && word_in_alphabet(hi) => Ok(()),
        StrPayload::ReRange(_, _) => Err(bad(StrRefusalReason::PayloadOutOfAlphabet)),
        StrPayload::None => Err(bad(StrRefusalReason::PayloadMissing)),
        _ => Err(bad(StrRefusalReason::PayloadWrongKind)),
    };
    match node.kind() {
        StrKind::BoolConst => no_args().and(result(StrSort::Bool)),
        StrKind::IntConst => no_args().and(result(StrSort::Int)),
        StrKind::StringConst => no_args().and(result(StrSort::String)),
        StrKind::RegLanConst => Err(bad(StrRefusalReason::RegLanConstant)),
        StrKind::BoolLit => no_args().and(result(StrSort::Bool)).and(payload("Bool")),
        StrKind::IntLit => no_args().and(result(StrSort::Int)).and(payload("Int")),
        StrKind::WordLit => no_args()
            .and(result(StrSort::String))
            .and(payload_word_check()),
        StrKind::ReNone | StrKind::ReAll | StrKind::ReAllChar => {
            no_args().and(result(StrSort::RegLan))
        }
        StrKind::ReToRe => no_args()
            .and(result(StrSort::RegLan))
            .and(payload_word_check()),
        StrKind::ReRange => no_args()
            .and(result(StrSort::RegLan))
            .and(payload_range_check()),
        StrKind::RePow => fixed(&[StrSort::RegLan])
            .and(result(StrSort::RegLan))
            .and(payload("RePow")),
        StrKind::ReLoop => fixed(&[StrSort::RegLan])
            .and(result(StrSort::RegLan))
            .and(payload("ReLoop")),
        StrKind::Not => fixed(&[StrSort::Bool]).and(result(StrSort::Bool)),
        StrKind::IntNeg => fixed(&[StrSort::Int]).and(result(StrSort::Int)),
        StrKind::StrLen => fixed(&[StrSort::String]).and(result(StrSort::Int)),
        StrKind::StrAt => fixed(&[StrSort::String, StrSort::Int]).and(result(StrSort::String)),
        StrKind::StrSubstr => {
            fixed(&[StrSort::String, StrSort::Int, StrSort::Int]).and(result(StrSort::String))
        }
        StrKind::StrIndexof => {
            fixed(&[StrSort::String, StrSort::String, StrSort::Int]).and(result(StrSort::Int))
        }
        StrKind::StrContains
        | StrKind::StrPrefixof
        | StrKind::StrSuffixof
        | StrKind::StrLt
        | StrKind::StrLe => fixed(&[StrSort::String, StrSort::String]).and(result(StrSort::Bool)),
        StrKind::StrReplace | StrKind::StrReplaceAll => {
            fixed(&[StrSort::String, StrSort::String, StrSort::String]).and(result(StrSort::String))
        }
        StrKind::StrReplaceRe | StrKind::StrReplaceReAll => {
            fixed(&[StrSort::String, StrSort::RegLan, StrSort::String]).and(result(StrSort::String))
        }
        StrKind::StrIsDigit => fixed(&[StrSort::String]).and(result(StrSort::Bool)),
        StrKind::StrToInt => fixed(&[StrSort::String]).and(result(StrSort::Int)),
        StrKind::StrFromInt => fixed(&[StrSort::Int]).and(result(StrSort::String)),
        StrKind::StrToCode => fixed(&[StrSort::String]).and(result(StrSort::Int)),
        StrKind::StrFromCode => fixed(&[StrSort::Int]).and(result(StrSort::String)),
        StrKind::StrInRe => fixed(&[StrSort::String, StrSort::RegLan]).and(result(StrSort::Bool)),
        StrKind::Implies => fixed(&[StrSort::Bool, StrSort::Bool]).and(result(StrSort::Bool)),
        StrKind::IntAdd | StrKind::IntSub | StrKind::IntMul | StrKind::IntDiv | StrKind::IntMod => {
            fixed(&[StrSort::Int, StrSort::Int]).and(result(StrSort::Int))
        }
        StrKind::IntLt | StrKind::IntLe | StrKind::IntGt | StrKind::IntGe => {
            fixed(&[StrSort::Int, StrSort::Int]).and(result(StrSort::Bool))
        }
        StrKind::ReStar | StrKind::RePlus | StrKind::ReOpt | StrKind::ReComp => {
            fixed(&[StrSort::RegLan]).and(result(StrSort::RegLan))
        }
        StrKind::ReDiff => fixed(&[StrSort::RegLan, StrSort::RegLan]).and(result(StrSort::RegLan)),
        StrKind::Ite => {
            if args.len() != 3 {
                return Err(bad(StrRefusalReason::OperandCount));
            }
            if sort_of(args[0]) != StrSort::Bool {
                return Err(bad(StrRefusalReason::OperandSort));
            }
            let s = sort_of(args[1]);
            if sort_of(args[2]) != s {
                return Err(bad(StrRefusalReason::OperandSort));
            }
            result(s)
        }
        StrKind::And | StrKind::Or | StrKind::Xor => {
            uniform(2, StrSort::Bool).and(result(StrSort::Bool))
        }
        StrKind::Equal | StrKind::Distinct => any_sort(2).and(result(StrSort::Bool)),
        StrKind::StrConcat => uniform(2, StrSort::String).and(result(StrSort::String)),
        StrKind::ReConcat | StrKind::ReUnion | StrKind::ReInter => {
            uniform(2, StrSort::RegLan).and(result(StrSort::RegLan))
        }
    }
}

/// Whether the payload carries the shape the kind named by `want`
/// carries; a payload of another shape is refused.
fn payload_is_shape(payload: &StrPayload, want: &str) -> bool {
    matches!(
        (want, payload),
        ("Bool", StrPayload::Bool(_))
            | ("Int", StrPayload::Int(_))
            | ("Word", StrPayload::Word(_))
            | ("ReRange", StrPayload::ReRange(_, _))
            | ("RePow", StrPayload::RePow(_))
            | ("ReLoop", StrPayload::ReLoop(_, _))
    )
}
