//! The work charge of each node, checked against the remaining budget
//! before the node's work runs.

use std::collections::HashSet;

use super::{is_re_constructor, StrKind, StrNode, StrPayload, StrValue};
use crate::certify::regex_membership::Re;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;

/// A constant-time upper bound on decimal digits, without rendering the integer.
pub(super) fn decimal_digits(n: &ExactInteger) -> usize {
    if let Some(small) = n.as_small() {
        let mut v = i128::from(small).unsigned_abs();
        if v == 0 {
            return 1;
        }
        let mut digits = 0;
        while v > 0 {
            v /= 10;
            digits += 1;
        }
        digits
    } else {
        // Three decimal digits cover each started byte of the magnitude.
        usize::try_from(n.significant_bits().div_ceil(8))
            .unwrap_or(usize::MAX)
            .saturating_mul(3)
    }
}

#[derive(Clone, Copy, Default)]
struct ReachSize {
    nodes: u128,
    edges: u128,
    payload: u128,
}

fn payload_size(payload: &StrPayload) -> u128 {
    match payload {
        StrPayload::Word(w) => w.len() as u128,
        StrPayload::ReRange(lo, hi) => lo.len() as u128 + hi.len() as u128,
        StrPayload::RePow(n) => decimal_digits(n) as u128,
        StrPayload::ReLoop(lo, hi) => decimal_digits(lo) as u128 + decimal_digits(hi) as u128,
        _ => 0,
    }
}

fn charge(total: &mut u128, units: u128, remaining: u128) -> bool {
    match total.checked_add(units) {
        Some(next) if next <= remaining => {
            *total = next;
            true
        }
        _ => false,
    }
}

/// Cached language sizes and the membership kernel's table.
pub(super) struct LanguageSizes {
    reach: Vec<Option<ReachSize>>,
    setup: Option<u128>,
    pub(super) re_table: Option<(Re, Vec<u32>)>,
}

impl LanguageSizes {
    pub(super) fn new() -> Self {
        Self {
            reach: Vec::new(),
            setup: None,
            re_table: None,
        }
    }

    fn reach(
        &mut self,
        table: &[StrNode],
        root: u32,
        total: &mut u128,
        remaining: u128,
        control: &CheckControl,
    ) -> Result<Option<ReachSize>, StopReason> {
        if self.reach.is_empty() {
            if !charge(total, table.len() as u128, remaining) {
                return Ok(None);
            }
            self.reach.resize(table.len(), None);
        }
        if let Some(size) = self.reach[root as usize] {
            return Ok(Some(size));
        }
        if !charge(total, 4, remaining) {
            return Ok(None);
        }
        let mut stack = vec![root];
        let mut seen = HashSet::new();
        seen.insert(root);
        let mut size = ReachSize::default();
        while let Some(x) = stack.pop() {
            let node = &table[x as usize];
            let edges = node.args().len() as u128;
            if !charge(total, 1 + edges, remaining) {
                return Ok(None);
            }
            control.poll()?;
            size.nodes += 1;
            size.edges += edges;
            size.payload += payload_size(node.payload());
            for &arg in node.args() {
                if is_re_constructor(table[arg as usize].kind()) && seen.insert(arg) {
                    stack.push(arg);
                }
            }
        }
        self.reach[root as usize] = Some(size);
        Ok(Some(size))
    }

    fn membership_overhead(
        &mut self,
        table: &[StrNode],
        remaining: u128,
        control: &CheckControl,
    ) -> Result<Option<u128>, StopReason> {
        let mut setup = self.setup.unwrap_or(3 * table.len() as u128);
        if setup.max(64) > remaining {
            return Ok(None);
        }
        if self.setup.is_none() {
            for node in table {
                if is_re_constructor(node.kind()) {
                    // Three reach walks, prefix arrays, constructor edges
                    // and payload copies, including unreachable constructors.
                    setup += 16 + 12 * node.args().len() as u128 + 2 * payload_size(node.payload());
                    if setup > remaining {
                        return Ok(None);
                    }
                }
                control.poll()?;
            }
            self.setup = Some(setup);
        }
        Ok(Some(setup.max(64)))
    }
}

/// The pairwise rounds of a balanced fold of `operands` words: each
/// round copies every letter at most once.
pub(super) fn concat_rounds(operands: usize) -> u32 {
    usize::BITS - operands.saturating_sub(1).leading_zeros()
}

/// The charged work of node `i`, an upper bound on the loops the
/// kernels run for it: the word functions charge the operand lengths,
/// membership reserves table setup here and charges its bounded kernel
/// during computation, exact-integer arithmetic charges the operand digit
/// counts, `ite` charges the copy of the chosen value, `distinct` one
/// unit per compared pair; a base unit per node. A charge that already
/// exceeds `remaining` returns early, before the rest of its own count.
/// `Ok(None)` where the charge itself overflows, a work bound already
/// exceeded, reported, never wrapped; `Err` where the control stopped.
pub(super) fn node_cost(
    table: &[StrNode],
    values: &[Option<StrValue>],
    i: u32,
    sizes: &mut LanguageSizes,
    remaining: u128,
    control: &CheckControl,
) -> Result<Option<u128>, StopReason> {
    let args = table[i as usize].args();
    match table[i as usize].kind() {
        StrKind::Equal => {
            let mut c = (4 * (args.len() - 1) as u128).max(4);
            if c > remaining {
                return Ok(None);
            }
            for &b in &args[1..] {
                match pair_cost(table, values, (args[0], b), sizes, remaining - c, control)? {
                    Some(pc) => c = c.saturating_add(pc),
                    None => return Ok(None),
                }
                if c > remaining {
                    return Ok(Some(c));
                }
            }
            Ok(Some(c))
        }
        StrKind::Distinct => {
            let k = args.len() as u128;
            let mut c: u128 = 4 + k * (k - 1) / 2;
            if c > remaining {
                return Ok(Some(c));
            }
            if matches!(values[args[0] as usize], Some(StrValue::Word(_))) {
                let base = c;
                let mut letters = 0u128;
                for &arg in args {
                    let Some(StrValue::Word(word)) = &values[arg as usize] else {
                        return Ok(None);
                    };
                    letters += word.len() as u128;
                    // Twice each pair's shorter length is at most its sum.
                    let Some(weighted) = letters.checked_mul(k - 1).and_then(|n| n.checked_mul(3))
                    else {
                        return Ok(None);
                    };
                    c = base + weighted.div_ceil(2);
                    if c > remaining {
                        return Ok(Some(c));
                    }
                    control.poll()?;
                }
                return Ok(Some(c));
            }
            for a in 0..args.len() {
                control.poll()?;
                for b in a + 1..args.len() {
                    match pair_cost(
                        table,
                        values,
                        (args[a], args[b]),
                        sizes,
                        remaining - c,
                        control,
                    )? {
                        Some(pc) => c = c.saturating_add(pc),
                        None => return Ok(None),
                    }
                    if c > remaining {
                        return Ok(Some(c));
                    }
                }
            }
            Ok(Some(c))
        }
        StrKind::StrInRe => {
            // Membership charges its selected kernel against the remaining budget.
            let (Some(StrValue::Word(_)), Some(StrValue::RegLan(_))) =
                (&values[args[0] as usize], &values[args[1] as usize])
            else {
                return Ok(None);
            };
            let Some(overhead) = sizes.membership_overhead(table, remaining, control)? else {
                return Ok(None);
            };
            Ok(Some(overhead))
        }
        StrKind::StrConcat => {
            let operands = 8 * args.len() as u128;
            let mut c = 4;
            if !charge(&mut c, operands, remaining) {
                return Ok(None);
            }
            let rounds = u128::from(concat_rounds(args.len()));
            let mut letters = 0;
            for &arg in args {
                let Some(StrValue::Word(word)) = &values[arg as usize] else {
                    return Ok(None);
                };
                letters += word.len() as u128;
                control.poll()?;
            }
            Ok(Some(
                4 + (4 * letters * rounds).max(2 * letters * rounds + operands),
            ))
        }
        _ => Ok(local_cost(table, values, i)),
    }
}

/// The charge of a node whose work reads its own operands only.
fn local_cost(table: &[StrNode], values: &[Option<StrValue>], i: u32) -> Option<u128> {
    let node = &table[i as usize];
    let word_len = |j: u32| -> Option<usize> {
        match &values[j as usize] {
            Some(StrValue::Word(w)) => Some(w.len()),
            _ => None,
        }
    };
    let digits = |j: u32| -> usize {
        match &values[j as usize] {
            Some(StrValue::Int(n)) => decimal_digits(n),
            _ => 1,
        }
    };
    let word_len_arg = |k: usize| -> Option<usize> { word_len(node.args()[k]) };
    let cost = match node.kind() {
        StrKind::WordLit => match node.payload() {
            StrPayload::Word(w) => 4 + w.len() as u128,
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::IntLit => match node.payload() {
            StrPayload::Int(n) => 4 + decimal_digits(n) as u128,
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::StrSubstr => {
            let s = word_len_arg(0)? as u128;
            4 + 4 * s
        }
        StrKind::StrIndexof => {
            let s = word_len_arg(0)? as u128;
            let t = word_len_arg(1)? as u128;
            4 + 4 * s * t
        }
        StrKind::StrContains => {
            let s = word_len_arg(0)? as u128;
            let t = word_len_arg(1)? as u128;
            4 + 4 * s * t
        }
        StrKind::StrPrefixof | StrKind::StrSuffixof => {
            let s = word_len_arg(0)? as u128;
            let t = word_len_arg(1)? as u128;
            4 + 4 * s.min(t)
        }
        StrKind::StrLt => {
            let s = word_len_arg(0)? as u128;
            let t = word_len_arg(1)? as u128;
            4 + 4 * (s.min(t) + 1)
        }
        StrKind::StrLe => {
            let s = word_len_arg(0)? as u128;
            let t = word_len_arg(1)? as u128;
            4 + 4 * (s.min(t) + 2)
        }
        StrKind::StrReplace | StrKind::StrReplaceAll => {
            let s = word_len_arg(0)? as u128;
            let t = word_len_arg(1)? as u128;
            let r = word_len_arg(2)? as u128;
            let replacements = if node.kind() == StrKind::StrReplace {
                s.max(1)
            } else {
                s
            };
            4 + 4 * (s * t + 2 * s + replacements * r)
        }
        StrKind::StrToInt => {
            let s = word_len_arg(0)? as u128;
            4 + 4 * (s * s + s + 1)
        }
        StrKind::StrFromInt => {
            let d = digits(node.args()[0]) as u128;
            match &values[node.args()[0] as usize] {
                Some(StrValue::Int(n)) if n.is_negative() => 4,
                _ => 4 + 4 * (d * d + d + 1),
            }
        }
        StrKind::IntAdd | StrKind::IntSub => {
            4 + 8 * (digits(node.args()[0]) as u128 + digits(node.args()[1]) as u128)
        }
        StrKind::IntNeg => 4 + 8 * digits(node.args()[0]) as u128,
        StrKind::IntMul | StrKind::IntDiv | StrKind::IntMod => {
            let a = digits(node.args()[0]) as u128;
            let b = digits(node.args()[1]) as u128;
            4 + 8 * a * b + 8 * (a + b)
        }
        StrKind::IntLt | StrKind::IntLe | StrKind::IntGt | StrKind::IntGe => {
            4 + 4 * (digits(node.args()[0]) as u128 + digits(node.args()[1]) as u128)
        }
        StrKind::Not | StrKind::And | StrKind::Or | StrKind::Xor | StrKind::Implies => {
            1 + node.args().len() as u128
        }
        StrKind::Ite => {
            // The chosen branch's value is copied into the node's own.
            let chosen = match values[node.args()[0] as usize] {
                Some(StrValue::Bool(true)) => node.args()[1],
                Some(StrValue::Bool(false)) => node.args()[2],
                _ => return None,
            };
            let copied = match values[chosen as usize].as_ref()? {
                StrValue::Word(w) => w.len(),
                StrValue::Int(n) => decimal_digits(n),
                StrValue::Bool(_) | StrValue::RegLan(_) => 0,
            };
            8 + 4 * copied as u128
        }
        StrKind::ReToRe => match node.payload() {
            StrPayload::Word(w) => 4 + 4 * w.len() as u128,
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::ReRange => match node.payload() {
            StrPayload::ReRange(lo, hi) => 4 + 4 * (lo.len() + hi.len()) as u128,
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::RePow => match node.payload() {
            StrPayload::RePow(n) => 4 + 4 * decimal_digits(n) as u128,
            _ => unreachable!("payload shape checked by check_contract"),
        },
        StrKind::ReLoop => match node.payload() {
            StrPayload::ReLoop(n1, n2) => 4 + 4 * (decimal_digits(n1) + decimal_digits(n2)) as u128,
            _ => unreachable!("payload shape checked by check_contract"),
        },
        // Every other node: its one base unit, the not-built operators
        // included; they report before any kernel runs.
        _ => 4,
    };
    Some(cost)
}

/// The charged cost of comparing two values of one sort: words by the
/// shorter length, integers by the digit counts, Booleans flat,
/// languages by constructor pairs, operand edges and payload sizes,
/// including the cost of uncached reach walks; `Ok(None)` where a value is absent.
fn pair_cost(
    table: &[StrNode],
    values: &[Option<StrValue>],
    (a, b): (u32, u32),
    sizes: &mut LanguageSizes,
    remaining: u128,
    control: &CheckControl,
) -> Result<Option<u128>, StopReason> {
    let (Some(va), Some(vb)) = (&values[a as usize], &values[b as usize]) else {
        return Ok(None);
    };
    Ok(Some(match (va, vb) {
        (StrValue::Word(w1), StrValue::Word(w2)) => 3 * w1.len().min(w2.len()) as u128,
        (StrValue::Int(n1), StrValue::Int(n2)) => {
            4 * (decimal_digits(n1) + decimal_digits(n2)) as u128
        }
        (StrValue::RegLan(x), StrValue::RegLan(y)) => {
            let mut cost = 0;
            let Some(rx) = sizes.reach(table, *x, &mut cost, remaining, control)? else {
                return Ok(None);
            };
            let Some(ry) = sizes.reach(table, *y, &mut cost, remaining, control)? else {
                return Ok(None);
            };
            let pairs = rx.nodes.saturating_mul(ry.nodes);
            let edges = rx
                .edges
                .saturating_mul(ry.nodes)
                .min(ry.edges.saturating_mul(rx.nodes));
            let payload = rx
                .payload
                .saturating_mul(ry.nodes)
                .min(ry.payload.saturating_mul(rx.nodes));
            let compared = pairs
                .saturating_add(edges)
                .saturating_add(payload)
                .saturating_mul(4);
            if !charge(&mut cost, compared, remaining) {
                return Ok(None);
            }
            cost
        }
        _ => 4,
    }))
}

#[cfg(test)]
mod tests {
    use super::decimal_digits;
    use crate::exact::ExactInteger;

    #[test]
    fn decimal_digits_bounds_the_rendered_digits_within_a_constant_factor() {
        let mut texts = vec![
            "0".to_owned(),
            "-1".to_owned(),
            "9223372036854775807".to_owned(),
        ];
        for k in [19, 20, 38, 39, 200, 5_000] {
            texts.push(format!("1{}", "0".repeat(k)));
            texts.push(format!("-{}", "9".repeat(k)));
        }
        for text in texts {
            let rendered = text.trim_start_matches('-').len();
            let bound = decimal_digits(&ExactInteger::parse(&text).unwrap());
            assert!(bound >= rendered, "{text}: {bound} < {rendered}");
            assert!(
                bound <= 2 * rendered + 3,
                "{text}: {bound} > 2 * {rendered} + 3"
            );
        }
    }
}
