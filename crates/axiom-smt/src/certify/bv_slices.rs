//! Refute an asserted disjunction by checking each case against the captured
//! disequalities. Extraction and concatenation preserve individual bits.
//! Other words get independent bits, even literals. Thus equivalence proves
//! equality, but different representatives never prove inequality.
use crate::check_control::{CheckControl, StopReason};
use crate::query::{Logic, QuerySnapshot, TermTable};
use crate::term::{BitVectorOperator, Operator};

struct Slices<'a> {
    table: &'a TermTable,
    control: &'a CheckControl,
    words: Vec<Vec<usize>>,
    bits: usize,
}

fn representative(parents: &mut [usize], mut bit: usize) -> usize {
    while parents[bit] != bit {
        parents[bit] = parents[parents[bit]];
        bit = parents[bit];
    }
    bit
}

impl<'a> Slices<'a> {
    fn read(source: &'a QuerySnapshot, control: &'a CheckControl) -> Option<Self> {
        let table = source.term_table();
        let mut words: Vec<Vec<usize>> = Vec::new();
        words.try_reserve_exact(table.query_len()).ok()?;
        let mut bits = 0usize;
        for index in 0..table.query_len() as u32 {
            control.poll().ok()?;
            let node = table.node(index);
            if node.sort == source.bool_sort() {
                words.push(Vec::new());
                continue;
            }
            let width = source.bit_vector_width(node.sort)? as usize;
            control.account_work(width);
            control.poll().ok()?;
            let op = match node.operator {
                Operator::BitVector(id) => source.bit_vector_descriptor(id)?.operator,
                _ => None,
            };
            let mut word = Vec::new();
            word.try_reserve_exact(width).ok()?;
            match (op, table.args(index)) {
                (Some(BitVectorOperator::Extract(high, low)), [arg]) => {
                    word.extend_from_slice(
                        words
                            .get(*arg as usize)?
                            .get(low as usize..=high as usize)?,
                    );
                }
                (Some(BitVectorOperator::Concat), [high, low]) => {
                    let low = words.get(*low as usize)?;
                    let high = words.get(*high as usize)?;
                    if low.len().checked_add(high.len())? != width {
                        return None;
                    }
                    word.extend_from_slice(low);
                    word.extend_from_slice(high);
                }
                _ => {
                    word.extend(bits..bits.checked_add(width)?);
                    bits += width;
                }
            }
            if word.len() != width || width == 0 {
                return None;
            }
            words.push(word);
        }
        Some(Self {
            table,
            control,
            words,
            bits,
        })
    }

    // The public syntax folds variadic connectives into binary trees.
    fn flatten(&self, root: u32, op: Operator, leaves: &mut Vec<u32>) -> Option<()> {
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            self.control.poll().ok()?;
            if self.table.node(id).operator == op {
                let args = self.table.args(id);
                if args.is_empty() {
                    return None;
                }
                stack.try_reserve(args.len()).ok()?;
                stack.extend(args.iter().rev());
            } else {
                leaves.try_reserve(1).ok()?;
                leaves.push(id);
            }
        }
        Some(())
    }

    fn pair(&self, id: u32) -> Option<(&[usize], &[usize])> {
        let &[x, y] = self.table.args(id) else {
            return None;
        };
        let a = self.words.get(x as usize)?;
        let b = self.words.get(y as usize)?;
        (!a.is_empty() && a.len() == b.len()).then_some((a, b))
    }

    fn assume(&self, leaves: &[u32], parents: &mut [usize]) -> Option<()> {
        for &id in leaves {
            self.control.poll().ok()?;
            if self.table.node(id).operator != Operator::Equal {
                continue;
            }
            if let Some((a, b)) = self.pair(id) {
                for (&x, &y) in a.iter().zip(b) {
                    self.control.poll().ok()?;
                    let x = representative(parents, x);
                    parents[x] = representative(parents, y);
                }
            }
        }
        Some(())
    }

    fn excluded(&self, id: u32, parents: &mut [usize], depth: u32) -> Option<bool> {
        self.control.poll().ok()?;
        let pair = match (self.table.node(id).operator, self.table.args(id)) {
            (Operator::Or, args) if !args.is_empty() => {
                for &arg in args {
                    if !self.excluded(arg, parents, depth.checked_sub(1)?)? {
                        return Some(false);
                    }
                }
                return Some(true);
            }
            (Operator::Not, &[eq]) if self.table.node(eq).operator == Operator::Equal => {
                self.pair(eq)
            }
            (Operator::Distinct, _) => self.pair(id),
            _ => None,
        };
        let Some((a, b)) = pair else {
            return Some(false);
        };
        for (&x, &y) in a.iter().zip(b) {
            self.control.poll().ok()?;
            if representative(parents, x) != representative(parents, y) {
                return Some(false);
            }
        }
        Some(true)
    }

    fn refute(&self, source: &QuerySnapshot) -> Option<bool> {
        let mut facts = Vec::new();
        for assertion in source.assertions() {
            self.flatten(self.table.find(assertion.term)?, Operator::And, &mut facts)?;
        }
        let mut base = Vec::new();
        base.try_reserve_exact(self.bits).ok()?;
        base.extend(0..self.bits);
        self.assume(&facts, &mut base)?;
        let mut parents = Vec::new();
        parents.try_reserve_exact(self.bits).ok()?;
        let mut local = Vec::new();
        let mut cases = Vec::new();
        'choices: for &choice in &facts {
            self.control.poll().ok()?;
            if self.table.node(choice).operator != Operator::Or {
                continue;
            }
            cases.clear();
            self.flatten(choice, Operator::Or, &mut cases)?;
            if !cases.iter().any(|&id| {
                matches!(
                    self.table.node(id).operator,
                    Operator::And | Operator::Equal
                )
            }) {
                continue;
            }
            for &case in &cases {
                // Only unconditional equalities carry over between cases.
                local.clear();
                self.flatten(case, Operator::And, &mut local)?;
                self.control.account_work(self.bits);
                self.control.poll().ok()?;
                parents.clone_from(&base);
                self.assume(&local, &mut parents)?;
                let mut conflict = false;
                for &id in facts.iter().chain(&local) {
                    if id != choice && self.excluded(id, &mut parents, 32)? {
                        conflict = true;
                        break;
                    }
                }
                if !conflict {
                    continue 'choices;
                }
            }
            return Some(true);
        }
        Some(false)
    }
}

pub(crate) fn refutes(source: &QuerySnapshot, control: &CheckControl) -> Result<bool, StopReason> {
    if source.config().logic != Logic::QfBv
        || source.is_quantified()
        || source.term_table().query_len() > 16_384
        || source.original_view().is_err()
    {
        return Ok(false);
    }
    let probe = control.within_work(1 << 20);
    let result = Slices::read(source, &probe).and_then(|s| s.refute(source));
    control.propagate_stop(&probe)?;
    control.poll()?;
    Ok(result == Some(true))
}
