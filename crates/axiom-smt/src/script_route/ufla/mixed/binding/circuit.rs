use std::collections::{HashMap, HashSet};

use rug::Integer;

use super::{CheckControl, Derivation, Id, Sort};
use crate::certify::bitblast::{check_bit_blast_with, BitBlast, BitRoot, BitWire, WireLit};
use crate::certify::bitblast_compare::check_bv_op_circuit_controlled as check_circuit_inner;
use crate::certify::bitblast_ops::{
    BvOp, BvOpKind, BvOpRecord, BvParameter, BvParameterizedOperation, BvResult,
};
use crate::check_control::ProducerFailure;
use crate::engine::aig::{Aig, AigBudget, AigLit};
use crate::engine::bitblast::Word;

#[derive(Clone)]
pub(in crate::script_route::ufla::mixed) struct Circuit {
    payload: BitBlast<u32>,
    operands: Vec<Vec<BitRoot>>,
    result: Vec<BitRoot>,
}

impl Circuit {
    pub(in crate::script_route::ufla::mixed) fn capture(
        aig: &Aig<'_>,
        operands: &[Word],
        result: &Word,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let roots: Vec<_> = (1..aig.node_count())
            .map(|id| AigLit::of(id, false))
            .collect();
        let lowered = aig
            .lower(&roots, &AigBudget::CONTROLLED, control)
            .map_err(|e| format!("{e:?}"))?;
        let payload = crate::engine::bv_compose::bridge_with(aig, &lowered, control)
            .map_err(|error| format!("{error:?}"))?;
        let wires: HashMap<_, _> = payload
            .identities
            .iter()
            .enumerate()
            .map(|(wire, &node)| (node, wire as u32))
            .collect();
        let project = |word: &Word| {
            (0..word.width())
                .map(|index| {
                    let edge = word.bit(index as usize);
                    if edge.is_constant() {
                        if edge.negated() {
                            BitRoot::True
                        } else {
                            BitRoot::False
                        }
                    } else {
                        BitRoot::Wire(WireLit {
                            wire: wires[&edge.node()],
                            negated: edge.negated(),
                        })
                    }
                })
                .collect()
        };
        Ok(Self {
            payload,
            operands: operands.iter().map(project).collect(),
            result: project(result),
        })
    }
}

impl Derivation<'_> {
    pub(super) fn operation(
        &mut self,
        source: Id,
        head: &super::Head,
        args: &[Id],
    ) -> Result<Id, String> {
        let op = operation(head).ok_or("unrecognized original word operation")?;
        let widths: Vec<_> = args
            .iter()
            .map(|&id| match self.original.arena.sort(id) {
                Sort::BitVec(width) => Ok(*width),
                _ => Err("word operation operand sort"),
            })
            .collect::<Result<_, _>>()?;
        let width = *widths.first().ok_or("word operation without operands")?;
        let mapped: Vec<_> = args.iter().map(|&id| self.mapped(id)).collect();
        let BvOpKind::Bv(kind) = op.kind else {
            return Err("word operation kind".into());
        };
        if matches!(
            kind,
            BvOp::Ult
                | BvOp::Ule
                | BvOp::Ugt
                | BvOp::Uge
                | BvOp::Slt
                | BvOp::Sle
                | BvOp::Sgt
                | BvOp::Sge
        ) {
            if widths != [width, width] || self.original.arena.sort(source) != &Sort::Bool {
                return Err("word predicate binding".into());
            }
            let signed = matches!(kind, BvOp::Slt | BvOp::Sle | BvOp::Sgt | BvOp::Sge);
            let values = mapped
                .iter()
                .map(|&id| if signed { self.signed(id, width) } else { id })
                .collect();
            let predicate = match kind {
                BvOp::Ult | BvOp::Slt => "<",
                BvOp::Ule | BvOp::Sle => "<=",
                BvOp::Ugt | BvOp::Sgt => ">",
                _ => ">=",
            };
            return Ok(self.bool_app(predicate, values));
        }
        let Sort::BitVec(output_width) = self.original.arena.sort(source) else {
            return Err("word result sort".into());
        };
        let output_width = *output_width;
        if !self.real && matches!(kind, BvOp::Add | BvOp::Sub | BvOp::Neg) {
            let arity = if kind == BvOp::Neg { 1 } else { 2 };
            if widths.len() != arity || widths.iter().any(|&w| w != width) || width != output_width
            {
                return Err("modular arithmetic binding".into());
            }
            let value = self.app(if kind == BvOp::Add { "+" } else { "-" }, mapped);
            let modulus = self.number(Integer::from(1) << width);
            return Ok(self.app("mod", vec![value, modulus]));
        }
        if !self.real && matches!(kind, BvOp::ZeroExtend | BvOp::SignExtend) {
            let BvParameter::Count(count) = op.parameter else {
                return Err("extension parameter".into());
            };
            if widths.len() != 1 || width.checked_add(count) != Some(output_width) {
                return Err("extension binding".into());
            }
            return Ok(if kind == BvOp::ZeroExtend {
                mapped[0]
            } else {
                let value = self.signed(mapped[0], width);
                let bound = self.number(Integer::from(1) << output_width);
                self.app("mod", vec![value, bound])
            });
        }
        if !self.real && kind == BvOp::Extract {
            let BvParameter::Extract { high, low } = op.parameter else {
                return Err("extract parameter".into());
            };
            if widths.len() != 1 || low > high || high >= width || output_width != high - low + 1 {
                return Err("extract binding".into());
            }
            let scale = self.number(Integer::from(1) << low);
            let divided = self.app("div", vec![mapped[0], scale]);
            let bound = self.number(Integer::from(1) << output_width);
            return Ok(self.app("mod", vec![divided, bound]));
        }
        if kind == BvOp::Concat {
            if widths.len() != 2 || width.checked_add(widths[1]) != Some(output_width) {
                return Err("concat binding".into());
            }
            let scale = self.number(Integer::from(1) << widths[1]);
            let high = self.app("*", vec![mapped[0], scale]);
            return Ok(self.app("+", vec![high, mapped[1]]));
        }
        self.circuit(source, op, &widths, &mapped, output_width)
    }

    fn signed(&mut self, value: Id, width: u32) -> Id {
        let half = self.number(Integer::from(1) << (width - 1));
        let modulus = self.number(Integer::from(1) << width);
        let positive = self.bool_app("<", vec![value, half]);
        let negative = self.app("-", vec![value, modulus]);
        self.app("ite", vec![positive, value, negative])
    }

    fn input_bit(&mut self, value: Id, width: u32, index: usize) -> Result<Id, String> {
        if self.real {
            return Ok(self.word_bits(value, width)?[index]);
        }
        let two = self.number(Integer::from(2));
        let one = self.number(Integer::from(1));
        let scale = self.number(Integer::from(1) << index);
        let shifted = self.app("div", vec![value, scale]);
        let reduced = self.app("mod", vec![shifted, two]);
        Ok(self.equal(reduced, one))
    }

    fn circuit(
        &mut self,
        source: Id,
        op: BvParameterizedOperation,
        widths: &[u32],
        mapped: &[Id],
        output_width: u32,
    ) -> Result<Id, String> {
        let circuit = self
            .initial
            .circuits
            .get(&source)
            .ok_or("missing original circuit")?;
        if circuit.operands.len() != widths.len()
            || circuit
                .operands
                .iter()
                .zip(widths)
                .any(|(bits, &width)| bits.len() != width as usize)
            || circuit.result.len() != output_width as usize
        {
            return Err("circuit operand or result widths".into());
        }
        let payload = &circuit.payload;
        self.poll()?;
        let accepted =
            check_bit_blast_with(payload, self.control).map_err(|error| match error {
                ProducerFailure::Invalid(error) => format!("{error:?}"),
                ProducerFailure::Stopped(reason) => format!("{reason:?}"),
            })?;
        let record = BvOpRecord {
            op,
            width: widths[0],
            operands: circuit.operands.clone(),
            result: BvResult::Word(circuit.result.clone()),
            ident: source,
        };
        let receipt = check_bv_op_circuit_controlled(&accepted, &record, usize::MAX, self.control)
            .map_err(|e| format!("{e:?}"))?;
        if !receipt.matches(&accepted, &record) {
            return Err("circuit receipt binding".into());
        }
        let mut inputs = HashMap::new();
        let mut owners = HashSet::new();
        for (operand, bits) in circuit.operands.iter().enumerate() {
            for (index, &bit) in bits.iter().enumerate() {
                self.poll()?;
                let BitRoot::Wire(wire) = bit else {
                    return Err("circuit operand is not an input".into());
                };
                if wire.negated
                    || payload.wires[wire.wire as usize] != BitWire::Input
                    || !owners.insert(wire.wire)
                {
                    return Err("circuit input ownership".into());
                }
                let meaning = self.input_bit(mapped[operand], widths[operand], index)?;
                inputs.insert(wire.wire, meaning);
            }
        }
        let mut nodes = Vec::new();
        for (index, wire) in payload.wires.iter().enumerate() {
            self.poll()?;
            let meaning = match *wire {
                BitWire::Input => *inputs.get(&(index as u32)).ok_or("extra circuit input")?,
                BitWire::And(a, b) => {
                    let a = self.edge(BitRoot::Wire(a), &nodes)?;
                    let b = self.edge(BitRoot::Wire(b), &nodes)?;
                    self.bool_app("and", vec![a, b])
                }
            };
            nodes.push(meaning);
        }
        let result = circuit
            .result
            .iter()
            .map(|&root| self.edge(root, &nodes))
            .collect::<Result<Vec<_>, _>>()?;
        self.circuits.insert(source);
        Ok(self.weighted(&result))
    }

    fn edge(&mut self, root: BitRoot, nodes: &[Id]) -> Result<Id, String> {
        Ok(match root {
            BitRoot::True => self.intern(super::Node::Bool(true), Sort::Bool),
            BitRoot::False => self.intern(super::Node::Bool(false), Sort::Bool),
            BitRoot::Wire(wire) => {
                let &id = nodes.get(wire.wire as usize).ok_or("circuit gate order")?;
                if wire.negated {
                    self.bool_app("not", vec![id])
                } else {
                    id
                }
            }
        })
    }
}

fn operation(head: &super::Head) -> Option<BvParameterizedOperation> {
    let (name, parameter) = if let Some(indexed) = head
        .indexed_text()
        .and_then(|head| head.strip_prefix("(_ "))
        .and_then(|s| s.strip_suffix(')'))
    {
        let fields: Vec<_> = indexed.split_whitespace().collect();
        match fields.as_slice() {
            ["extract", high, low] => (
                "extract",
                BvParameter::Extract {
                    high: high.parse().ok()?,
                    low: low.parse().ok()?,
                },
            ),
            [name @ ("zero_extend" | "sign_extend" | "repeat" | "rotate_left" | "rotate_right"), count] => {
                (*name, BvParameter::Count(count.parse().ok()?))
            }
            _ => return None,
        }
    } else {
        (head.as_str(), BvParameter::None)
    };
    let kind = match name {
        "bvneg" => BvOp::Neg,
        "bvadd" => BvOp::Add,
        "bvsub" => BvOp::Sub,
        "bvmul" => BvOp::Mul,
        "bvnot" => BvOp::Not,
        "bvand" => BvOp::And,
        "bvor" => BvOp::Or,
        "bvxor" => BvOp::Xor,
        "bvnand" => BvOp::Nand,
        "bvnor" => BvOp::Nor,
        "bvxnor" => BvOp::Xnor,
        "bvcomp" => BvOp::Comp,
        "bvshl" => BvOp::Shl,
        "bvlshr" => BvOp::Lshr,
        "bvashr" => BvOp::Ashr,
        "bvudiv" => BvOp::Udiv,
        "bvurem" => BvOp::Urem,
        "bvsdiv" => BvOp::Sdiv,
        "bvsrem" => BvOp::Srem,
        "bvsmod" => BvOp::Smod,
        "bvult" => BvOp::Ult,
        "bvule" => BvOp::Ule,
        "bvugt" => BvOp::Ugt,
        "bvuge" => BvOp::Uge,
        "bvslt" => BvOp::Slt,
        "bvsle" => BvOp::Sle,
        "bvsgt" => BvOp::Sgt,
        "bvsge" => BvOp::Sge,
        "concat" => BvOp::Concat,
        "extract" => BvOp::Extract,
        "zero_extend" => BvOp::ZeroExtend,
        "sign_extend" => BvOp::SignExtend,
        "repeat" => BvOp::Repeat,
        "rotate_left" => BvOp::RotateLeft,
        "rotate_right" => BvOp::RotateRight,
        _ => return None,
    };
    Some(BvParameterizedOperation {
        kind: BvOpKind::Bv(kind),
        parameter,
    })
}

#[cfg(not(test))]
use self::check_circuit_inner as check_bv_op_circuit_controlled;

#[cfg(test)]
fn check_bv_op_circuit_controlled(
    accepted: &crate::certify::bitblast::AcceptedBitBlast<u32>,
    record: &BvOpRecord<u32, BitRoot, BvParameterizedOperation>,
    max_work: usize,
    control: &CheckControl,
) -> Result<
    crate::certify::bitblast_compare::AcceptedCircuitOp<u32, BitRoot, BvParameterizedOperation>,
    crate::certify::bitblast_compare::CompareError,
> {
    use crate::certify::bitblast_replay::{BatchRecorder, Route};
    if let Some(mut recorder) = BatchRecorder::begin_from_env(accepted.payload(), control)
        .expect("open checker replay artifact")
    {
        recorder
            .write_record(record, max_work, Route::Structural, control)
            .expect("write checker replay record");
        recorder
            .finish(control)
            .expect("finish checker replay artifact");
    }
    check_circuit_inner(accepted, record, max_work, control)
}

#[cfg(test)]
mod tests {
    use super::super::tests::{derive, frozen};
    use super::*;

    const SOURCE: &str = "(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))
        (assert (= (bvand x y) x))";

    #[test]
    fn rejects_circuit_with_changed_original_operator_operands_or_result() {
        for alteration in 0..7 {
            let mut frozen = frozen(SOURCE, true);
            let circuit = frozen.initial.circuits.values_mut().next().unwrap();
            match alteration {
                0 => {
                    circuit.operands[0].swap(0, 1);
                }
                1 => {
                    circuit.result[0] = circuit.result[1];
                }
                2 => {
                    circuit.result.pop();
                }
                3 => {
                    circuit.operands[1][0] = circuit.operands[0][0];
                }
                4 => {
                    circuit.operands[0].pop();
                }
                5 => {
                    circuit.payload.clauses.pop();
                }
                _ => {
                    circuit.operands.pop();
                }
            }
            assert!(derive(frozen).is_err(), "alteration {alteration}");
        }
        let mut frozen = frozen(SOURCE, true);
        let original = &mut frozen.levels[0][2];
        fn change(form: &mut crate::reader::SExpr) {
            match &mut form.kind {
                crate::reader::SExprKind::Atom(token) if token.text == "bvand" => {
                    token.text = "bvor".into();
                }
                crate::reader::SExprKind::List(items) => items.iter_mut().for_each(change),
                _ => {}
            }
        }
        change(original);
        frozen.original = super::super::ReadCache::mixed(true)
            .read(&frozen.levels)
            .unwrap();
        assert!(derive(frozen).is_err());
    }

    #[test]
    fn rejects_extra_or_missing_circuit_fact() {
        let mut missing = frozen(SOURCE, true);
        missing.initial.circuits.clear();
        assert!(derive(missing).is_err());
        let mut extra = frozen(SOURCE, true);
        let fact = extra.initial.circuits.values().next().unwrap().clone();
        extra.initial.circuits.insert(Id::MAX, fact);
        assert!(derive(extra).is_err());
    }

    #[test]
    fn rejects_indexed_operator_parameter_and_width_changes() {
        for changed in [
            "((_ extract 3 2) x)",
            "((_ extract 3 0) x)",
            "((_ rotate_left 1) x)",
        ] {
            let source = "(declare-const x (_ BitVec 4))(assert (= ((_ extract 2 1) x) #b01))";
            let mut frozen = frozen(source, true);
            let replacement = source.replace("((_ extract 2 1) x)", changed);
            frozen.levels = super::super::tests::levels(&replacement);
            let original = super::super::ReadCache::mixed(true).read(&frozen.levels);
            if let Ok(original) = original {
                frozen.original = original;
            }
            assert!(derive(frozen).is_err(), "{changed}");
        }
    }
}
