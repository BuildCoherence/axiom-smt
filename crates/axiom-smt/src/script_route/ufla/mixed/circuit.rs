use rug::Integer;

use super::super::term::{Arena, Head, Id, Node, Sort};
use super::{syntax, Lowering};
use crate::certify::bv_eval::{BvKind as K, BvPayload as P};
use crate::engine::aig::{Aig, AigLit, NodeKind};
use crate::engine::bitblast::{self as bits, Word};

impl Lowering<'_> {
    fn signed(&mut self, id: Id, width: u32) -> Id {
        let half = self.number(Integer::from(1) << (width - 1));
        let bound = self.number(Integer::from(1) << width);
        let positive = self.arena.bool_app("<", vec![id, half]);
        let negative = self.arena.app("-", vec![id, bound], self.number_sort());
        self.arena
            .app("ite", vec![positive, id, negative], self.number_sort())
    }

    pub(super) fn bv(
        &mut self,
        source_id: Id,
        head: &Head,
        args: &[Id],
        mapped: &[Id],
        source: &Arena,
        sort: &Sort,
    ) -> Result<Id, String> {
        let (kind, payload) = syntax::operation(head).ok_or("unsupported BV operation")?;
        let Sort::BitVec(width) = source.sort(args[0]) else {
            return Err("BV operand sort".into());
        };
        if matches!(
            kind,
            K::BvUlt | K::BvUle | K::BvUgt | K::BvUge | K::BvSlt | K::BvSle | K::BvSgt | K::BvSge
        ) {
            let mut pair = mapped.to_vec();
            if matches!(kind, K::BvSlt | K::BvSle | K::BvSgt | K::BvSge) {
                pair = pair.into_iter().map(|id| self.signed(id, *width)).collect();
            }
            let op = match kind {
                K::BvUlt | K::BvSlt => "<",
                K::BvUle | K::BvSle => "<=",
                K::BvUgt | K::BvSgt => ">",
                _ => ">=",
            };
            return Ok(self.arena.bool_app(op, pair));
        }
        if !self.real && matches!(kind, K::BvAdd | K::BvSub | K::BvNeg) {
            let op = if kind == K::BvAdd { "+" } else { "-" };
            let value = self.arena.app(op, mapped.to_vec(), self.number_sort());
            let bound = self.number(Integer::from(1) << *width);
            return Ok(self
                .arena
                .app("mod", vec![value, bound], self.number_sort()));
        }
        if !self.real && matches!(payload, P::ExtendAmount(_)) {
            return Ok(if kind == K::ZeroExtend {
                mapped[0]
            } else {
                let value = self.signed(mapped[0], *width);
                let Sort::BitVec(out) = sort else {
                    return Err("extension sort".into());
                };
                let bound = self.number(Integer::from(1) << *out);
                self.arena
                    .app("mod", vec![value, bound], self.number_sort())
            });
        }
        if let (false, &P::Extract { high, low }) = (self.real, &payload) {
            let scale = self.number(Integer::from(1) << low);
            let shifted = self
                .arena
                .app("div", vec![mapped[0], scale], self.number_sort());
            let bound = self.number(Integer::from(1) << (high - low + 1));
            return Ok(self
                .arena
                .app("mod", vec![shifted, bound], self.number_sort()));
        }
        if kind == K::Concat {
            let Sort::BitVec(low_width) = source.sort(args[1]) else {
                return Err("concat operand sort".into());
            };
            let scale = self.number(Integer::from(1) << *low_width);
            let high = self
                .arena
                .app("*", vec![mapped[0], scale], self.number_sort());
            return Ok(self
                .arena
                .app("+", vec![high, mapped[1]], self.number_sort()));
        }
        let mut aig = Aig::controlled(self.control);
        let mut inputs = Vec::new();
        let mut words = Vec::new();
        for (&arg, &value) in args.iter().zip(mapped) {
            let Sort::BitVec(w) = source.sort(arg) else {
                return Err("BV operand sort".into());
            };
            let word = bits::input_word(&mut aig, *w).map_err(|e| format!("{e:?}"))?;
            if self.real {
                for (i, bit) in self.bits(value, *w)?.into_iter().enumerate() {
                    inputs.push((word.bit(i).node(), bit));
                }
                words.push(word);
                continue;
            }
            let two = self.number(Integer::from(2));
            let one = self.number(Integer::from(1));
            for i in 0..*w {
                let scale = self.number(Integer::from(1) << i);
                let shifted = self
                    .arena
                    .app("div", vec![value, scale], self.number_sort());
                let bit = self
                    .arena
                    .app("mod", vec![shifted, two], self.number_sort());
                let bit = self.arena.equal(bit, one);
                inputs.push((word.bit(i as usize).node(), bit));
            }
            words.push(word);
        }
        let a = &words[0];
        let b = words.get(1).unwrap_or(a);
        let output = match kind {
            K::BvAdd => bits::add(&mut aig, a, b),
            K::BvSub => bits::sub(&mut aig, a, b),
            K::BvNeg => Ok(bits::negate(&mut aig, a)),
            K::ZeroExtend | K::SignExtend => match payload {
                P::ExtendAmount(n) if kind == K::ZeroExtend => bits::zero_extend(a, n),
                P::ExtendAmount(n) => bits::sign_extend(a, n),
                _ => return Err("extension payload".into()),
            },
            K::Extract => match payload {
                P::Extract { high, low } => bits::extract(a, high, low),
                _ => return Err("extraction payload".into()),
            },
            K::BvNot => Ok(bits::not(a)),
            K::BvAnd => bits::bitwise_and(&mut aig, a, b),
            K::BvOr => bits::bitwise_or(&mut aig, a, b),
            K::BvXor => bits::bitwise_xor(&mut aig, a, b),
            K::BvNand => bits::bitwise_nand(&mut aig, a, b),
            K::BvNor => bits::bitwise_nor(&mut aig, a, b),
            K::BvXnor => bits::bitwise_xnor(&mut aig, a, b),
            K::BvComp => bits::comp(&mut aig, a, b),
            K::BvMul => bits::multiply(&mut aig, a, b),
            K::BvShl => bits::shift::bvshl(&mut aig, a, b),
            K::Bvlshr => bits::shift::bvlshr(&mut aig, a, b),
            K::BvAshr => bits::shift::bvashr(&mut aig, a, b),
            K::BvUdiv => bits::bvudiv(&mut aig, a, b),
            K::BvUrem => bits::bvurem(&mut aig, a, b),
            K::BvSdiv => bits::bvsdiv(&mut aig, a, b),
            K::BvSrem => bits::bvsrem(&mut aig, a, b),
            K::BvSmod => bits::bvsmod(&mut aig, a, b),
            K::Repeat => {
                if let P::RepeatCount(n) = payload {
                    bits::repeat(a, n)
                } else {
                    return Err("repeat payload".into());
                }
            }
            K::RotateLeft => {
                if let P::RotateAmount(n) = payload {
                    Ok(bits::rotate_left(a, n))
                } else {
                    return Err("rotate payload".into());
                }
            }
            K::RotateRight => {
                if let P::RotateAmount(n) = payload {
                    Ok(bits::rotate_right(a, n))
                } else {
                    return Err("rotate payload".into());
                }
            }
            _ => return Err("unsupported BV circuit".into()),
        }
        .map_err(|e| format!("{e:?}"))?;
        aig.check().map_err(|e| format!("{e:?}"))?;
        let circuit = super::binding::Circuit::capture(&aig, &words, &output, self.control)?;
        self.circuits.insert(source_id, circuit);
        self.word(&aig, &inputs, &output)
    }

    fn edge(&mut self, lit: AigLit, nodes: &[Id]) -> Id {
        let id = nodes[lit.node() as usize];
        if lit.negated() {
            self.arena.bool_app("not", vec![id])
        } else {
            id
        }
    }

    fn word(&mut self, aig: &Aig<'_>, inputs: &[(u32, Id)], word: &Word) -> Result<Id, String> {
        let mut nodes = Vec::new();
        for i in 0..aig.node_count() {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            let id = match aig.node_kind(i) {
                NodeKind::False => self.arena.intern(Node::Bool(false), Sort::Bool),
                NodeKind::Input => {
                    inputs
                        .iter()
                        .find(|(n, _)| *n == i)
                        .ok_or("unbound circuit input")?
                        .1
                }
                NodeKind::And(a, b) => {
                    let a = self.edge(a, &nodes);
                    let b = self.edge(b, &nodes);
                    self.arena.bool_app("and", vec![a, b])
                }
            };
            nodes.push(id);
        }
        let output: Vec<_> = (0..word.width())
            .map(|i| self.edge(word.bit(i as usize), &nodes))
            .collect();
        Ok(self.sum(&output))
    }
}
