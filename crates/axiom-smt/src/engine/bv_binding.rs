//! The QF_BV binding of the frozen problem to the captured term table.
//!
//! Two readers intern into one store of canonical nodes. One reads the snapshot's term table: each entry's operator,
//! its bit-vector descriptor (indices and literal value), its sort's width, its children in order and its declaration.
//! The other reads the frozen problem's nodes. Each reader names operators through its own table, written from the
//! SMT-LIB spellings; neither uses the lowering's operator mapping. Interning makes equal canonical nodes the same id,
//! so when every root of the problem, in order, is the id of the captured assertion or assumption at that position,
//! the problem states exactly the captured query, and a refutation of the problem refutes the query. A product's
//! canonical node holds its operands in one order: multiplication commutes, so the lowering may merge commuted
//! products and the query stated is the same.

use num_bigint::BigUint;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{BvComparison, BvKind, BvOverflow, BvProblem, IrId, IrKind};
use crate::query::QuerySnapshot;
use crate::term::{BitVectorOperator, Declaration, Operator, Sort};

/// Why the frozen problem is not bound to the captured query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Unbound {
    /// A table entry outside the binding's language, or inconsistent with its descriptor.
    Read(String),
    /// A problem node outside the binding's language.
    Lowered(String),
    /// The query captures `read` assertions and assumptions and the problem has `lowered` roots.
    Count { read: usize, lowered: usize },
    /// The problem's root at this ordinal states another term than the captured one.
    Root(usize),
    /// The caller's stop control fired.
    Stopped(StopReason),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Shape {
    Truth(bool),
    /// A declared constant.
    Constant(Declaration),
    /// A bit-vector literal, least significant bit first.
    Literal(Box<[bool]>),
    /// An operator by its SMT-LIB name and its indices, zero where it has fewer.
    Operator(&'static str, u32, u32),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Node {
    shape: Shape,
    /// The width of a bit-vector node; `None` for a Boolean one.
    width: Option<u32>,
    arguments: Box<[u32]>,
}

/// The canonical nodes both readers build, each id once.
#[derive(Default)]
struct Store {
    ids: FxHashMap<Node, u32>,
}

impl Store {
    fn intern(&mut self, mut node: Node) -> Result<u32, Unbound> {
        // Multiplication commutes, so both operand orders are one canonical product.
        if node.shape == Shape::Operator("bvmul", 0, 0) {
            node.arguments.sort_unstable();
        }
        let next = u32::try_from(self.ids.len())
            .map_err(|_| Unbound::Lowered("more canonical nodes than u32 ids".to_string()))?;
        Ok(*self.ids.entry(node).or_insert(next))
    }
}

/// Polls the stop control once every 4096 steps.
struct Poll<'a> {
    control: &'a CheckControl,
    steps: usize,
}

impl Poll<'_> {
    fn step(&mut self) -> Result<(), Unbound> {
        self.steps += 1;
        if self.steps.is_multiple_of(4096) {
            self.control.poll().map_err(Unbound::Stopped)?;
        }
        Ok(())
    }
}

fn operator(name: &'static str) -> Shape {
    Shape::Operator(name, 0, 0)
}

fn indexed(name: &'static str, first: u32, second: u32) -> Shape {
    Shape::Operator(name, first, second)
}

/// The read side's operator table: a captured bit-vector operator by its SMT-LIB name.
fn read_operator(operation: BitVectorOperator) -> Shape {
    use BitVectorOperator as P;
    match operation {
        P::Not => operator("not"),
        P::And => operator("and"),
        P::Or => operator("or"),
        P::Xor => operator("xor"),
        P::Implies => operator("=>"),
        P::Equal => operator("="),
        P::Distinct => operator("distinct"),
        P::Ite => operator("ite"),
        P::Concat => operator("concat"),
        P::Extract(high, low) => indexed("extract", high, low),
        P::NotBits => operator("bvnot"),
        P::Negate => operator("bvneg"),
        P::AndBits => operator("bvand"),
        P::OrBits => operator("bvor"),
        P::XorBits => operator("bvxor"),
        P::Nand => operator("bvnand"),
        P::Nor => operator("bvnor"),
        P::Xnor => operator("bvxnor"),
        P::Add => operator("bvadd"),
        P::Subtract => operator("bvsub"),
        P::Multiply => operator("bvmul"),
        P::Udiv => operator("bvudiv"),
        P::Urem => operator("bvurem"),
        P::Sdiv => operator("bvsdiv"),
        P::Srem => operator("bvsrem"),
        P::Smod => operator("bvsmod"),
        P::Shl => operator("bvshl"),
        P::Lshr => operator("bvlshr"),
        P::Ashr => operator("bvashr"),
        P::Comp => operator("bvcomp"),
        P::Repeat(count) => indexed("repeat", count, 0),
        P::ZeroExtend(count) => indexed("zero_extend", count, 0),
        P::SignExtend(count) => indexed("sign_extend", count, 0),
        P::RotateLeft(count) => indexed("rotate_left", count, 0),
        P::RotateRight(count) => indexed("rotate_right", count, 0),
        P::Ult => operator("bvult"),
        P::Ule => operator("bvule"),
        P::Ugt => operator("bvugt"),
        P::Uge => operator("bvuge"),
        P::Slt => operator("bvslt"),
        P::Sle => operator("bvsle"),
        P::Sgt => operator("bvsgt"),
        P::Sge => operator("bvsge"),
        P::Nego => operator("bvnego"),
        P::Uaddo => operator("bvuaddo"),
        P::Saddo => operator("bvsaddo"),
        P::Usubo => operator("bvusubo"),
        P::Ssubo => operator("bvssubo"),
        P::Umulo => operator("bvumulo"),
        P::Smulo => operator("bvsmulo"),
        P::Sdivo => operator("bvsdivo"),
    }
}

/// A Boolean connective of either side by its SMT-LIB name; `None` for any other operator.
fn connective(ground: Operator) -> Option<Shape> {
    Some(match ground {
        Operator::BoolConst(value) => Shape::Truth(value),
        Operator::Not => operator("not"),
        Operator::And => operator("and"),
        Operator::Or => operator("or"),
        Operator::Xor => operator("xor"),
        Operator::Implies => operator("=>"),
        Operator::Equal => operator("="),
        Operator::Distinct => operator("distinct"),
        Operator::Ite => operator("ite"),
        Operator::Apply(_) | Operator::BitVector(_) => return None,
    })
}

/// The lowered side's operator table: a problem node's bit-vector kind by its SMT-LIB name; `None` for a constant or
/// a kind no captured operator has.
fn lowered_operator(kind: BvKind) -> Option<Shape> {
    use BvComparison as C;
    use BvOverflow as O;
    Some(match kind {
        BvKind::Constant(_) | BvKind::BitSelect(_) => return None,
        BvKind::Add => operator("bvadd"),
        BvKind::Subtract => operator("bvsub"),
        BvKind::Multiply => operator("bvmul"),
        BvKind::Not => operator("bvnot"),
        BvKind::And => operator("bvand"),
        BvKind::Or => operator("bvor"),
        BvKind::Xor => operator("bvxor"),
        BvKind::Nand => operator("bvnand"),
        BvKind::Nor => operator("bvnor"),
        BvKind::Xnor => operator("bvxnor"),
        BvKind::Comp => operator("bvcomp"),
        BvKind::Concat => operator("concat"),
        BvKind::Extract(high, low) => indexed("extract", high, low),
        BvKind::Repeat(count) => indexed("repeat", count, 0),
        BvKind::ZeroExtend(count) => indexed("zero_extend", count, 0),
        BvKind::SignExtend(count) => indexed("sign_extend", count, 0),
        BvKind::RotateLeft(count) => indexed("rotate_left", count, 0),
        BvKind::RotateRight(count) => indexed("rotate_right", count, 0),
        BvKind::Shl => operator("bvshl"),
        BvKind::LShr => operator("bvlshr"),
        BvKind::AShr => operator("bvashr"),
        BvKind::Udiv => operator("bvudiv"),
        BvKind::Urem => operator("bvurem"),
        BvKind::Sdiv => operator("bvsdiv"),
        BvKind::Srem => operator("bvsrem"),
        BvKind::Smod => operator("bvsmod"),
        BvKind::Negate => operator("bvneg"),
        BvKind::Compare(comparison) => operator(match comparison {
            C::Ult => "bvult",
            C::Ule => "bvule",
            C::Ugt => "bvugt",
            C::Uge => "bvuge",
            C::Slt => "bvslt",
            C::Sle => "bvsle",
            C::Sgt => "bvsgt",
            C::Sge => "bvsge",
        }),
        BvKind::Overflow(overflow) => operator(match overflow {
            O::Nego => "bvnego",
            O::Uaddo => "bvuaddo",
            O::Saddo => "bvsaddo",
            O::Usubo => "bvusubo",
            O::Ssubo => "bvssubo",
            O::Umulo => "bvumulo",
            O::Smulo => "bvsmulo",
            O::Sdivo => "bvsdivo",
        }),
    })
}

/// Compares captured and IR operators through the binding's independent spelling tables.
pub(super) fn matches_operator(operation: BitVectorOperator, kind: IrKind) -> bool {
    let lowered = match kind {
        IrKind::Ground(ground) => connective(ground),
        IrKind::BitVector(kind) => lowered_operator(kind),
        _ => None,
    };
    lowered.is_some_and(|lowered| read_operator(operation) == lowered)
}

/// The bits of a decimal literal of `width` bits, least significant first; `None` when it is not a decimal numeral
/// or does not fit.
fn literal_bits(
    decimal: &str,
    width: u32,
    poll: &mut Poll<'_>,
) -> Result<Option<Box<[bool]>>, Unbound> {
    if decimal.is_empty() || !decimal.bytes().all(|digit| digit.is_ascii_digit()) {
        return Ok(None);
    }
    let digits = BigUint::parse_bytes(decimal.as_bytes(), 10).map(|value| value.to_radix_le(2));
    let Some(digits) = digits else {
        return Ok(None);
    };
    let width = width as usize;
    let used = digits
        .iter()
        .rposition(|&digit| digit != 0)
        .map_or(0, |last| last + 1);
    if used > width {
        return Ok(None);
    }
    let mut bits = Vec::new();
    poll.step()?;
    bits.try_reserve_exact(width).map_err(|_| {
        Unbound::Stopped(
            poll.control
                .exhaust(crate::check_control::ResourceKind::Memory)
                .expect_err("allocation failure exhausts memory"),
        )
    })?;
    bits.resize(width, false);
    for (bit, &digit) in bits.iter_mut().zip(&digits) {
        *bit = digit == 1;
    }
    Ok(Some(bits.into_boxed_slice()))
}

/// The width of a captured sort: `None` for the Boolean sort, the bit-vector width otherwise.
fn read_width(snapshot: &QuerySnapshot, sort: Sort) -> Result<Option<u32>, Unbound> {
    if sort == snapshot.bool_sort() {
        return Ok(None);
    }
    match snapshot.bit_vector_width(sort) {
        Some(width) if width > 0 => Ok(Some(width)),
        _ => Err(Unbound::Read(
            "a sort neither Boolean nor a bit-vector".to_string(),
        )),
    }
}

/// The canonical id of every query entry of the snapshot's term table, by entry, and of every root, assertions then
/// assumptions.
fn read_side(
    snapshot: &QuerySnapshot,
    store: &mut Store,
    poll: &mut Poll<'_>,
) -> Result<Vec<u32>, Unbound> {
    let table = snapshot.term_table();
    let mut ids: Vec<u32> = Vec::with_capacity(table.query_len());
    for index in 0..table.query_len() {
        poll.step()?;
        let entry =
            u32::try_from(index).map_err(|_| Unbound::Read("an entry past u32".to_string()))?;
        let node = table.node(entry);
        let width = read_width(snapshot, node.sort)?;
        let children = table.args(entry);
        let mut arguments = Vec::with_capacity(children.len());
        for &child in children {
            let id = ids
                .get(child as usize)
                .ok_or_else(|| Unbound::Read("an argument after its parent".to_string()))?;
            arguments.push(*id);
        }
        let shape = match node.operator {
            Operator::Apply(declaration) => {
                let signature = snapshot
                    .declaration(declaration)
                    .ok_or_else(|| Unbound::Read("an application of no declaration".to_string()))?;
                if !signature.arguments.is_empty()
                    || !children.is_empty()
                    || signature.result != node.sort
                {
                    return Err(Unbound::Read(format!(
                        "the application of {}",
                        signature.name
                    )));
                }
                Shape::Constant(declaration)
            }
            Operator::BitVector(operation) => {
                let descriptor = snapshot.bit_vector_descriptor(operation).ok_or_else(|| {
                    Unbound::Read("a bit-vector operation without its descriptor".to_string())
                })?;
                let sorts_fit = descriptor.result == node.sort
                    && descriptor.arguments.len() == children.len()
                    && descriptor
                        .arguments
                        .iter()
                        .zip(children)
                        .all(|(&sort, &child)| table.node(child).sort == sort);
                if !sorts_fit {
                    return Err(Unbound::Read(
                        "a descriptor of other sorts than its entry".to_string(),
                    ));
                }
                match (descriptor.operator, descriptor.literal.as_deref(), width) {
                    (Some(operation), None, _) => read_operator(operation),
                    (None, Some(decimal), Some(width)) if children.is_empty() => {
                        Shape::Literal(literal_bits(decimal, width, poll).and_then(|bits| {
                            bits.ok_or_else(|| {
                                Unbound::Read(format!("the literal {decimal} of width {width}"))
                            })
                        })?)
                    }
                    _ => {
                        return Err(Unbound::Read(
                            "a descriptor neither operator nor literal".to_string(),
                        ))
                    }
                }
            }
            ground => {
                connective(ground).expect("every operator but Apply and BitVector is a connective")
            }
        };
        ids.push(store.intern(Node {
            shape,
            width,
            arguments: arguments.into_boxed_slice(),
        })?);
    }
    let roots = snapshot
        .assertions()
        .iter()
        .map(|assertion| assertion.term)
        .chain(
            snapshot
                .assumptions()
                .iter()
                .map(|assumption| assumption.term),
        );
    let mut bound = Vec::new();
    for term in roots {
        poll.step()?;
        let entry = table
            .find(term)
            .filter(|&entry| (entry as usize) < ids.len())
            .ok_or_else(|| Unbound::Read("a root outside the query entries".to_string()))?;
        bound.push(ids[entry as usize]);
    }
    Ok(bound)
}

/// The canonical id of every root of the frozen problem, in ordinal order.
fn lowered_side(
    problem: &BvProblem,
    store: &mut Store,
    poll: &mut Poll<'_>,
) -> Result<Vec<u32>, Unbound> {
    let mut ids: FxHashMap<IrId, u32> = FxHashMap::default();
    for node in problem.nodes() {
        poll.step()?;
        let width = match (node.sort == problem.bool_sort(), node.width) {
            (true, None) => None,
            (false, Some(width)) => Some(width.get()),
            _ => {
                return Err(Unbound::Lowered(format!(
                    "{:?} of an inconsistent width",
                    node.id
                )))
            }
        };
        let mut arguments = Vec::with_capacity(node.arguments.len());
        for argument in node.arguments.iter() {
            let id = ids
                .get(argument)
                .ok_or_else(|| Unbound::Lowered(format!("{argument:?} after its parent")))?;
            arguments.push(*id);
        }
        let shape = match node.kind {
            IrKind::Ground(Operator::Apply(declaration)) if node.arguments.is_empty() => {
                Shape::Constant(declaration)
            }
            IrKind::Ground(ground) => connective(ground)
                .ok_or_else(|| Unbound::Lowered(format!("{:?} outside the binding", node.kind)))?,
            IrKind::BitVector(BvKind::Constant(_)) => match (&node.constant, width) {
                (Some(bits), Some(width))
                    if bits.len() == width as usize && node.arguments.is_empty() =>
                {
                    let mut literal = Vec::new();
                    poll.step()?;
                    literal.try_reserve_exact(bits.len()).map_err(|_| {
                        Unbound::Stopped(
                            poll.control
                                .exhaust(crate::check_control::ResourceKind::Memory)
                                .expect_err("allocation failure exhausts memory"),
                        )
                    })?;
                    literal.extend_from_slice(bits);
                    Shape::Literal(literal.into_boxed_slice())
                }
                _ => {
                    return Err(Unbound::Lowered(format!(
                        "{:?} a malformed constant",
                        node.id
                    )))
                }
            },
            IrKind::BitVector(kind) => lowered_operator(kind)
                .ok_or_else(|| Unbound::Lowered(format!("{kind:?} outside the binding")))?,
            kind => return Err(Unbound::Lowered(format!("{kind:?} outside the binding"))),
        };
        let id = store.intern(Node {
            shape,
            width,
            arguments: arguments.into_boxed_slice(),
        })?;
        ids.insert(node.id, id);
    }
    let mut roots = Vec::with_capacity(problem.roots().len());
    for (position, root) in problem.roots().iter().enumerate() {
        poll.step()?;
        if root.ordinal as usize != position {
            return Err(Unbound::Lowered(format!(
                "root ordinal {} at {position}",
                root.ordinal
            )));
        }
        let id = ids
            .get(&root.node)
            .ok_or_else(|| Unbound::Lowered(format!("root {:?} outside the nodes", root.node)))?;
        roots.push(*id);
    }
    Ok(roots)
}

/// Binds `problem` to the query `snapshot` captured: each root, in order, must be the canonical node of the captured
/// assertion or assumption at its position.
pub(crate) fn bind(
    snapshot: &QuerySnapshot,
    problem: &BvProblem,
    control: &CheckControl,
) -> Result<(), Unbound> {
    control.poll().map_err(Unbound::Stopped)?;
    let mut poll = Poll { control, steps: 0 };
    let mut store = Store::default();
    let read = read_side(snapshot, &mut store, &mut poll)?;
    let lowered = lowered_side(problem, &mut store, &mut poll)?;
    if read.len() != lowered.len() {
        return Err(Unbound::Count {
            read: read.len(),
            lowered: lowered.len(),
        });
    }
    match read
        .iter()
        .zip(&lowered)
        .position(|(read, lowered)| read != lowered)
    {
        Some(position) => Err(Unbound::Root(position)),
        None => Ok(()),
    }
}

#[cfg(test)]
#[path = "bv_binding/tests.rs"]
mod tests;
