use super::*;

pub(super) fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

pub(super) fn poll(control: &CheckControl) -> io::Result<()> {
    control
        .poll()
        .map_err(|reason| io::Error::other(format!("{reason:?}")))
}

pub(super) fn write_usize(writer: &mut impl Write, value: usize) -> io::Result<()> {
    let value = u64::try_from(value).map_err(|_| invalid("length exceeds u64"))?;
    writer.write_all(&value.to_le_bytes())
}

pub(super) fn read_usize(reader: &mut impl Read) -> io::Result<usize> {
    let mut bytes = [0; 8];
    reader.read_exact(&mut bytes)?;
    usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| invalid("length exceeds usize"))
}

fn write_u32(writer: &mut impl Write, value: u32) -> io::Result<()> {
    writer.write_all(&value.to_le_bytes())
}

fn read_u32(reader: &mut impl Read) -> io::Result<u32> {
    let mut bytes = [0; 4];
    reader.read_exact(&mut bytes)?;
    Ok(u32::from_le_bytes(bytes))
}

pub(super) fn read_u8(reader: &mut impl Read) -> io::Result<u8> {
    let mut byte = [0];
    reader.read_exact(&mut byte)?;
    Ok(byte[0])
}

fn read_bool(reader: &mut impl Read) -> io::Result<bool> {
    match read_u8(reader)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(invalid("boolean")),
    }
}

fn write_lit(writer: &mut impl Write, lit: WireLit) -> io::Result<()> {
    write_u32(writer, lit.wire)?;
    writer.write_all(&[u8::from(lit.negated)])
}

fn read_lit(reader: &mut impl Read) -> io::Result<WireLit> {
    Ok(WireLit {
        wire: read_u32(reader)?,
        negated: read_bool(reader)?,
    })
}

fn write_root(writer: &mut impl Write, root: BitRoot) -> io::Result<()> {
    match root {
        BitRoot::True => writer.write_all(&[0]),
        BitRoot::False => writer.write_all(&[1]),
        BitRoot::Wire(lit) => {
            writer.write_all(&[2])?;
            write_lit(writer, lit)
        }
    }
}

fn read_root(reader: &mut impl Read) -> io::Result<BitRoot> {
    match read_u8(reader)? {
        0 => Ok(BitRoot::True),
        1 => Ok(BitRoot::False),
        2 => Ok(BitRoot::Wire(read_lit(reader)?)),
        _ => Err(invalid("root")),
    }
}

fn write_vector<T>(
    writer: &mut impl Write,
    values: &[T],
    control: &CheckControl,
    mut item: impl FnMut(&mut dyn Write, &T) -> io::Result<()>,
) -> io::Result<()> {
    write_usize(writer, values.len())?;
    for value in values {
        poll(control)?;
        item(writer, value)?;
    }
    Ok(())
}

fn read_vector<T>(
    reader: &mut impl Read,
    control: &CheckControl,
    mut item: impl FnMut(&mut dyn Read) -> io::Result<T>,
) -> io::Result<Vec<T>> {
    let count = read_usize(reader)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| invalid("artifact allocation"))?;
    for _ in 0..count {
        poll(control)?;
        values.push(item(reader)?);
    }
    Ok(values)
}

pub(super) fn write_payload(
    writer: &mut impl Write,
    payload: &BitBlast<u32>,
    control: &CheckControl,
) -> io::Result<()> {
    write_u32(writer, payload.num_vars)?;
    write_vector(
        writer,
        &payload.wires,
        control,
        |mut writer, wire| match wire {
            BitWire::Input => writer.write_all(&[0]),
            BitWire::And(a, b) => {
                writer.write_all(&[1])?;
                write_lit(&mut writer, *a)?;
                write_lit(&mut writer, *b)
            }
        },
    )?;
    write_vector(writer, &payload.identities, control, |mut w, v| {
        write_u32(&mut w, *v)
    })?;
    write_vector(writer, &payload.var_of, control, |mut w, v| {
        write_u32(&mut w, *v)
    })?;
    write_vector(writer, &payload.roots, control, |mut w, v| {
        write_root(&mut w, *v)
    })?;
    write_usize(writer, payload.clauses.len())?;
    for clause in &payload.clauses {
        poll(control)?;
        write_vector(writer, clause, control, |mut w, lit| {
            write_u32(&mut w, lit.variable)?;
            w.write_all(&[u8::from(lit.positive)])
        })?;
    }
    Ok(())
}

pub(super) fn read_payload(
    reader: &mut impl Read,
    control: &CheckControl,
) -> io::Result<BitBlast<u32>> {
    let num_vars = read_u32(reader)?;
    let wires = read_vector(reader, control, |mut r| match read_u8(&mut r)? {
        0 => Ok(BitWire::Input),
        1 => Ok(BitWire::And(read_lit(&mut r)?, read_lit(&mut r)?)),
        _ => Err(invalid("wire")),
    })?;
    let identities = read_vector(reader, control, |mut r| read_u32(&mut r))?;
    let var_of = read_vector(reader, control, |mut r| read_u32(&mut r))?;
    let roots = read_vector(reader, control, |mut r| read_root(&mut r))?;
    let clauses = read_vector(reader, control, |mut r| {
        read_vector(&mut r, control, |mut r| {
            Ok(SatLiteral {
                variable: read_u32(&mut r)?,
                positive: read_bool(&mut r)?,
            })
        })
    })?;
    Ok(BitBlast {
        wires,
        identities,
        var_of,
        roots,
        clauses: clauses.into(),
        num_vars,
    })
}

const OPS: &[BvOp] = &[
    BvOp::Neg,
    BvOp::NegOv,
    BvOp::Add,
    BvOp::Sub,
    BvOp::Mul,
    BvOp::AddUOv,
    BvOp::AddSOv,
    BvOp::SubUOv,
    BvOp::SubSOv,
    BvOp::MulUOv,
    BvOp::MulSOv,
    BvOp::DivSOv,
    BvOp::Ult,
    BvOp::Ule,
    BvOp::Ugt,
    BvOp::Uge,
    BvOp::Slt,
    BvOp::Sle,
    BvOp::Sgt,
    BvOp::Sge,
    BvOp::Equal,
    BvOp::Distinct,
    BvOp::Shl,
    BvOp::Lshr,
    BvOp::Ashr,
    BvOp::Udiv,
    BvOp::Urem,
    BvOp::Sdiv,
    BvOp::Srem,
    BvOp::Smod,
    BvOp::Not,
    BvOp::And,
    BvOp::Or,
    BvOp::Xor,
    BvOp::Nand,
    BvOp::Nor,
    BvOp::Xnor,
    BvOp::Comp,
    BvOp::Concat,
    BvOp::Extract,
    BvOp::Repeat,
    BvOp::ZeroExtend,
    BvOp::SignExtend,
    BvOp::RotateLeft,
    BvOp::RotateRight,
];

fn write_operation(
    writer: &mut impl Write,
    op: BvParameterizedOperation,
    control: &CheckControl,
) -> io::Result<()> {
    let kind = match op.kind {
        BvOpKind::Bv(kind) => {
            writer.write_all(&[0])?;
            let mut found = None;
            for (index, &candidate) in OPS.iter().enumerate() {
                poll(control)?;
                if candidate == kind {
                    found = Some(index);
                    break;
                }
            }
            let index = found.expect("closed operation table");
            writer.write_all(&[u8::try_from(index).expect("operation table fits u8")])?;
            None
        }
        BvOpKind::Not => Some(1),
        BvOpKind::And => Some(2),
        BvOpKind::Or => Some(3),
        BvOpKind::Xor => Some(4),
        BvOpKind::Implies => Some(5),
        BvOpKind::Ite => Some(6),
        BvOpKind::Bit => Some(7),
    };
    if let Some(kind) = kind {
        writer.write_all(&[kind])?;
    }
    match op.parameter {
        BvParameter::None => writer.write_all(&[0]),
        BvParameter::Bit(bit) => {
            writer.write_all(&[1])?;
            write_u32(writer, bit)
        }
        BvParameter::Extract { high, low } => {
            writer.write_all(&[2])?;
            write_u32(writer, high)?;
            write_u32(writer, low)
        }
        BvParameter::Count(count) => {
            writer.write_all(&[3])?;
            write_u32(writer, count)
        }
    }
}

fn read_operation(reader: &mut impl Read) -> io::Result<BvParameterizedOperation> {
    let kind = match read_u8(reader)? {
        0 => {
            let tag = usize::from(read_u8(reader)?);
            BvOpKind::Bv(*OPS.get(tag).ok_or_else(|| invalid("word operation"))?)
        }
        1 => BvOpKind::Not,
        2 => BvOpKind::And,
        3 => BvOpKind::Or,
        4 => BvOpKind::Xor,
        5 => BvOpKind::Implies,
        6 => BvOpKind::Ite,
        7 => BvOpKind::Bit,
        _ => return Err(invalid("operation kind")),
    };
    let parameter = match read_u8(reader)? {
        0 => BvParameter::None,
        1 => BvParameter::Bit(read_u32(reader)?),
        2 => BvParameter::Extract {
            high: read_u32(reader)?,
            low: read_u32(reader)?,
        },
        3 => BvParameter::Count(read_u32(reader)?),
        _ => return Err(invalid("parameter")),
    };
    Ok(BvParameterizedOperation { kind, parameter })
}

pub(super) fn write_record(
    writer: &mut impl Write,
    record: &Record,
    control: &CheckControl,
) -> io::Result<()> {
    write_operation(writer, record.op, control)?;
    write_u32(writer, record.width)?;
    write_u32(writer, record.ident)?;
    write_vector(writer, &record.operands, control, |mut w, operand| {
        write_vector(&mut w, operand, control, |mut w, root| {
            write_root(&mut w, *root)
        })
    })?;
    match &record.result {
        BvResult::Word(roots) => {
            writer.write_all(&[0])?;
            write_vector(writer, roots, control, |mut w, root| {
                write_root(&mut w, *root)
            })
        }
        BvResult::Predicate(root) => {
            writer.write_all(&[1])?;
            write_root(writer, *root)
        }
    }
}

pub(super) fn read_record(reader: &mut impl Read, control: &CheckControl) -> io::Result<Record> {
    let op = read_operation(reader)?;
    let width = read_u32(reader)?;
    let ident = read_u32(reader)?;
    let operands = read_vector(reader, control, |mut r| {
        read_vector(&mut r, control, |mut r| read_root(&mut r))
    })?;
    let result = match read_u8(reader)? {
        0 => BvResult::Word(read_vector(reader, control, |mut r| read_root(&mut r))?),
        1 => BvResult::Predicate(read_root(reader)?),
        _ => return Err(invalid("result")),
    };
    Ok(BvOpRecord {
        op,
        width,
        operands,
        result,
        ident,
    })
}
