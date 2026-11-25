use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::path::Path;

use super::Originals;
use crate::certify::real_eval::{RealNodeKind as K, RealSort};
use crate::check_control::CheckControl;

fn graph(
    out: &mut impl Write,
    originals: &Originals,
    prefix: &str,
    control: &CheckControl,
) -> io::Result<()> {
    for (id, node) in originals.nodes.iter().enumerate() {
        control.poll().map_err(|_| io::Error::other("stopped"))?;
        let arguments: Vec<_> = node.args.iter().map(|id| format!("{prefix}{id}")).collect();
        let body = match node.kind {
            K::Variable(id) => format!("v{id}"),
            K::BoolLiteral(value) => value.to_string(),
            K::IntNumeral => {
                let value = node
                    .constant
                    .as_ref()
                    .ok_or_else(|| io::Error::other("constant"))?;
                if value.denominator() != &rug::Integer::from(1) {
                    return Err(io::Error::other("nonintegral leaf"));
                }
                if value.numerator() < &0 {
                    format!("(- {})", -value.numerator().clone())
                } else {
                    value.numerator().to_string()
                }
            }
            kind => {
                let op = match kind {
                    K::UnaryMinus | K::Sub => "-",
                    K::Add => "+",
                    K::Mul => "*",
                    K::IntDiv => "div",
                    K::IntMod => "mod",
                    K::IntAbs => "abs",
                    K::LessThan => "<",
                    K::LessEqual => "<=",
                    K::GreaterThan => ">",
                    K::GreaterEqual => ">=",
                    K::Equal => "=",
                    K::Distinct => "distinct",
                    K::Itte => "ite",
                    K::Not => "not",
                    K::And => "and",
                    K::Or => "or",
                    K::Xor => "xor",
                    K::Implies => "=>",
                    _ => return Err(io::Error::other("unsupported view node")),
                };
                format!("({op} {})", arguments.join(" "))
            }
        };
        writeln!(
            out,
            "(define-fun {prefix}{id} () {} {body})",
            if node.sort == RealSort::Boolean {
                "Bool"
            } else {
                "Int"
            }
        )?;
    }
    Ok(())
}

pub(super) fn write(
    original: &Originals,
    rewritten: &Originals,
    path: &Path,
    control: &CheckControl,
) -> io::Result<()> {
    std::fs::create_dir_all(path)?;
    let mut out = BufWriter::new(File::create(path.join("root-miter.smt2"))?);
    writeln!(out, "(set-logic QF_LIA)")?;
    for (id, symbol) in original.symbols.iter().enumerate() {
        control.poll().map_err(|_| io::Error::other("stopped"))?;
        writeln!(
            out,
            "(declare-const v{id} {})",
            if symbol.result_sort == RealSort::Boolean {
                "Bool"
            } else {
                "Int"
            }
        )?;
    }
    graph(&mut out, original, "o", control)?;
    graph(&mut out, rewritten, "r", control)?;
    if original.roots.len() != rewritten.roots.len() {
        return Err(io::Error::other("root count"));
    }
    writeln!(out, "(assert (or false")?;
    for (left, right) in original.roots.iter().zip(&rewritten.roots) {
        control.poll().map_err(|_| io::Error::other("stopped"))?;
        if left.position != right.position {
            return Err(io::Error::other("root position"));
        }
        writeln!(out, "(distinct o{} r{})", left.node, right.node)?;
    }
    writeln!(out, "))\n(check-sat)")?;
    out.flush()
}
