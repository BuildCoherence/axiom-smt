use std::collections::hash_map::DefaultHasher;
use std::hash::Hasher;
use std::io::{self, Write};

use super::{BitBlast, BitRoot, BitWire, WireLit};
use crate::certify::schema::SatLiteral;

#[derive(Default)]
struct Stream {
    hash: DefaultHasher,
    rows: usize,
    literals: usize,
}

impl Stream {
    fn row(&mut self, row: &[SatLiteral]) {
        self.hash.write(&(row.len() as u64).to_le_bytes());
        for literal in row {
            self.hash.write(&literal.variable.to_le_bytes());
            self.hash.write(&[u8::from(literal.positive)]);
        }
        self.rows += 1;
        self.literals += row.len();
    }

    fn finish(self) -> (usize, usize, u64) {
        (self.rows, self.literals, self.hash.finish())
    }
}

fn actual<I>(payload: &BitBlast<I>) -> (usize, usize, u64) {
    let mut stream = Stream::default();
    for clause in &payload.clauses {
        stream.row(clause);
    }
    stream.finish()
}

fn reference<I>(payload: &BitBlast<I>) -> (usize, usize, u64) {
    let literal = |edge: WireLit| SatLiteral {
        variable: payload.var_of[edge.wire as usize],
        positive: !edge.negated,
    };
    let flip = |literal: SatLiteral| SatLiteral {
        positive: !literal.positive,
        ..literal
    };
    let mut stream = Stream::default();
    for (wire, kind) in payload.wires.iter().enumerate() {
        if let BitWire::And(left, right) = kind {
            let z = SatLiteral {
                variable: payload.var_of[wire],
                positive: true,
            };
            let (left, right) = (literal(*left), literal(*right));
            stream.row(&[flip(z), left]);
            stream.row(&[flip(z), right]);
            stream.row(&[z, flip(left), flip(right)]);
        }
    }
    for root in &payload.roots {
        match root {
            BitRoot::True => {}
            BitRoot::False => stream.row(&[]),
            BitRoot::Wire(edge) => stream.row(&[literal(*edge)]),
        }
    }
    stream.finish()
}

pub(super) fn capture<I>(payload: &BitBlast<I>) -> io::Result<()> {
    let Some(path) = std::env::var_os("BV_CNF_STREAM_CAPTURE") else {
        return Ok(());
    };
    let observed = actual(payload);
    let expected = reference(payload);
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)?;
    writeln!(
        file,
        "{}\t{}\t{}\t{:016x}\t{}\t{}\t{:016x}",
        payload.num_vars, observed.0, observed.1, observed.2, expected.0, expected.1, expected.2
    )
}

#[test]
fn ordered_digest_distinguishes_literal_order_clause_order_and_empty_rows() {
    let literal = |variable| SatLiteral {
        variable,
        positive: true,
    };
    let digest = |rows: &[Vec<SatLiteral>]| {
        let mut stream = Stream::default();
        for row in rows {
            stream.row(row);
        }
        stream.finish()
    };
    let original = vec![vec![literal(0), literal(1)], vec![], vec![literal(2)]];
    let mut reordered = original.clone();
    reordered[0].reverse();
    assert_ne!(digest(&original), digest(&reordered));
    reordered = original.clone();
    reordered.swap(0, 2);
    assert_ne!(digest(&original), digest(&reordered));
    reordered = original.clone();
    reordered.remove(1);
    assert_ne!(digest(&original), digest(&reordered));
    reordered = original.clone();
    reordered[0][0].positive = false;
    assert_ne!(digest(&original), digest(&reordered));
}

#[test]
fn reference_retains_gate_polarity_root_order_and_duplicates() {
    let edge = |wire, negated| WireLit { wire, negated };
    let lit = |variable, positive| SatLiteral { variable, positive };
    let mut payload = BitBlast {
        wires: vec![
            BitWire::Input,
            BitWire::Input,
            BitWire::And(edge(0, true), edge(1, false)),
        ],
        identities: vec![0, 1, 2],
        var_of: vec![2, 0, 1],
        roots: vec![
            BitRoot::Wire(edge(2, true)),
            BitRoot::False,
            BitRoot::True,
            BitRoot::Wire(edge(2, true)),
        ],
        clauses: vec![
            vec![lit(1, false), lit(2, false)],
            vec![lit(1, false), lit(0, true)],
            vec![lit(1, true), lit(2, true), lit(0, false)],
            vec![lit(1, false)],
            vec![],
            vec![lit(1, false)],
        ]
        .into(),
        num_vars: 3,
    };
    assert_eq!(actual(&payload), reference(&payload));
    payload.clauses.remove(4);
    assert_ne!(actual(&payload), reference(&payload));
}
