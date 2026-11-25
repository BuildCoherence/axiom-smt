use super::*;
use crate::certify::bitblast_reference::{Node, Reference};
use crate::certify::bitblast_work::Work;

struct Fixture {
    payload: BitBlast<u32>,
    operands: Vec<Vec<BitRoot>>,
}

fn negate(root: BitRoot) -> BitRoot {
    match root {
        BitRoot::True => BitRoot::False,
        BitRoot::False => BitRoot::True,
        BitRoot::Wire(lit) => BitRoot::Wire(WireLit {
            negated: !lit.negated,
            ..lit
        }),
    }
}

impl Fixture {
    fn new(arity: u32, width: u32, control: &CheckControl) -> Self {
        let mut payload = BitBlast {
            wires: Vec::new(),
            identities: Vec::new(),
            var_of: Vec::new(),
            roots: Vec::new(),
            clauses: Vec::new().into(),
            num_vars: 0,
        };
        let mut operands = Vec::new();
        for _ in 0..arity {
            codec::poll(control).unwrap();
            let mut operand = Vec::new();
            for _ in 0..width {
                codec::poll(control).unwrap();
                let wire = payload.num_vars;
                payload.num_vars += 1;
                payload.wires.push(BitWire::Input);
                payload.identities.push(wire);
                payload.var_of.push(wire);
                operand.push(BitRoot::Wire(WireLit {
                    wire,
                    negated: false,
                }));
            }
            operands.push(operand);
        }
        Self { payload, operands }
    }

    fn and(&mut self, a: BitRoot, b: BitRoot, control: &CheckControl) -> BitRoot {
        codec::poll(control).unwrap();
        if a == BitRoot::False || b == BitRoot::False || a == negate(b) {
            return BitRoot::False;
        }
        if a == BitRoot::True {
            return b;
        }
        if b == BitRoot::True || a == b {
            return a;
        }
        let (BitRoot::Wire(a), BitRoot::Wire(b)) = (a, b) else {
            unreachable!()
        };
        let wire = self.payload.num_vars;
        self.payload.num_vars += 1;
        self.payload.wires.push(BitWire::And(a, b));
        self.payload.identities.push(wire);
        self.payload.var_of.push(wire);
        let output = SatLiteral {
            variable: wire,
            positive: true,
        };
        let not_output = SatLiteral {
            variable: wire,
            positive: false,
        };
        let left = SatLiteral {
            variable: a.wire,
            positive: !a.negated,
        };
        let right = SatLiteral {
            variable: b.wire,
            positive: !b.negated,
        };
        self.payload.clauses.extend([
            vec![not_output, left],
            vec![not_output, right],
            vec![
                output,
                SatLiteral {
                    positive: !left.positive,
                    ..left
                },
                SatLiteral {
                    positive: !right.positive,
                    ..right
                },
            ],
        ]);
        BitRoot::Wire(WireLit {
            wire,
            negated: false,
        })
    }

    fn record(
        &mut self,
        operation: BvParameterizedOperation,
        width: u32,
        control: &CheckControl,
    ) -> Record {
        let mut lengths = Vec::new();
        for operand in &self.operands {
            codec::poll(control).unwrap();
            lengths.push(operand.len());
        }
        let mut work = Work::new(control, usize::MAX).unwrap();
        let reference = Reference::build_controlled(
            operation,
            usize::try_from(width).unwrap(),
            &lengths,
            &mut work,
        )
        .unwrap();
        let mut values = Vec::new();
        for node in &reference.nodes {
            codec::poll(control).unwrap();
            let value = match *node {
                Node::Operand { operand, bit } => self.operands[operand][bit],
                Node::Constant(value) => {
                    if value {
                        BitRoot::True
                    } else {
                        BitRoot::False
                    }
                }
                Node::And(a, b) => {
                    let a = if a.negated {
                        negate(values[a.node])
                    } else {
                        values[a.node]
                    };
                    let b = if b.negated {
                        negate(values[b.node])
                    } else {
                        values[b.node]
                    };
                    self.and(a, b, control)
                }
            };
            values.push(value);
        }
        let mut roots = Vec::new();
        for root in &reference.results {
            codec::poll(control).unwrap();
            roots.push(if root.negated {
                negate(values[root.node])
            } else {
                values[root.node]
            });
        }
        let result = if operation.kind.word_result() {
            BvResult::Word(roots)
        } else {
            assert_eq!(roots.len(), 1);
            BvResult::Predicate(roots[0])
        };
        BvOpRecord {
            op: operation,
            width,
            operands: self.operands.clone(),
            result,
            ident: 37,
        }
    }
}

fn emit(
    directory: &Path,
    class: &str,
    payload: &BitBlast<u32>,
    records: &[Record],
    rejects: usize,
    control: &CheckControl,
) {
    let token = check_bit_blast(payload).unwrap();
    let mut checker = baseline::bitblast_compare::CircuitChecker::new(&token);
    for (index, record) in records.iter().enumerate() {
        codec::poll(control).unwrap();
        let (result, _) = checker.measured_outcome(record, usize::MAX, control);
        assert_eq!(result.is_err(), index == rejects, "{class} record {index}");
    }
    let path = record_batch(
        directory,
        payload,
        records
            .iter()
            .map(|record| (record, usize::MAX, Route::Structural)),
        control,
    )
    .unwrap();
    println!(
        "mutation\t{class}\t{}\treject-record:{rejects}",
        path.display()
    );
}

#[test]
#[ignore]
fn record_fixed_operation_mutations() {
    let directory = PathBuf::from(std::env::var_os("BV_REPLAY_OUTPUT").expect("BV_REPLAY_OUTPUT"));
    let control = CheckControl::new(&CheckLimits::default());
    let width = 8;
    let siblings = [
        (
            BvOpKind::Bv(BvOp::Extract),
            BvParameter::Extract { high: 3, low: 0 },
            BvParameter::Extract { high: 4, low: 1 },
        ),
        (
            BvOpKind::Bv(BvOp::RotateLeft),
            BvParameter::Count(1),
            BvParameter::Count(2),
        ),
        (
            BvOpKind::Bv(BvOp::RotateRight),
            BvParameter::Count(1),
            BvParameter::Count(2),
        ),
        (
            BvOpKind::Bv(BvOp::Repeat),
            BvParameter::Count(2),
            BvParameter::Count(3),
        ),
        (
            BvOpKind::Bv(BvOp::ZeroExtend),
            BvParameter::Count(1),
            BvParameter::Count(2),
        ),
        (
            BvOpKind::Bv(BvOp::SignExtend),
            BvParameter::Count(1),
            BvParameter::Count(2),
        ),
        (BvOpKind::Bit, BvParameter::Bit(0), BvParameter::Bit(1)),
    ];
    for (kind, first, second) in siblings {
        codec::poll(&control).unwrap();
        let mut fixture = Fixture::new(1, width, &control);
        let first = fixture.record(
            BvParameterizedOperation {
                kind,
                parameter: first,
            },
            width,
            &control,
        );
        let second = fixture.record(
            BvParameterizedOperation {
                kind,
                parameter: second,
            },
            width,
            &control,
        );
        for (prime, sibling) in [(&first, &second), (&second, &first)] {
            codec::poll(&control).unwrap();
            let mut corrupt = sibling.clone();
            corrupt.result = prime.result.clone();
            emit(
                &directory,
                "parameter-sibling",
                &fixture.payload,
                &[prime.clone(), corrupt],
                1,
                &control,
            );
            let mut corrupt = prime.clone();
            corrupt.result = sibling.result.clone();
            emit(
                &directory,
                "primed-sibling-result",
                &fixture.payload,
                &[prime.clone(), sibling.clone(), corrupt],
                2,
                &control,
            );
        }
    }
    let mut fixture = Fixture::new(2, width, &control);
    let original = fixture.record(BvOp::Sub.into(), width, &control);
    let mut malformed = original.clone();
    malformed.result = BvResult::Predicate(BitRoot::False);
    emit(
        &directory,
        "invalid-shape-cached-key",
        &fixture.payload,
        &[original.clone(), malformed],
        1,
        &control,
    );
    let mut swapped = original.clone();
    swapped.operands.swap(0, 1);
    emit(
        &directory,
        "noncommutative-operand-swap",
        &fixture.payload,
        &[original, swapped],
        1,
        &control,
    );
}
