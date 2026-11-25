use super::*;
use crate::certify::bitblast::check_bit_blast;
use crate::certify::bitblast_ops::{check_bv_op, BvOp};
use std::sync::atomic::{AtomicUsize, Ordering};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn payload<I>(identities: Vec<I>) -> BitBlast<I> {
    let count = identities.len() as u32;
    BitBlast {
        wires: vec![crate::certify::bitblast::BitWire::Input; identities.len()],
        identities,
        var_of: (0..count).collect(),
        roots: Vec::new(),
        clauses: Vec::new().into(),
        num_vars: count,
    }
}

fn record<I>(ident: I, width: u32) -> BvOpRecord<I, BitRoot, BvOp> {
    let bits: Vec<_> = (0..width)
        .map(|wire| {
            BitRoot::Wire(crate::certify::bitblast::WireLit {
                wire,
                negated: false,
            })
        })
        .collect();
    BvOpRecord {
        op: BvOp::Not,
        width,
        operands: vec![bits.clone()],
        result: BvResult::Word(
            bits.into_iter()
                .map(|root| match root {
                    BitRoot::Wire(lit) => BitRoot::Wire(crate::certify::bitblast::WireLit {
                        negated: true,
                        ..lit
                    }),
                    _ => unreachable!(),
                })
                .collect(),
        ),
        ident,
    }
}

#[derive(Debug)]
struct Identity {
    value: u32,
    clones: Arc<AtomicUsize>,
    comparisons: Arc<AtomicUsize>,
}

impl Clone for Identity {
    fn clone(&self) -> Self {
        self.clones.fetch_add(1, Ordering::Relaxed);
        Self {
            value: self.value,
            clones: Arc::clone(&self.clones),
            comparisons: Arc::clone(&self.comparisons),
        }
    }
}

impl PartialEq for Identity {
    fn eq(&self, other: &Self) -> bool {
        self.comparisons.fetch_add(1, Ordering::Relaxed);
        self.value == other.value
    }
}

impl Eq for Identity {}

#[test]
fn receipts_share_the_checked_payload_without_cloning_its_identities() {
    let clones = Arc::new(AtomicUsize::new(0));
    let comparisons = Arc::new(AtomicUsize::new(0));
    let identity = |value| Identity {
        value,
        clones: Arc::clone(&clones),
        comparisons: Arc::clone(&comparisons),
    };
    let accepted = check_bit_blast(&payload((0..2048).map(identity).collect())).unwrap();
    for width in [4, 5] {
        let record = record(identity(9000), width);
        clones.store(0, Ordering::Relaxed);
        comparisons.store(0, Ordering::Relaxed);
        if width == 4 {
            let receipt = check_bv_op(&accepted, &record).unwrap();
            assert_eq!(clones.load(Ordering::Relaxed), 1);
            assert!(receipt.matches(&accepted, &record));
        } else {
            let receipt =
                check_bv_op_circuit_controlled(&accepted, &record, 100_000, &control()).unwrap();
            assert_eq!(clones.load(Ordering::Relaxed), 1);
            assert!(receipt.matches(&accepted, &record));
        }
        assert_eq!(comparisons.load(Ordering::Relaxed), 1);
    }
}

#[test]
fn receipts_keep_equal_independent_payloads_and_reject_changes() {
    let source = payload((0..128).collect::<Vec<u32>>());
    let accepted = check_bit_blast(&source).unwrap();
    let equal = check_bit_blast(&source).unwrap();
    let record = record(19, 4);
    let narrow = check_bv_op(&accepted, &record).unwrap();
    let wide = check_bv_op_circuit_controlled(&accepted, &record, 100_000, &control()).unwrap();
    drop(accepted);
    assert!(narrow.matches(&equal, &record));
    assert!(wide.matches(&equal, &record));
    let mut changed = source;
    changed.identities[0] += 1;
    let changed = check_bit_blast(&changed).unwrap();
    assert!(!narrow.matches(&changed, &record));
    assert!(!wide.matches(&changed, &record));
    let mut changed_record = record.clone();
    changed_record.ident += 1;
    assert!(!narrow.matches(&equal, &changed_record));
    assert!(!wide.matches(&equal, &changed_record));
}

#[test]
fn batches_reuse_tables_while_standalone_checks_remain_cold() {
    let accepted = check_bit_blast(&payload((0..2048).collect::<Vec<u32>>())).unwrap();
    let record = record(19, 5);
    let (_, steps) = measured_compare(&accepted, &record, 100_000, &control()).unwrap();
    let mut batch = CircuitChecker::new(&accepted);
    assert!(batch.check(&record, steps, &control()).is_ok());
    assert!(batch
        .check(&record, steps - 1, &control())
        .unwrap()
        .matches(&accepted, &record));
    for _ in 0..2 {
        assert!(matches!(
            check_bv_op_circuit_controlled(&accepted, &record, steps - 1, &control()),
            Err(CompareError::Work(WorkError::BudgetExceeded { .. }))
        ));
    }
    assert!(matches!(
        CircuitChecker::new(&accepted).check(&record, steps - 1, &control()),
        Err(CompareError::Work(WorkError::BudgetExceeded { .. }))
    ));
    capture_test_batch(&accepted, [(&record, steps), (&record, steps - 1)]);
}

#[test]
fn failed_table_initialization_can_be_retried_and_controls_are_polled() {
    let accepted = check_bit_blast(&payload((0..2048).collect::<Vec<u32>>())).unwrap();
    let record = record(19, 5);
    let active = control();
    let mut work = Work::new(&active, 100_000).unwrap();
    shape(2048, &record, &mut work).unwrap();
    work.step().unwrap();
    Reference::build_controlled(record.op.into(), 5, &[5], &mut work).unwrap();
    let partial = work.spent() + 3072;
    let mut batch = CircuitChecker::new(&accepted);
    assert!(matches!(
        batch.check(&record, partial, &active),
        Err(CompareError::Work(_))
    ));
    assert!(batch.table.is_none());
    assert!(batch
        .check(&record, 100_000, &active)
        .unwrap()
        .matches(&accepted, &record));
    let expired = CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        batch.check(&record, 100_000, &expired),
        Err(CompareError::Work(WorkError::Stopped(
            crate::check_control::StopReason::TimedOut
        )))
    ));
    capture_test_batch(&accepted, [(&record, partial), (&record, 100_000)]);
}

#[test]
fn shape_errors_precede_canonicalization_and_warm_checks_still_reject_wrong_results() {
    let accepted = check_bit_blast(&payload((0..2048).collect::<Vec<u32>>())).unwrap();
    let mut record = record(19, 5);
    let mut batch = CircuitChecker::new(&accepted);
    record.width = 0;
    let invalid_shape = record.clone();
    assert!(matches!(
        batch.check(&record, 10, &control()),
        Err(CompareError::Shape(BvOpError::WidthEmpty))
    ));
    record.width = 5;
    batch.check(&record, 100_000, &control()).unwrap();
    let valid = record.clone();
    if let BvResult::Word(bits) = &mut record.result {
        bits[0] = BitRoot::False;
    }
    assert!(matches!(
        batch.check(&record, 100_000, &control()),
        Err(CompareError::ResultMismatch { bit: 0 })
    ));
    capture_test_batch(
        &accepted,
        [(&invalid_shape, 10), (&valid, 100_000), (&record, 100_000)],
    );
}

#[test]
fn cancellation_during_receipt_construction_never_accepts_equality() {
    use crate::check_control::StopReason;
    use crate::query::CancellationToken;

    struct CancellingIdentity {
        value: u32,
        token: Option<CancellationToken>,
    }
    impl Clone for CancellingIdentity {
        fn clone(&self) -> Self {
            if let Some(token) = &self.token {
                token.cancel();
            }
            Self {
                value: self.value,
                token: self.token.clone(),
            }
        }
    }
    impl PartialEq for CancellingIdentity {
        fn eq(&self, other: &Self) -> bool {
            self.value == other.value
        }
    }
    impl Eq for CancellingIdentity {}

    let accepted = check_bit_blast(&payload(
        (0..8)
            .map(|value| CancellingIdentity { value, token: None })
            .collect(),
    ))
    .unwrap();
    let token = CancellationToken::new();
    let record = record(
        CancellingIdentity {
            value: 19,
            token: Some(token.clone()),
        },
        5,
    );
    let controlled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        check_bv_op_circuit_controlled(&accepted, &record, usize::MAX, &controlled),
        Err(CompareError::Work(WorkError::Stopped(
            StopReason::Cancelled
        )))
    ));
}

fn capture_test_batch<const N: usize>(
    token: &AcceptedBitBlast<u32>,
    records: [(&BvOpRecord<u32, BitRoot, BvOp>, usize); N],
) {
    let Some(directory) = std::env::var_os("BV_REPLAY_TEST_CAPTURE") else {
        return;
    };
    let control = control();
    let mut recorder = crate::certify::bitblast_replay::BatchRecorder::begin(
        std::path::Path::new(&directory),
        token.payload(),
        &control,
    )
    .expect("record complete batch");
    for (record, limit) in records {
        control.poll().unwrap();
        let parameterized = BvOpRecord {
            op: record.op.into(),
            width: record.width,
            operands: record.operands.clone(),
            result: record.result.clone(),
            ident: record.ident,
        };
        recorder
            .write_record(
                &parameterized,
                limit,
                crate::certify::bitblast_replay::Route::Structural,
                &control,
            )
            .expect("record complete operation");
    }
    recorder.finish(&control).expect("commit complete batch");
}
