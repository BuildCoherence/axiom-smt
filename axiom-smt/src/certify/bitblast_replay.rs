use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::check_control::CheckControl;
use crate::query::CheckLimits;

use super::bitblast::{check_bit_blast, BitBlast, BitRoot, BitWire, WireLit};
use super::bitblast_compare::CircuitChecker;
use super::bitblast_ops::{
    check_bv_op_with, BvOp, BvOpKind, BvOpRecord, BvParameter, BvParameterizedOperation, BvResult,
    CutScratch,
};
use super::schema::SatLiteral;

#[path = "bitblast_replay/baseline/mod.rs"]
mod baseline;
#[path = "bitblast_replay/codec.rs"]
mod codec;
#[path = "bitblast_replay/mutations.rs"]
mod mutations;
#[path = "bitblast_replay/operation_mutations.rs"]
mod operation_mutations;

pub(crate) type Record = BvOpRecord<u32, BitRoot, BvParameterizedOperation>;

const MAGIC: &[u8; 8] = b"BVREPL01";
static NEXT_ARTIFACT: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Route {
    Exhaustive,
    Structural,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Arm {
    Baseline,
    Hash,
    Candidate,
}

pub(crate) struct BatchRecorder {
    file: Option<BufWriter<File>>,
    temporary: PathBuf,
    destination: PathBuf,
}

impl BatchRecorder {
    pub(crate) fn begin(
        directory: &Path,
        payload: &BitBlast<u32>,
        control: &CheckControl,
    ) -> io::Result<Self> {
        Self::begin_named(directory, payload, control, "")
    }

    fn begin_named(
        directory: &Path,
        payload: &BitBlast<u32>,
        control: &CheckControl,
        prefix: &str,
    ) -> io::Result<Self> {
        codec::poll(control)?;
        fs::create_dir_all(directory)?;
        let ordinal = NEXT_ARTIFACT.fetch_add(1, Ordering::Relaxed);
        let name = format!("{prefix}{}-{ordinal:012}", std::process::id());
        let temporary = directory.join(format!("{name}.partial"));
        let destination = directory.join(format!("{name}.bvr"));
        let file = File::options()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        let mut recorder = Self {
            file: Some(BufWriter::new(file)),
            temporary,
            destination,
        };
        let writer = recorder.file.as_mut().expect("open artifact");
        writer.write_all(MAGIC)?;
        codec::write_payload(writer, payload, control)?;
        Ok(recorder)
    }

    pub(crate) fn begin_from_env(
        payload: &BitBlast<u32>,
        control: &CheckControl,
    ) -> io::Result<Option<Self>> {
        std::env::var_os("BV_REPLAY_CAPTURE")
            .map(|directory| Self::begin(Path::new(&directory), payload, control))
            .transpose()
    }

    pub(crate) fn write_record(
        &mut self,
        record: &Record,
        max_work: usize,
        route: Route,
        control: &CheckControl,
    ) -> io::Result<()> {
        let writer = self.file.as_mut().expect("open artifact");
        codec::poll(control)?;
        writer.write_all(&[1])?;
        codec::write_usize(writer, max_work)?;
        writer.write_all(&[u8::from(route == Route::Structural)])?;
        codec::write_record(writer, record, control)
    }

    pub(crate) fn finish(mut self, control: &CheckControl) -> io::Result<PathBuf> {
        codec::poll(control)?;
        let mut file = self.file.take().expect("open artifact");
        file.write_all(&[0])?;
        file.flush()?;
        file.get_ref().sync_all()?;
        drop(file);
        fs::hard_link(&self.temporary, &self.destination)?;
        fs::remove_file(&self.temporary)?;
        Ok(self.destination.clone())
    }
}

impl Drop for BatchRecorder {
    fn drop(&mut self) {
        let _ = self.file.take();
        let _ = fs::remove_file(&self.temporary);
    }
}

pub(crate) fn record_batch<'a>(
    directory: &Path,
    payload: &BitBlast<u32>,
    records: impl IntoIterator<Item = (&'a Record, usize, Route)>,
    control: &CheckControl,
) -> io::Result<PathBuf> {
    let mut recorder = BatchRecorder::begin(directory, payload, control)?;
    for (record, max_work, route) in records {
        codec::poll(control)?;
        recorder.write_record(record, max_work, route, control)?;
    }
    recorder.finish(control)
}

pub(crate) fn capture_gate<I: Clone + Eq>(payload: &BitBlast<I>) -> io::Result<()> {
    let Some(directory) = std::env::var_os("BV_REPLAY_GATE_CAPTURE") else {
        return Ok(());
    };
    let control = CheckControl::new(&CheckLimits::default());
    let captured = normalize_payload(payload, &control)?;
    BatchRecorder::begin_named(Path::new(&directory), &captured, &control, "gate-")?
        .finish(&control)?;
    Ok(())
}

fn normalize_payload<I>(
    payload: &BitBlast<I>,
    control: &CheckControl,
) -> io::Result<BitBlast<u32>> {
    let copy = |values: &[u32]| -> io::Result<Vec<u32>> {
        let mut result = Vec::new();
        result
            .try_reserve_exact(values.len())
            .map_err(|_| codec::invalid("capture allocation"))?;
        for &value in values {
            codec::poll(control)?;
            result.push(value);
        }
        Ok(result)
    };
    let mut identities = Vec::new();
    for index in 0..payload.identities.len() {
        codec::poll(control)?;
        identities
            .push(u32::try_from(index).map_err(|_| codec::invalid("capture identity count"))?);
    }
    let mut wires = Vec::new();
    for &wire in &payload.wires {
        codec::poll(control)?;
        wires.push(wire);
    }
    let mut roots = Vec::new();
    for &root in &payload.roots {
        codec::poll(control)?;
        roots.push(root);
    }
    let mut clauses = Vec::new();
    for clause in &payload.clauses {
        codec::poll(control)?;
        let mut copied = Vec::new();
        for &literal in clause {
            codec::poll(control)?;
            copied.push(literal);
        }
        clauses.push(copied);
    }
    Ok(BitBlast {
        wires,
        identities,
        var_of: copy(&payload.var_of)?,
        roots,
        clauses: clauses.into(),
        num_vars: payload.num_vars,
    })
}

pub(crate) fn capture_operation<I, B, O>(
    source: &BitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    max_work: usize,
) -> io::Result<()>
where
    I: Clone + Eq,
    B: Copy + Into<BitRoot>,
    O: Copy + Into<BvParameterizedOperation>,
{
    let Some(directory) = std::env::var_os("BV_REPLAY_TEST_CAPTURE") else {
        return Ok(());
    };
    let control = CheckControl::new(&CheckLimits::default());
    let payload = normalize_payload(source, &control)?;
    let copy = |values: &[B]| -> io::Result<Vec<BitRoot>> {
        let mut roots = Vec::new();
        for &root in values {
            codec::poll(&control)?;
            roots.push(root.into());
        }
        Ok(roots)
    };
    let mut operands = Vec::new();
    for operand in &record.operands {
        codec::poll(&control)?;
        operands.push(copy(operand)?);
    }
    let result = match &record.result {
        BvResult::Word(roots) => BvResult::Word(copy(roots)?),
        BvResult::Predicate(root) => BvResult::Predicate((*root).into()),
    };
    let captured = BvOpRecord {
        op: record.op.into(),
        width: record.width,
        operands,
        result,
        ident: 0,
    };
    record_batch(
        Path::new(&directory),
        &payload,
        [(&captured, max_work, Route::Structural)],
        &control,
    )?;
    Ok(())
}

fn replay(path: &Path, arm: Arm, control: &CheckControl) -> io::Result<()> {
    let mut reader = BufReader::new(File::open(path)?);
    let mut magic = [0; MAGIC.len()];
    reader.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err(codec::invalid("artifact header"));
    }
    let payload = codec::read_payload(&mut reader, control)?;
    let name = path
        .file_name()
        .ok_or_else(|| codec::invalid("artifact name"))?;
    let name = name.to_string_lossy();
    let recorded_calls = std::env::var_os("BV_CHECK_RECORDED_CALLS").is_some();
    let accepted = match replay_gate(path, recorded_calls, || check_bit_blast(&payload)) {
        Ok(accepted) => {
            println!("{name}\tgate\taccepted");
            Some(accepted)
        }
        Err(error) => {
            println!("{name}\tgate\trejected\t{error:?}");
            None
        }
    };
    let mut candidate = accepted.as_ref().map(|token| {
        if arm == Arm::Hash {
            CircuitChecker::without_reference_cache(token)
        } else {
            CircuitChecker::new(token)
        }
    });
    let mut original = accepted
        .as_ref()
        .map(baseline::bitblast_compare::CircuitChecker::new);
    let mut scratch = CutScratch::default();
    let mut ordinal = 0usize;
    loop {
        codec::poll(control)?;
        match codec::read_u8(&mut reader)? {
            0 => break,
            1 => {}
            _ => return Err(codec::invalid("record marker")),
        }
        let max_work = codec::read_usize(&mut reader)?;
        let route = match codec::read_u8(&mut reader)? {
            0 => Route::Exhaustive,
            1 => Route::Structural,
            _ => return Err(codec::invalid("record route")),
        };
        let record = codec::read_record(&mut reader, control)?;
        let Some(token) = &accepted else {
            return Err(codec::invalid("operations on a rejected gate payload"));
        };
        if route == Route::Exhaustive {
            match crate::checker_replay_driver::measure(|| {
                check_bv_op_with(token, &record, &mut scratch)
            }) {
                Ok(receipt) => println!(
                    "{name}\trecord\t{ordinal}\texhaustive\taccepted\t{}",
                    receipt.matches(token, &record)
                ),
                Err(error) => {
                    println!("{name}\trecord\t{ordinal}\texhaustive\trejected\t{error:?}")
                }
            }
        } else if arm == Arm::Baseline {
            let (result, spent) = crate::checker_replay_driver::measure(|| {
                original
                    .as_mut()
                    .expect("accepted payload")
                    .measured_outcome(&record, max_work, control)
            });
            match result {
                Ok(receipt) => println!(
                    "{name}\trecord\t{ordinal}\tstructural\taccepted\t{spent}\t{}",
                    receipt.matches(token, &record)
                ),
                Err(error) => {
                    println!("{name}\trecord\t{ordinal}\tstructural\trejected\t{spent}\t{error:?}")
                }
            }
        } else {
            let (result, spent) = crate::checker_replay_driver::measure(|| {
                candidate
                    .as_mut()
                    .expect("accepted payload")
                    .measured_outcome(&record, max_work, control)
            });
            match result {
                Ok(receipt) => println!(
                    "{name}\trecord\t{ordinal}\tstructural\taccepted\t{spent}\t{}",
                    receipt.matches(token, &record)
                ),
                Err(error) => {
                    println!("{name}\trecord\t{ordinal}\tstructural\trejected\t{spent}\t{error:?}")
                }
            }
        }
        ordinal += 1;
    }
    let mut trailing = [0];
    if reader.read(&mut trailing)? != 0 {
        return Err(codec::invalid("trailing artifact bytes"));
    }
    println!("{name}\tcomplete\t{ordinal}");
    Ok(())
}

fn replay_gate<T>(path: &Path, recorded_calls: bool, run: impl FnOnce() -> T) -> T {
    if measure_gate(path, recorded_calls) {
        crate::checker_replay_driver::measure(run)
    } else {
        run()
    }
}

fn measure_gate(path: &Path, recorded_calls: bool) -> bool {
    !recorded_calls
        || path
            .file_name()
            .is_some_and(|name| name.to_string_lossy().starts_with("gate-"))
}

#[test]
fn recorded_gate_call_selection_keeps_prerequisites() {
    let calls = std::cell::Cell::new(0);
    for (path, recorded, measured) in [
        ("gate-1.bvr", true, true),
        ("1.bvr", true, false),
        ("1.bvr", false, true),
    ] {
        assert_eq!(measure_gate(Path::new(path), recorded), measured);
        let answer = replay_gate(Path::new(path), recorded, || {
            calls.set(calls.get() + 1);
            7
        });
        assert_eq!(answer, 7);
    }
    assert_eq!(calls.get(), 3);
}

#[test]
#[ignore]
fn replay_recorded_batches() {
    let path = PathBuf::from(std::env::var_os("BV_REPLAY_INPUT").expect("BV_REPLAY_INPUT"));
    let arm = match std::env::var("BV_REPLAY_ARM").as_deref() {
        Ok("baseline") => Arm::Baseline,
        Ok("hash") => Arm::Hash,
        Ok("candidate") => Arm::Candidate,
        _ => panic!("BV_REPLAY_ARM must be baseline, hash or candidate"),
    };
    let control = CheckControl::new(&CheckLimits::default());
    let mut paths = Vec::new();
    if path.is_dir() {
        for entry in fs::read_dir(path).expect("read artifact directory") {
            codec::poll(&control).expect("replay active");
            let path = entry.expect("artifact entry").path();
            if path.extension().is_some_and(|extension| extension == "bvr") {
                paths.push(path);
            }
        }
        paths.sort();
    } else {
        paths.push(path);
    }
    assert!(!paths.is_empty(), "no complete artifacts");
    for path in paths {
        codec::poll(&control).expect("replay active");
        replay(&path, arm, &control).expect("complete artifact replay");
    }
    crate::checker_replay_driver::report();
}
