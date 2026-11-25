#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::*;
use crate::reader::{FormReader, ReadOutcome};
use std::io;
use std::path::Path;

unsafe extern "C" {
    fn syscall(number: i64, ...) -> i64;
    fn ioctl(fd: i32, request: u64, ...) -> i32;
    fn read(fd: i32, data: *mut u64, count: usize) -> isize;
    fn close(fd: i32) -> i32;
}

struct CheckInstructions(i32);

struct Counts {
    instructions: u64,
    enabled_ns: u64,
    running_ns: u64,
}

impl CheckInstructions {
    fn open() -> io::Result<Self> {
        let mut attributes = [0u64; 16];
        attributes[0] = 128u64 << 32;
        attributes[1] = 1;
        attributes[4] = 3;
        attributes[5] = 1 | (1 << 5) | (1 << 6);
        let fd = unsafe { syscall(298, attributes.as_mut_ptr(), 0i32, -1i32, -1i32, 0u64) };
        if fd < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(Self(fd as i32))
        }
    }

    fn start(&self) -> io::Result<()> {
        for request in [0x2403u64, 0x2400u64] {
            if unsafe { ioctl(self.0, request, 0u64) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(())
    }

    fn stop(mut self) -> io::Result<Counts> {
        let disabled = unsafe { ioctl(self.0, 0x2401u64, 0u64) };
        let disable_error = (disabled != 0).then(io::Error::last_os_error);
        let mut values = [0u64; 3];
        let bytes = if disabled == 0 {
            unsafe { read(self.0, values.as_mut_ptr(), std::mem::size_of_val(&values)) }
        } else {
            -1
        };
        let read_error = (bytes < 0).then(io::Error::last_os_error);
        let closed = unsafe { close(self.0) };
        let close_error = (closed != 0).then(io::Error::last_os_error);
        self.0 = -1;
        if let Some(error) = disable_error.or(read_error).or(close_error) {
            return Err(error);
        }
        if bytes != std::mem::size_of_val(&values) as isize {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "instruction counter returned an incomplete record",
            ));
        }
        Ok(Counts {
            instructions: values[0],
            enabled_ns: values[1],
            running_ns: values[2],
        })
    }
}

impl Drop for CheckInstructions {
    fn drop(&mut self) {
        if self.0 >= 0 {
            unsafe {
                ioctl(self.0, 0x2401u64, 0u64);
                close(self.0);
            }
        }
    }
}

fn forms(source: &[u8]) -> Vec<Syntax> {
    let mut reader = FormReader::new("instruction-input");
    reader.feed(source).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        assert_ne!(head(form), Some(("set-option", Some(":timeout"))));
        assert!(!matches!(head(form), Some(("check-sat-assuming", _))));
        forms.push(Syntax::from_tree(&form.to_sexpr()));
    }
    assert_eq!(
        forms
            .iter()
            .filter(|form| matches!(head(form.root()), Some(("check-sat", _))))
            .count(),
        1
    );
    forms
}

fn check_pass(forms: &[Syntax], limits: &CheckLimits) -> Vec<Option<Reply>> {
    let mut route = None;
    let mut start = true;
    let mut replies = Vec::with_capacity(forms.len());
    for form in forms {
        let reply = serve(&mut route, form.root(), start, ProofMode::Disabled, limits);
        if reply == Some(Reply::Success) {
            start = false;
        }
        replies.push(reply);
    }
    replies
}

#[test]
#[ignore]
fn no_shape_two_check_passes() {
    let input =
        std::env::var("LIA_COST_INPUT").expect("LIA_COST_INPUT must name an absolute input");
    assert!(Path::new(&input).is_absolute());
    assert!(std::env::var_os("LIA_ITE_DIAGNOSTICS").is_none());
    let repeats = std::env::var("LIA_COST_REPEATS")
        .map(|value| value.parse::<usize>().expect("invalid LIA_COST_REPEATS"))
        .unwrap_or(1);
    assert!(repeats > 0);
    let passes = repeats.checked_mul(2).expect("too many measurement passes");
    let forms = forms(&std::fs::read(&input).unwrap());
    let limits = CheckLimits::default();
    assert!(limits.timeout.is_none());
    let mut outcomes = Vec::with_capacity(passes);
    let counter = CheckInstructions::open().expect("could not open the instruction counter");
    let started = counter.start();
    if started.is_ok() {
        for _ in 0..repeats {
            outcomes.push(check_pass(&forms, &limits));
            outcomes.push(check_pass(&forms, &limits));
        }
    }
    let counts = counter.stop();
    started.expect("could not enable the instruction counter");
    let counts = counts.expect("could not read the instruction counter");
    let statuses: Vec<Vec<_>> = outcomes
        .iter()
        .map(|replies| {
            replies
                .iter()
                .filter_map(|reply| match reply {
                    Some(Reply::Status(status)) => Some(*status),
                    _ => None,
                })
                .collect()
        })
        .collect();
    println!(
        "LIA_COST instructions={} enabled_ns={} running_ns={} bands={} passes={} statuses={statuses:?}",
        counts.instructions, counts.enabled_ns, counts.running_ns, repeats, passes
    );
    assert!(counts.instructions > 0);
    assert!(counts.enabled_ns > 0);
    assert_eq!(counts.enabled_ns, counts.running_ns, "multiplexed counter");
    assert_eq!(outcomes.len(), passes);
    assert!(statuses.iter().all(|pass| pass.len() == 1));
    for replies in &outcomes {
        assert!(!replies
            .iter()
            .any(|reply| matches!(reply, Some(Reply::Refused(_) | Reply::Internal(_)))));
        assert_eq!(replies, &outcomes[0]);
    }
}
