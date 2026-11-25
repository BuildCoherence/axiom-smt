#[path = "support/proof_depth.rs"]
#[allow(
    dead_code,
    reason = "Shared depth fixtures also expose native pipeline helpers."
)]
mod deep_pipeline;
#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;

fn solving_modes() -> Vec<Vec<&'static str>> {
    let mut modes = vec![
        vec![],
        vec!["--stats"],
        vec!["--competition"],
        vec!["--competition", "--stats"],
    ];
    if cfg!(feature = "proofs") {
        let proofs = modes
            .iter()
            .cloned()
            .map(|mut args| {
                args.push("--proofs");
                args
            })
            .collect::<Vec<_>>();
        modes.extend(proofs);
    }
    modes
}

fn capture_modes() -> Vec<Vec<&'static str>> {
    solving_modes()
        .into_iter()
        .map(|mut args| {
            args.push("--capture-cli");
            args
        })
        .collect()
}

fn track_modes() -> Vec<Vec<&'static str>> {
    let mut modes = vec![
        vec!["--competition=single-query", "--stats"],
        vec!["--competition=incremental", "--stats"],
        vec!["--competition=model-validation", "--stats"],
        vec!["--competition=parallel", "--stats"],
    ];
    if cfg!(feature = "proofs") {
        let proofs = modes
            .iter()
            .cloned()
            .map(|mut args| {
                args.push("--proofs");
                args
            })
            .collect::<Vec<_>>();
        modes.extend(proofs);
    }
    modes
}

fn track_prefix(args: &[&str]) -> &'static str {
    if args.contains(&"--competition=incremental") {
        "(set-option :print-success true)(set-logic QF_UF)"
    } else if args.contains(&"--competition=model-validation") {
        "(set-option :print-success false)(set-option :produce-models true)(set-logic QF_UF)"
    } else {
        "(set-option :print-success false)(set-logic QF_UF)"
    }
}

fn track_script(args: &[&str], sat: bool) -> String {
    let term = deep_pipeline::nested_not("p");
    let contradiction = if sat { "" } else { "(assert (not p))" };
    let artifact = if args.contains(&"--competition=model-validation") {
        "(get-model)"
    } else {
        ""
    };
    format!(
        "{}(declare-fun p () Bool)(define-fun q () Bool {term})\
         (assert {term})(assert q){contradiction}(check-sat){artifact}(exit)",
        track_prefix(args),
    )
}

fn input_transcript(script: &str, args: &[&str], file: bool, label: &str) -> std::process::Output {
    if !file {
        return support::transcript(script, args);
    }
    let path = std::env::temp_dir().join(format!(
        "axiom-smt-depth-50000-{label}-{}.smt2",
        std::process::id()
    ));
    std::fs::write(&path, script).unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    output
}

fn assert_stderr(output: &std::process::Output, args: &[&str]) {
    if args.contains(&"--stats") && !args.contains(&"--competition") {
        let stats = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(stats.lines().count(), 1, "{args:?}: {output:?}");
        assert!(
            stats.starts_with('(') && stats.trim_end().ends_with(')'),
            "{stats}"
        );
    } else {
        assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
    }
}

#[test]
fn packaged_cli_depth_50000_pipeline_matrix() {
    for args in solving_modes() {
        for file in [false, true] {
            let output = input_transcript(&deep_pipeline::sat_script(), &args, file, "pipeline");
            assert!(output.status.success(), "{args:?}: {output:?}");
            assert_stderr(&output, &args);
            deep_pipeline::assert_sat_output(&output.stdout);
            let output = input_transcript(&deep_pipeline::unsat_script(), &args, file, "pipeline");
            assert!(output.status.success(), "{args:?}: {output:?}");
            assert_eq!(output.stdout, b"unsat\n");
            assert_stderr(&output, &args);

            for script in [
                format!("(assert {})", deep_pipeline::nested_not("unknown")),
                format!("(assert {}p", "(not ".repeat(deep_pipeline::DEPTH)),
            ] {
                let output = input_transcript(&script, &args, file, "pipeline");
                assert_eq!(output.status.code(), Some(1), "{args:?}: {output:?}");
                assert!(output.stderr.is_empty());
                assert!(output.stdout.starts_with(b"(error \""));
                assert_eq!(
                    output.stdout.iter().filter(|&&byte| byte == b'\n').count(),
                    1
                );
            }
        }
    }
    for args in capture_modes() {
        for file in [false, true] {
            let output = input_transcript(&deep_pipeline::unsat_script(), &args, file, "capture");
            assert!(output.status.success(), "{args:?}: {output:?}");
            assert!(output.stderr.is_empty());
            assert!(output.stdout.ends_with(b"end\tcomplete\t1\n"));
        }
    }
}

#[test]
fn packaged_cli_depth_50000_track_matrix() {
    for args in track_modes() {
        for file in [false, true] {
            for sat in [false, true] {
                let output = input_transcript(&track_script(&args, sat), &args, file, "tracks");
                let model = args.contains(&"--competition=model-validation");
                assert_eq!(
                    output.status.success(),
                    sat || !model,
                    "{args:?}: {output:?}"
                );
                assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
                let text = std::str::from_utf8(&output.stdout).unwrap();
                let lines = text.lines().collect::<Vec<_>>();
                assert_eq!(
                    lines
                        .iter()
                        .filter(|&&line| line == "sat" || line == "unsat")
                        .copied()
                        .collect::<Vec<_>>(),
                    vec![if sat { "sat" } else { "unsat" }],
                    "{args:?}: {text}"
                );
                if model && sat {
                    assert_eq!(text.matches("(define-fun |p| () Bool true)").count(), 1);
                } else if model {
                    assert!(text.ends_with("(error \"command failed\")\n"), "{text}");
                } else {
                    assert!(
                        lines
                            .iter()
                            .all(|&line| matches!(line, "success" | "sat" | "unsat")),
                        "{text}"
                    );
                }
            }
            for suffix in [
                format!("(assert {})", deep_pipeline::nested_not("unknown")),
                format!("(assert {}p", "(not ".repeat(deep_pipeline::DEPTH)),
            ] {
                let script = format!("{}(declare-fun p () Bool){suffix}", track_prefix(&args));
                let output = input_transcript(&script, &args, file, "tracks");
                assert_eq!(output.status.code(), Some(1), "{args:?}: {output:?}");
                assert!(output.stderr.is_empty());
                let text = std::str::from_utf8(&output.stdout).unwrap();
                assert_eq!(
                    text.lines()
                        .filter(|line| line.starts_with("(error "))
                        .count(),
                    1,
                    "{text}"
                );
                assert!(
                    !text
                        .lines()
                        .any(|line| matches!(line, "sat" | "unsat" | "unknown")),
                    "{text}"
                );
            }
        }
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use super::{capture_modes, solving_modes, track_modes};
    use std::io;
    use std::os::raw::{c_int, c_ulong};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};

    const MIB: usize = 1024 * 1024;
    const RLIMIT_AS: c_int = 9;

    #[repr(C)]
    struct Rlimit {
        current: c_ulong,
        maximum: c_ulong,
    }
    extern "C" {
        fn getrlimit(resource: c_int, limit: *mut Rlimit) -> c_int;
        fn setrlimit(resource: c_int, limit: *const Rlimit) -> c_int;
    }

    fn child_limit(command: &mut Command, resource: c_int, current: c_ulong) {
        unsafe {
            command.pre_exec(move || {
                let mut limit = Rlimit {
                    current: 0,
                    maximum: 0,
                };
                if getrlimit(resource, &mut limit) != 0 {
                    return Err(io::Error::last_os_error());
                }
                limit.current = current;
                if setrlimit(resource, &limit) != 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

    #[cfg(target_arch = "x86_64")]
    mod stack_wiring {
        use super::{child_limit, MIB};
        use crate::{assert_stderr, capture_modes, solving_modes, track_modes, track_prefix};
        use std::fs;
        use std::io::{self, Write};
        use std::os::raw::{c_int, c_ulong};
        use std::process::{Command, Stdio};
        use std::time::{Duration, Instant};

        const RLIMIT_STACK: c_int = 3;
        const SYS_READ: &str = "0";

        fn waiting_worker_stack(pid: u32) -> io::Result<usize> {
            for task in fs::read_dir(format!("/proc/{pid}/task"))? {
                let task = task?.path();
                if fs::read_to_string(task.join("comm"))?.trim() != "smt-solver" {
                    continue;
                }
                let syscall = fs::read_to_string(task.join("syscall"))?;
                let fields = syscall.split_whitespace().collect::<Vec<_>>();
                // A blocked stdin read exposes the worker's userspace stack pointer.
                if fields.len() != 9 || fields[0] != SYS_READ || fields[1] != "0x0" {
                    continue;
                }
                let stack_pointer =
                    usize::from_str_radix(fields[7].trim_start_matches("0x"), 16).unwrap();
                for mapping in fs::read_to_string(format!("/proc/{pid}/maps"))?.lines() {
                    let mut fields = mapping.split_whitespace();
                    let (start, end) = fields.next().unwrap().split_once('-').unwrap();
                    let start = usize::from_str_radix(start, 16).unwrap();
                    let end = usize::from_str_radix(end, 16).unwrap();
                    if (start..end).contains(&stack_pointer) {
                        assert_eq!(fields.next(), Some("rw-p"));
                        return Ok(end - start);
                    }
                }
            }
            Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "solver worker is not waiting on stdin",
            ))
        }

        #[test]
        fn packaged_cli_uses_explicit_stack_in_every_solver_mode() {
            let proof_path = std::env::temp_dir().join(format!(
                "axiom-smt-stack-wiring-{}.alethe",
                std::process::id()
            ));
            let proof_flag = format!("--proof-output={}", proof_path.display());
            let mut modes = solving_modes();
            modes.extend(capture_modes());
            modes.extend(track_modes());
            if cfg!(feature = "proofs") {
                modes.extend([
                    vec!["--proofs", &proof_flag],
                    vec!["--competition", "--proofs", &proof_flag],
                ]);
                fs::write(&proof_path, []).unwrap();
            }
            for args in modes {
                for soft_limit in [(8 * MIB) as c_ulong, (384 * MIB) as c_ulong, c_ulong::MAX] {
                    let mut command = Command::new(env!("CARGO_BIN_EXE_axiom-smt"));
                    command
                        .args(&args)
                        .env("RUST_MIN_STACK", (512 * MIB).to_string())
                        .stdin(Stdio::piped())
                        .stdout(Stdio::piped())
                        .stderr(Stdio::piped());
                    child_limit(&mut command, RLIMIT_STACK, soft_limit);
                    let mut child = command.spawn().unwrap();
                    let deadline = Instant::now() + Duration::from_secs(10);
                    let measured = loop {
                        match waiting_worker_stack(child.id()) {
                            Ok(size) => break Ok(size),
                            Err(error)
                                if error.kind() == io::ErrorKind::WouldBlock
                                    && Instant::now() < deadline =>
                            {
                                std::thread::sleep(Duration::from_millis(10));
                            }
                            Err(error) => break Err(error),
                        }
                    };
                    let measured = match measured {
                        Ok(size) => size,
                        Err(error) => {
                            let _ = child.kill();
                            let output = child.wait_with_output().unwrap();
                            panic!("{args:?}, soft={soft_limit}: {error}: {output:?}");
                        }
                    };
                    let script = if args.iter().any(|arg| arg.starts_with("--competition=")) {
                        let artifact = if args.contains(&"--competition=model-validation") {
                            "(get-model)"
                        } else {
                            ""
                        };
                        format!("{}(check-sat){artifact}(exit)", track_prefix(&args))
                    } else {
                        String::from("(check-sat)")
                    };
                    child
                        .stdin
                        .take()
                        .unwrap()
                        .write_all(script.as_bytes())
                        .unwrap();
                    let output = child.wait_with_output().unwrap();
                    assert!(output.status.success(), "{args:?}: {output:?}");
                    if args.contains(&"--capture-cli") {
                        assert!(output.stderr.is_empty());
                        assert!(output.stdout.ends_with(b"end\tcomplete\t1\n"));
                    } else if args.iter().any(|arg| arg.starts_with("--competition=")) {
                        assert!(output.stderr.is_empty());
                        let text = std::str::from_utf8(&output.stdout).unwrap();
                        assert_eq!(
                            text.lines().filter(|&line| line == "sat").count(),
                            1,
                            "{args:?}: {text}"
                        );
                    } else {
                        assert_eq!(output.stdout, b"sat\n");
                        assert_stderr(&output, &args);
                    }
                    let expected = if soft_limit == c_ulong::MAX {
                        256 * MIB
                    } else {
                        (256 * MIB).max(soft_limit as usize)
                    };
                    assert!(
                        measured >= expected && measured < expected + MIB,
                        "{args:?}, soft={soft_limit}, stack={measured}, expected={expected}"
                    );
                }
            }
            if cfg!(feature = "proofs") {
                assert!(fs::read(&proof_path).unwrap().is_empty());
                fs::remove_file(&proof_path).unwrap();
            }
        }
    }

    #[test]
    fn competition_worker_spawn_failure_is_silent_and_unsuccessful() {
        for args in solving_modes()
            .into_iter()
            .chain(capture_modes())
            .chain(track_modes())
            .chain([vec!["--competition=bogus"]])
        {
            if !args.iter().any(|arg| arg.starts_with("--competition")) {
                continue;
            }
            let mut command = Command::new(env!("CARGO_BIN_EXE_axiom-smt"));
            command.args(&args).stdin(Stdio::null());
            child_limit(&mut command, RLIMIT_AS, (128 * MIB) as c_ulong);
            let output = command.output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{args:?}: {output:?}");
            assert!(output.stdout.is_empty(), "{args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
        }
    }
}

#[cfg(feature = "proofs")]
#[test]
fn packaged_cli_depth_50000_proof_export() {
    let path = std::env::temp_dir().join(format!(
        "axiom-smt-depth-50000-{}.alethe",
        std::process::id()
    ));
    let mut modes = solving_modes();
    modes.extend(
        track_modes()
            .into_iter()
            .filter(|args| !args.contains(&"--competition=model-validation")),
    );
    for mut args in modes {
        if !args.contains(&"--proofs") {
            continue;
        }
        let flag = format!("--proof-output={}", path.display());
        args.push(&flag);
        let script = if args.iter().any(|arg| arg.starts_with("--competition=")) {
            track_script(&args, false)
        } else {
            deep_pipeline::unsat_script()
        };
        for file in [false, true] {
            std::fs::write(&path, []).unwrap();
            let output = input_transcript(&script, &args, file, "export");
            let proof = std::fs::read_to_string(&path).unwrap();
            assert!(output.status.success(), "{args:?}: {output:?}");
            let text = std::str::from_utf8(&output.stdout).unwrap();
            assert_eq!(
                text.lines().filter(|&line| line == "unsat").count(),
                1,
                "{text}"
            );
            if args.iter().any(|arg| arg.starts_with("--competition=")) {
                assert!(output.stderr.is_empty());
            } else {
                assert_eq!(output.stdout, b"unsat\n");
                assert_stderr(&output, &args);
            }
            assert!(proof.contains("(assume "));
            assert!(proof
                .lines()
                .last()
                .unwrap()
                .contains("(cl) :rule resolution"));
        }
    }
    std::fs::remove_file(path).unwrap();
}
