#![cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]

//! DIMACS CNF driver for the engine's CDCL core, used to benchmark it against SAT solvers.

use std::io::{self, BufWriter, Read, Write};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use axiom_smt::engine::lit::{LBool, Var};
use axiom_smt::engine::sat::{SolveResult, Solver, SolverStats};
use axiom_smt::engine::theory::NoTheory;

const USAGE: &str = "Usage: axiom-sat [-n] [-t SECONDS] [FILE]\n\
Solves a DIMACS CNF file (stdin without FILE) and prints SAT-competition output.\n\
-n omits the model; -t gives up after SECONDS and answers UNKNOWN.\n\
Exit status: 10 satisfiable, 20 unsatisfiable, 0 unknown, 1 error.\n";

struct Options {
    model: bool,
    limit: Option<Duration>,
    path: Option<String>,
}

fn parse_args() -> Result<Options, String> {
    let mut options = Options {
        model: true,
        limit: None,
        path: None,
    };
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        #[allow(clippy::disallowed_methods, reason = "R B001")]
        match arg.as_str() {
            "-n" => options.model = false,
            "-t" => {
                let seconds = args.next().ok_or("-t needs a value")?;
                let seconds: f64 = seconds
                    .parse()
                    .map_err(|_| format!("invalid -t value {seconds:?}"))?;
                options.limit = Some(Duration::from_secs_f64(seconds));
            }
            "-h" | "--help" => return Err(String::new()),
            _ if arg.starts_with('-') => return Err(format!("unknown option {arg:?}")),
            _ if options.path.is_none() => options.path = Some(arg),
            _ => return Err("more than one input file".into()),
        }
    }
    Ok(options)
}

/// Adds the clauses of a DIMACS CNF text to `solver`, creating variables on demand.
fn load(text: &[u8], solver: &mut Solver<NoTheory>) -> Result<usize, String> {
    let mut clause = Vec::new();
    let mut clauses = 0;
    let mut i = 0;
    while i < text.len() {
        match text[i] {
            b'c' | b'p' => {
                let end = text[i..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(text.len(), |p| i + p);
                if text[i] == b'p' {
                    let header =
                        std::str::from_utf8(&text[i..end]).map_err(|_| "invalid header")?;
                    let fields: Vec<&str> = header.split_whitespace().collect();
                    let vars: u32 = match fields.as_slice() {
                        ["p", "cnf", vars, _] => {
                            vars.parse().map_err(|_| "invalid variable count")?
                        }
                        _ => return Err(format!("invalid header {header:?}")),
                    };
                    while solver.num_vars() < vars {
                        solver.new_var();
                    }
                }
                i = end;
            }
            b'%' => break,
            b'-' | b'0'..=b'9' => {
                let negative = text[i] == b'-';
                if negative {
                    i += 1;
                }
                let mut value: u64 = 0;
                let start = i;
                while i < text.len() && text[i].is_ascii_digit() {
                    value = value * 10 + u64::from(text[i] - b'0');
                    if value > u64::from(u32::MAX) {
                        return Err("variable index out of range".into());
                    }
                    i += 1;
                }
                if i == start {
                    return Err("stray '-'".into());
                }
                if value == 0 {
                    clauses += 1;
                    solver.add_clause(&clause);
                    clause.clear();
                } else {
                    let var = (value - 1) as u32;
                    while solver.num_vars() <= var {
                        solver.new_var();
                    }
                    clause.push(Var(var).lit(negative));
                }
            }
            b if b.is_ascii_whitespace() => i += 1,
            b => return Err(format!("unexpected byte {:?}", b as char)),
        }
    }
    if !clause.is_empty() {
        return Err("last clause is not terminated by 0".into());
    }
    Ok(clauses)
}

fn print_stats(out: &mut impl Write, stats: &SolverStats, seconds: f64) -> io::Result<()> {
    let rate = |n: u64| n as f64 / seconds.max(1e-9);
    writeln!(out, "c decisions     : {}", stats.decisions)?;
    writeln!(
        out,
        "c propagations  : {} ({:.0}/s)",
        stats.propagations,
        rate(stats.propagations)
    )?;
    writeln!(
        out,
        "c conflicts     : {} ({:.0}/s)",
        stats.conflicts,
        rate(stats.conflicts)
    )?;
    writeln!(out, "c restarts      : {}", stats.restarts)?;
    writeln!(out, "c learned       : {}", stats.learned_clauses)?;
    writeln!(out, "c minimized     : {}", stats.minimized_literals)?;
    writeln!(out, "c reductions    : {}", stats.reductions)?;
    writeln!(out, "c mode switches : {}", stats.mode_switches)?;
    writeln!(out, "c rephases      : {}", stats.rephases)?;
    writeln!(out, "c solve time    : {seconds:.3} s")
}

#[allow(clippy::disallowed_methods, reason = "R B003; R B007")]
fn run(options: &Options) -> Result<SolveResult, String> {
    #[allow(clippy::disallowed_methods, reason = "R B002")]
    let start = Instant::now();
    let mut text = Vec::new();
    match &options.path {
        Some(path) => text = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?,
        None => {
            io::stdin()
                .read_to_end(&mut text)
                .map_err(|e| e.to_string())?;
        }
    }
    let mut solver = Solver::new(NoTheory);
    let clauses = load(&text, &mut solver)?;
    drop(text);
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    let io_error = |e: io::Error| e.to_string();
    writeln!(out, "c variables     : {}", solver.num_vars()).map_err(io_error)?;
    writeln!(out, "c clauses       : {clauses}").map_err(io_error)?;
    writeln!(
        out,
        "c parse time    : {:.3} s",
        start.elapsed().as_secs_f64()
    )
    .map_err(io_error)?;
    #[allow(clippy::disallowed_methods, reason = "R B004")]
    let solve_start = Instant::now();
    let deadline = options.limit.map(|limit| start + limit);
    #[allow(clippy::disallowed_methods, reason = "R B006")]
    let mut stop = || deadline.is_some_and(|d| Instant::now() >= d);
    let result = solver.solve(&[], &mut stop);
    print_stats(
        &mut out,
        solver.stats(),
        solve_start.elapsed().as_secs_f64(),
    )
    .map_err(io_error)?;
    match result {
        SolveResult::Sat => {
            writeln!(out, "s SATISFIABLE").map_err(io_error)?;
            if options.model {
                let mut line = String::from("v");
                for v in 0..solver.num_vars() {
                    let lit = Var(v).pos();
                    let value = match solver.model_value(lit) {
                        LBool::False => (!lit).to_dimacs(),
                        _ => lit.to_dimacs(),
                    };
                    let word = format!(" {value}");
                    if line.len() + word.len() > 78 {
                        writeln!(out, "{line}").map_err(io_error)?;
                        line = String::from("v");
                    }
                    line.push_str(&word);
                }
                writeln!(out, "{line} 0").map_err(io_error)?;
            }
        }
        SolveResult::Unsat => writeln!(out, "s UNSATISFIABLE").map_err(io_error)?,
        SolveResult::Unknown => writeln!(out, "s UNKNOWN").map_err(io_error)?,
    }
    out.flush().map_err(io_error)?;
    Ok(result)
}

fn main() -> ExitCode {
    let options = match parse_args() {
        Ok(options) => options,
        Err(message) => {
            if !message.is_empty() {
                eprintln!("axiom-sat: {message}");
            }
            eprint!("{USAGE}");
            return ExitCode::from(1);
        }
    };
    match run(&options) {
        Ok(SolveResult::Sat) => ExitCode::from(10),
        Ok(SolveResult::Unsat) => ExitCode::from(20),
        Ok(SolveResult::Unknown) => ExitCode::from(0),
        Err(message) => {
            eprintln!("axiom-sat: {message}");
            ExitCode::from(1)
        }
    }
}
