use std::io::Write;
use std::process::{Command, Output, Stdio};

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-sat");

fn run(cnf: &str, args: &[&str]) -> Output {
    let mut child = Command::new(BINARY)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(cnf.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn model(output: &Output) -> Vec<i64> {
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| line.starts_with("v "))
        .flat_map(|line| {
            line[2..]
                .split_whitespace()
                .map(|t| t.parse::<i64>().unwrap())
                .collect::<Vec<_>>()
        })
        .collect()
}

#[test]
fn satisfiable_cnf_prints_a_model() {
    let cnf = "c comment\np cnf 3 4\n1 2 0\n-1 2 0\n-2 3 0\n-3 -1 0\n";
    let output = run(cnf, &[]);
    assert_eq!(output.status.code(), Some(10));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.lines().any(|l| l == "s SATISFIABLE"), "{stdout}");
    let model = model(&output);
    assert_eq!(model.last(), Some(&0));
    for clause in [[1, 2], [-1, 2], [-2, 3], [-3, -1]] {
        assert!(
            clause.iter().any(|l| model.contains(l)),
            "{model:?} violates {clause:?}"
        );
    }
}

#[test]
fn unsatisfiable_cnf_and_model_suppression() {
    let cnf = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n";
    let output = run(cnf, &["-n"]);
    assert_eq!(output.status.code(), Some(20));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.lines().any(|l| l == "s UNSATISFIABLE"), "{stdout}");
    assert!(model(&output).is_empty());
}

#[test]
fn malformed_input_is_an_error() {
    let output = run("p cnf 2 1\n1 x 0\n", &[]);
    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stderr).contains("unexpected byte"));
}
