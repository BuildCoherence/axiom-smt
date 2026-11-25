use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use rug::Rational;

use super::tableau::Side;
use super::tests::{apply, build, coefficients, independent, premise, q, verify, Premise, System};

fn elapsed_seconds(duration: std::time::Duration) -> String {
    format!("{}.{:09}", duration.as_secs(), duration.subsec_nanos())
}

fn elimination(system: &System) -> bool {
    let mut inequalities: Vec<(Vec<Rational>, Rational, bool)> = system
        .bounds
        .iter()
        .map(|bound| {
            let sign = if bound.side == Side::Upper { 1 } else { -1 };
            let left = coefficients(system, bound.variable)
                .into_iter()
                .map(|x| x * sign)
                .collect();
            (left, independent(&bound.value) * sign, bound.strict)
        })
        .collect();
    for variable in 0..system.variables {
        if inequalities.iter().any(|(left, right, strict)| {
            left.iter().all(|x| x == &0) && (right < &0 || (right == &0 && *strict))
        }) {
            return false;
        }
        let positive: Vec<_> = inequalities
            .iter()
            .filter(|(left, _, _)| left[variable] > 0)
            .collect();
        let negative: Vec<_> = inequalities
            .iter()
            .filter(|(left, _, _)| left[variable] < 0)
            .collect();
        let mut next: Vec<_> = inequalities
            .iter()
            .filter(|(left, _, _)| left[variable] == 0)
            .cloned()
            .collect();
        for (a, ar, astrict) in &positive {
            for (b, br, bstrict) in &negative {
                let p = -b[variable].clone();
                let r = a[variable].clone();
                let left = a
                    .iter()
                    .zip(b)
                    .map(|(x, y)| x.clone() * &p + y.clone() * &r)
                    .collect();
                next.push((
                    left,
                    ar.clone() * &p + br.clone() * &r,
                    *astrict || *bstrict,
                ));
            }
        }
        inequalities = next;
    }
    !inequalities
        .iter()
        .any(|(_, right, strict)| right < &0 || (right == &0 && *strict))
}

fn parse_system(line: &str) -> (String, System, bool) {
    let cells: Vec<_> = line.split('\t').collect();
    assert_eq!(cells.len(), 6);
    let variables = cells[2].parse().unwrap();
    let rows = if cells[3] == "-" {
        vec![]
    } else {
        cells[3]
            .split(';')
            .map(|row| row.split(',').map(q).collect())
            .collect()
    };
    let bounds = if cells[4] == "-" {
        vec![]
    } else {
        cells[4]
            .split(';')
            .map(|bound| {
                let fields: Vec<_> = bound.split(',').collect();
                assert_eq!(fields.len(), 5);
                let side = match fields[1] {
                    "L" => Side::Lower,
                    "U" => Side::Upper,
                    _ => panic!("bound side"),
                };
                let strict = match fields[3] {
                    "0" => false,
                    "1" => true,
                    _ => panic!("bound strictness"),
                };
                premise(
                    fields[0].parse().unwrap(),
                    side,
                    fields[2],
                    strict,
                    fields[4].parse().unwrap(),
                )
            })
            .collect()
    };
    assert!(matches!(cells[5], "sat" | "unsat"));
    (
        cells[1].to_owned(),
        System {
            variables,
            rows,
            bounds,
        },
        cells[5] == "sat",
    )
}

#[test]
fn reference_table_models_and_conflicts_are_exact() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lra/reference-vectors.tsv");
    let text = std::fs::read_to_string(path).unwrap();
    let mut lines = text.lines();
    let header: BTreeMap<_, _> = lines
        .next()
        .unwrap()
        .split_whitespace()
        .skip(2)
        .map(|cell| cell.split_once('=').unwrap())
        .collect();
    let counts: BTreeMap<_, _> = lines
        .next()
        .unwrap()
        .split_whitespace()
        .skip(2)
        .map(|cell| {
            let (family, count) = cell.split_once('=').unwrap();
            (family.to_owned(), count.parse::<usize>().unwrap())
        })
        .collect();
    assert_eq!(header["confirmed"], "three-way");
    assert_eq!(header["dropped"], "0");
    assert_eq!(
        lines.next().unwrap(),
        "id\tfamily\tvariables\trows\tbounds\tstatus"
    );
    let mut observed = BTreeMap::new();
    let mut family_pivots = BTreeMap::new();
    let mut identities = BTreeSet::new();
    let mut system_encodings = BTreeSet::new();
    let (mut total, mut feasible, mut infeasible, mut max_pivots, mut max_bits) = (0, 0, 0, 0, 0);
    let started = Instant::now();
    let mut largest = (0, 0, 0, 0, std::time::Duration::ZERO);
    let mut largest_count = 0;
    for line in lines {
        assert!(identities.insert(line.split('\t').next().unwrap()));
        assert!(system_encodings.insert(line.split('\t').skip(2).take(3).collect::<Vec<_>>()));
        let (family, system, expected) = parse_system(line);
        *observed.entry(family.clone()).or_insert(0) += 1;
        if family == "unbounded" {
            assert!(system
                .rows
                .iter()
                .all(|row| independent(row.last().unwrap()) == 0));
            assert!(system
                .bounds
                .iter()
                .all(|bound| usize::try_from(bound.variable).unwrap() >= system.variables));
        }
        let mut kernel = build(&system);
        let now = Instant::now();
        assert_eq!(verify(&system, &mut kernel), expected, "{line}");
        let elapsed = now.elapsed();
        *family_pivots.entry(family).or_insert(0) += kernel.pivots();
        total += 1;
        if expected {
            feasible += 1;
        } else {
            infeasible += 1;
        }
        max_pivots = max_pivots.max(kernel.pivots());
        max_bits = max_bits.max(kernel.largest_numerator_bits());
        if system.variables + system.rows.len() > largest.0 + largest.1 {
            largest = (
                system.variables,
                system.rows.len(),
                0,
                0,
                std::time::Duration::ZERO,
            );
            largest_count = 0;
        }
        if system.variables + system.rows.len() == largest.0 + largest.1 {
            largest_count += 1;
            largest.2 = largest.2.max(kernel.pivots());
            largest.3 = largest.3.max(kernel.largest_numerator_bits());
            largest.4 += elapsed;
        }
    }
    assert_eq!(observed, counts);
    assert_eq!(total, header["rows"].parse::<usize>().unwrap());
    assert_eq!(counts.len(), header["families"].parse::<usize>().unwrap());
    assert_eq!(total, 2304);
    assert_eq!(counts.len(), 9);
    assert_eq!(largest_count, 51);
    assert!(counts.values().all(|count| *count == 256));
    assert!(family_pivots["degenerate"] > 0);
    println!("family_pivots {family_pivots:?}");
    println!("table rows={total} feasible={feasible} infeasible={infeasible} families={} seconds={} max_pivots={max_pivots} largest_numerator_bits={max_bits}", counts.len(), elapsed_seconds(started.elapsed()));
    println!(
        "largest_table systems={largest_count} variables={} rows={} max_pivots={} largest_numerator_bits={} seconds={}",
        largest.0,
        largest.1,
        largest.2,
        largest.3,
        elapsed_seconds(largest.4)
    );
}

fn small_bound(variable: u32, code: usize, tag: u32) -> Premise {
    let side = if code / 6 == 0 {
        Side::Lower
    } else {
        Side::Upper
    };
    let value = i64::try_from((code % 6) / 2).unwrap() - 1;
    premise(variable, side, &value.to_string(), code % 2 == 1, tag)
}

#[test]
fn exhaustive_two_variable_two_row_family_matches_elimination() {
    let started = Instant::now();
    let mut count = 0;
    for a in -1..=2 {
        for b in -1..=2 {
            for c in -1..=2 {
                for d in -1..=2 {
                    let mut system = System {
                        variables: 2,
                        rows: vec![
                            vec![q(&a.to_string()), q(&b.to_string())],
                            vec![q(&c.to_string()), q(&d.to_string())],
                        ],
                        bounds: vec![],
                    };
                    assert_eq!(verify(&system, &mut build(&system)), elimination(&system));
                    count += 1;
                    for variable in 0..4 {
                        for bound in 0..12 {
                            system.bounds = vec![small_bound(variable, bound, 0)];
                            assert_eq!(verify(&system, &mut build(&system)), elimination(&system));
                            count += 1;
                        }
                    }
                    for first in 0..12 {
                        for second in 0..12 {
                            system.bounds =
                                vec![small_bound(2, first, 0), small_bound(3, second, 1)];
                            assert_eq!(verify(&system, &mut build(&system)), elimination(&system));
                            count += 1;
                            system.bounds.push(premise(0, Side::Upper, "0", false, 2));
                            assert_eq!(verify(&system, &mut build(&system)), elimination(&system));
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(count, 86272);
    assert!(started.elapsed() < std::time::Duration::from_secs(120));
    println!(
        "exhaustive systems={count} equal={count} seconds={}",
        elapsed_seconds(started.elapsed())
    );
}

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn choice(&mut self, count: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(count).unwrap()).unwrap()
    }
    fn coefficient(&mut self) -> ExactRational {
        q(&(i64::try_from(self.choice(5)).unwrap() - 2).to_string())
    }
}

use crate::exact::ExactRational;

#[test]
fn seeded_bound_trail_replay_matches_fresh_solving() {
    let started = Instant::now();
    let mut checks = 0;
    let mut operations = [0; 5];
    for seed in 1..=1000 {
        let mut random = Random(seed);
        let mut system = System {
            variables: 3,
            rows: vec![],
            bounds: vec![],
        };
        let mut kernel = build(&system);
        let mut marks = vec![];
        for step in 0..40 {
            let operation = if step < 5 { step } else { random.choice(5) };
            operations[operation] += 1;
            match operation {
                0 => {
                    let row: Vec<_> = (0..3).map(|_| random.coefficient()).collect();
                    let slack = kernel
                        .new_row(
                            row.iter()
                                .enumerate()
                                .map(|(v, c)| (u32::try_from(v).unwrap(), c.clone())),
                        )
                        .unwrap();
                    assert_eq!(usize::try_from(slack).unwrap(), 3 + system.rows.len());
                    system.rows.push(row);
                }
                1 => {
                    let variable = u32::try_from(random.choice(3 + system.rows.len())).unwrap();
                    let side = if random.choice(2) == 0 {
                        Side::Lower
                    } else {
                        Side::Upper
                    };
                    let strict = random.choice(2) == 0;
                    let bound = Premise {
                        variable,
                        side,
                        strict,
                        value: random.coefficient(),
                        tag: u32::try_from(step).unwrap(),
                    };
                    system.bounds.push(bound.clone());
                    if let super::tableau::BoundResult::Infeasible(conflict) =
                        apply(&mut kernel, &bound)
                    {
                        assert!(super::tests::accepts_conflict(&system, &conflict));
                    }
                }
                2 => marks.push((kernel.mark(), system.bounds.len())),
                3 => {}
                4 => {
                    if let Some((mark, keep)) = marks.pop() {
                        kernel.backtrack_to(mark).unwrap();
                        system.bounds.truncate(keep);
                    }
                }
                _ => unreachable!(),
            }
            let expected = verify(&system, &mut build(&system));
            assert_eq!(
                verify(&system, &mut kernel),
                expected,
                "seed={seed} step={step}"
            );
            checks += 1;
        }
    }
    assert_eq!(checks, 40000);
    assert!(operations.iter().all(|n| *n >= 1000));
    println!(
        "replay sequences=1000 checks={checks} equal={checks} operations={operations:?} seconds={}",
        elapsed_seconds(started.elapsed())
    );
}

#[test]
fn dense_two_hundred_variable_system_reports_growth() {
    let mut random = Random(20261013);
    let mut system = System {
        variables: 200,
        rows: vec![],
        bounds: vec![],
    };
    let witness: Vec<_> = (0..200).map(|_| random.coefficient()).collect();
    for r in 0..200 {
        let row: Vec<_> = (0..200)
            .map(|_| {
                let value = if random.choice(2) == 0 { 1 } else { -1 };
                q(&value.to_string())
            })
            .collect();
        let mut sum = Rational::from(0);
        for (coefficient, value) in row.iter().zip(&witness) {
            sum += independent(coefficient) * independent(value);
        }
        let value = ExactRational::parse(&sum.to_string()).unwrap();
        system.rows.push(row);
        for side in [Side::Lower, Side::Upper] {
            system.bounds.push(Premise {
                variable: u32::try_from(200 + r).unwrap(),
                side,
                value: value.clone(),
                strict: false,
                tag: u32::try_from(system.bounds.len()).unwrap(),
            });
        }
    }
    let started = Instant::now();
    let mut kernel = build(&system);
    assert!(verify(&system, &mut kernel));
    let seconds = elapsed_seconds(started.elapsed());
    println!(
        "dense variables=200 rows=200 pivots={} seconds={seconds} largest_numerator_bits={}",
        kernel.pivots(),
        kernel.largest_numerator_bits()
    );
}

fn code_tokens(source: &str) -> Vec<String> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut position = 0;
    while position < bytes.len() {
        if bytes[position..].starts_with(b"//") {
            while position < bytes.len() && bytes[position] != b'\n' {
                position += 1;
            }
        } else if bytes[position..].starts_with(b"/*") {
            position += 2;
            let mut depth = 1;
            while position < bytes.len() && depth > 0 {
                if bytes[position..].starts_with(b"/*") {
                    depth += 1;
                    position += 2;
                } else if bytes[position..].starts_with(b"*/") {
                    depth -= 1;
                    position += 2;
                } else {
                    position += 1;
                }
            }
        } else if bytes[position] == b'\'' && bytes.get(position + 2) == Some(&b'\'') {
            position += 3;
        } else if bytes[position] == b'\''
            && bytes.get(position + 1) == Some(&b'\\')
            && bytes.get(position + 3) == Some(&b'\'')
        {
            position += 4;
        } else if bytes[position] == b'"' {
            position += 1;
            while position < bytes.len() {
                if bytes[position] == b'\\' {
                    position += 2;
                } else if bytes[position] == b'\'' && bytes.get(position + 2) == Some(&b'\'') {
                    position += 3;
                } else if bytes[position] == b'\''
                    && bytes.get(position + 1) == Some(&b'\\')
                    && bytes.get(position + 3) == Some(&b'\'')
                {
                    position += 4;
                } else if bytes[position] == b'"' {
                    position += 1;
                    break;
                } else {
                    position += 1;
                }
            }
        } else if bytes[position].is_ascii_alphanumeric() || bytes[position] == b'_' {
            let start = position;
            while position < bytes.len()
                && (bytes[position].is_ascii_alphanumeric() || bytes[position] == b'_')
            {
                position += 1;
            }
            tokens.push(source[start..position].to_owned());
        } else {
            position += 1;
        }
    }
    tokens
}

#[test]
fn kernel_source_has_no_floating_point_or_casts() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/engine/lra");
    let forbidden = ["as".to_owned(), ["f", "32"].concat(), ["f", "64"].concat()];
    let mut files = 0;
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "rs") {
            let source = std::fs::read_to_string(&path).unwrap();
            let tokens = code_tokens(&source);
            for token in &forbidden {
                assert!(
                    !tokens.contains(token),
                    "{} contains {token}",
                    path.display()
                );
            }
            files += 1;
        }
    }
    assert_eq!(files, 5);
}

#[test]
fn source_scan_distinguishes_code_from_comments_and_literals() {
    let tokens = code_tokens("let value: f32 = input as f64; // f32\n let text = \"as f64\"; /* outer /* f32 */ as */ let quote = b'\"'; let cast = x as u32;");
    assert_eq!(tokens.iter().filter(|token| *token == "as").count(), 2);
    assert_eq!(tokens.iter().filter(|token| *token == "f32").count(), 1);
    assert_eq!(tokens.iter().filter(|token| *token == "f64").count(), 1);
}
