use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};
use std::io::Read;

#[test]
#[ignore]
fn source_file_decisions() {
    let path = std::env::var("UFLA_SCRIPT_INPUT").expect("input path");
    let logic = std::env::var("UFLA_SCRIPT_LOGIC").expect("input logic");
    let mut input = std::fs::File::open(path).unwrap();
    let mut driver = Driver::new(&logic).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut reader = FormReader::new("input");
    let mut buffer = [0; 16_384];
    let mut check = 0;
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => {
                let (name, argument) = crate::script_route::head(form).unwrap();
                match name {
                    "check-sat" => {
                        let answer = driver.check(control.clone()).unwrap();
                        println!(
                            "CHECK\t{check}\t{answer:?}\t{}",
                            driver.reason().unwrap_or("")
                        );
                        check += 1;
                    }
                    "push" => driver
                        .push(argument.and_then(|value| value.parse().ok()))
                        .unwrap()
                        .unwrap(),
                    "pop" => driver
                        .pop(argument.and_then(|value| value.parse().ok()))
                        .unwrap()
                        .unwrap(),
                    "reset" => driver = Driver::new(&logic).unwrap(),
                    "set-logic" | "set-option" | "set-info" | "get-info" | "get-model"
                    | "get-value" | "get-unsat-core" | "exit" => {}
                    _ if crate::script_route::DRIVEN.contains(&name) => {
                        driver.command(form, &control).unwrap();
                    }
                    _ => println!("REFUSED\t{name}"),
                }
            }
            ReadOutcome::NeedMore => {
                let count = input.read(&mut buffer).unwrap();
                if count == 0 {
                    reader.finish();
                } else {
                    reader.feed(&buffer[..count]).unwrap();
                }
            }
            ReadOutcome::Eof => break,
        }
    }
    assert!(check > 0);
}
