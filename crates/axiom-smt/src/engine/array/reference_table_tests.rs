//! The table reader: the pinned header, every row's files, the role lookup, the store-all
//! symbol, and the typed failures on a bad table, a missing file, and a bad lift.

use std::collections::BTreeMap;

use crate::term::Context;

use super::reference_table::{
    self as table, Counts, Expected, Problem, ReaderError, RefusalClass, Row, SolverStatus,
    TableError,
};

fn table_text() -> String {
    std::fs::read_to_string(table::fixture_dir().join("array_rows.tsv"))
        .expect("the table file reads")
}

fn row_named(name: &str) -> Row {
    let table = table::load_table().expect("the reference table reads");
    table
        .rows
        .iter()
        .find(|row| row.name == name)
        .cloned()
        .unwrap_or_else(|| panic!("{name}: the table carries the row"))
}

#[test]
fn the_table_carries_its_pins() {
    let table = table::load_table().expect("the reference table reads");
    assert_eq!(
        table.header.tool_sha256,
        "c51471c8ee463dc6ece91247358a3afa649d5d06d2eb257dc0a32a4d9e2b2c0d"
    );
    for file in [
        "abstract.py",
        "evaluator.py",
        "matcher.py",
        "reader.py",
        "translator.py",
    ] {
        assert!(
            table.header.oracle_sha256.contains_key(file),
            "{file}: pinned"
        );
        assert_eq!(table.header.oracle_sha256[&file.to_string()].len(), 64);
    }
    assert_eq!(table.header.rows, 42);
    assert_eq!(table.header.library, 24);
    assert_eq!(table.header.hand, 18);
    assert_eq!(table.header.abstracts, 42);
    assert_eq!(table.header.models, 20);
    assert_eq!(table.header.oracle, 33);
    assert!(!table.header.cvc5_version.is_empty());
    assert!(!table.header.cvc5_bin_sha256.is_empty());
    assert!(!table.header.z3_version.is_empty());
    assert!(!table.header.z3_bin_sha256.is_empty());
    assert_eq!(table.rows.len(), 42);
}

#[test]
fn every_row_loads_its_files() {
    let table = table::load_table().expect("the reference table reads");
    let mut visited = 0;
    let mut models = 0;
    let mut oracles = 0;
    for row in &table.rows {
        visited += 1;
        let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        assert!(!loaded.roles.is_empty(), "{}: no roles", row.name);
        for roles in &loaded.roles {
            assert_ne!(
                roles.select, roles.store,
                "{}: one symbol, two roles",
                row.name
            );
        }
        let sat = row.cvc5 == SolverStatus::Sat;
        assert_eq!(
            loaded.model.is_some(),
            row.expected == Expected::Admitted && sat,
            "{}: the model column and the table disagree",
            row.name
        );
        assert_eq!(
            loaded.oracle.is_some(),
            row.expected == Expected::Admitted,
            "{}: the oracle column and the table disagree",
            row.name
        );
        if let Some(model) = &loaded.model {
            models += 1;
            assert!(!model.constants.is_empty(), "{}: an empty lift", row.name);
            assert!(!model.defaults.is_empty(), "{}: no default", row.name);
            for name in model.rows.keys() {
                let (_, sort) = &model.constants[name];
                assert_eq!(sort, "Array", "{name}: the rows of a non-array constant");
            }
        }
        if loaded.oracle.is_some() {
            oracles += 1;
        }
    }
    assert_eq!(visited, 42);
    assert_eq!(models, 20);
    assert_eq!(oracles, 33);
}

#[test]
fn const_array_rows_carry_the_store_all_symbol() {
    for name in ["h_ref_const_plain", "h_ref_const_store"] {
        let row = row_named(name);
        let loaded = table::load_row(&row).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        assert_eq!(loaded.roles.len(), 1);
        let symbol = loaded.roles[0]
            .constant_array
            .unwrap_or_else(|| panic!("{name}: the store-all symbol never reached the roles"));
        let declared = loaded
            .problem
            .declarations
            .get("K_0")
            .copied()
            .unwrap_or_else(|| panic!("{name}: K_0 is not declared in the abstract problem"));
        assert_eq!(
            symbol, declared,
            "{name}: the symbol is not the declared K_0"
        );
    }
}

#[test]
fn two_sort_rows_load_both_role_lines() {
    let row = row_named("h_adm_two_sorts");
    let loaded = table::load_row(&row).unwrap_or_else(|error| panic!("h_adm_two_sorts: {error:?}"));
    assert_eq!(
        loaded.roles.len(),
        2,
        "h_adm_two_sorts: the role table is two lines"
    );
    let names: Vec<String> = loaded
        .roles
        .iter()
        .map(|roles| {
            loaded
                .problem
                .context
                .sort_name(roles.array)
                .unwrap_or_else(|error| panic!("h_adm_two_sorts: {error:?}"))
                .expect("a named array sort")
                .to_owned()
        })
        .collect();
    assert_eq!(names, ["A0", "A1"]);
}

#[test]
fn model_paths_are_present_exactly_on_admitted_sat_rows() {
    let table = table::load_table().expect("the reference table reads");
    for row in &table.rows {
        let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        let expected = row.expected == Expected::Admitted && row.cvc5 == SolverStatus::Sat;
        assert_eq!(loaded.model.is_some(), expected, "{}", row.name);
    }
    let present = table.rows.iter().filter(|row| row.model.is_some()).count();
    assert_eq!(present, 20);
}

#[test]
fn oracle_paths_are_present_exactly_on_admitted_rows() {
    let table = table::load_table().expect("the reference table reads");
    for row in &table.rows {
        let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        assert_eq!(
            loaded.oracle.is_some(),
            row.expected == Expected::Admitted,
            "{}",
            row.name
        );
    }
    let present = table.rows.iter().filter(|row| row.oracle.is_some()).count();
    assert_eq!(present, 33);
}

#[test]
fn the_lift_of_two_sorts_keeps_rows_and_defaults() {
    let row = row_named("h_adm_two_sorts");
    let loaded = table::load_row(&row).unwrap_or_else(|error| panic!("h_adm_two_sorts: {error:?}"));
    let model = loaded.model.expect("the sat row carries a lift");
    assert_eq!(model.constants.len(), 6);
    assert_eq!(model.constants["a"].0, "@__Ary0_0");
    assert_eq!(model.constants["e2"].0, "@Elem_1");
    // Well-sorted: each array rows only at the values of its own index sort; the
    // two index sorts are not mixed.
    assert_eq!(model.rows["a"].len(), 1);
    assert_eq!(model.rows["b"].len(), 1);
    assert_eq!(
        model.rows["a"][0],
        ("@Idx_0".to_owned(), "@Elem_0".to_owned())
    );
    assert_eq!(
        model.rows["b"][0],
        ("@Idx2_0".to_owned(), "@Elem_1".to_owned())
    );
    assert_eq!(model.defaults.len(), 2);
    assert_eq!(model.defaults["__Ary0"], "@Elem_0");
    assert_eq!(model.defaults["__Ary1"], "@Elem_1");
}

#[test]
fn a_malformed_row_fails_typed() {
    let text = table_text();
    let lines: Vec<&str> = text.lines().collect();
    let start = lines
        .iter()
        .position(|line| !line.starts_with('#') && !line.starts_with("row"))
        .expect("a data row");
    let mut bad = lines.clone();
    let fields: Vec<&str> = lines[start].split('\t').collect();
    bad[start] = fields[..fields.len() - 1].join("\t").leak();
    let parsed = table::Table::parse(&bad.join("\n"));
    assert!(
        matches!(parsed, Err(TableError::MalformedRow { columns: 13, .. })),
        "{parsed:?}"
    );
}

#[test]
fn an_unknown_column_value_fails_typed() {
    let text = table_text();
    let bad = text.replace(
        "cvc_read5\tQF_AX\tunsat\tunsat\tadmitted",
        "cvc_read5\tQF_AX\tunsat\tunsat\tmaybe",
    );
    assert_ne!(bad, text);
    let parsed = table::Table::parse(&bad);
    assert!(
        matches!(
            parsed,
            Err(TableError::UnknownColumnValue {
                ref row,
                column: "expected",
                ..
            }) if row == "cvc_read5"
        ),
        "{parsed:?}"
    );
}

#[test]
fn the_header_row_count_must_match_the_rows() {
    let text = table_text();
    let lines: Vec<&str> = text.lines().collect();
    let bad = lines[..lines.len() - 1].join("\n");
    let parsed = table::Table::parse(&bad);
    assert!(
        matches!(
            parsed,
            Err(TableError::RowCountMismatch {
                header: 42,
                actual: 41
            })
        ),
        "{parsed:?}"
    );
}

#[test]
fn a_missing_pin_fails_typed() {
    let text = table_text();
    let lines: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with("# rows "))
        .collect();
    let parsed = table::Table::parse(&lines.join("\n"));
    assert!(
        matches!(parsed, Err(TableError::MissingPin("rows"))),
        "{parsed:?}"
    );
}

#[test]
fn a_duplicate_pin_fails_typed() {
    let text = table_text();
    let lines: Vec<&str> = text.lines().collect();
    let mut doubled: Vec<&str> = Vec::new();
    for line in &lines {
        doubled.push(*line);
        if line.starts_with("# rows ") {
            doubled.push(line);
        }
    }
    let parsed = table::Table::parse(&doubled.join("\n"));
    assert!(
        matches!(parsed, Err(TableError::BadPin("rows"))),
        "{parsed:?}"
    );
}

#[test]
fn the_abstracts_pin_must_match_the_rows() {
    let text = table_text();
    let changed = text.replace("# abstracts 42", "# abstracts 41");
    assert_ne!(changed, text, "the abstracts pin is present");
    let parsed = table::Table::parse(&changed);
    assert!(
        matches!(parsed, Err(TableError::InconsistentHeader(_))),
        "{parsed:?}"
    );
}

#[test]
fn a_wrong_column_list_fails_typed() {
    let text = table_text();
    let changed = text.replace("n_witnesses model oracle", "n_witnesses model");
    assert_ne!(changed, text, "the column pin is present");
    let parsed = table::Table::parse(&changed);
    assert!(
        matches!(parsed, Err(TableError::WrongColumns(_))),
        "{parsed:?}"
    );
}

#[test]
fn a_missing_title_line_fails_typed() {
    let text = table_text();
    let lines: Vec<&str> = text
        .lines()
        .filter(|line| *line != "# array reference table")
        .collect();
    let parsed = table::Table::parse(&lines.join("\n"));
    assert!(
        matches!(parsed, Err(TableError::WrongHeader(_))),
        "{parsed:?}"
    );
}

#[test]
fn a_missing_named_file_fails_typed() {
    let row = Row {
        name: String::from("no_such_row"),
        logic: String::from("QF_AX"),
        cvc5: SolverStatus::Unsat,
        z3: SolverStatus::Unsat,
        expected: Expected::Admitted,
        class: None,
        counts: Some(Counts::default()),
        model: None,
        oracle: Some(String::from("no_such_row.smt2")),
    };
    let error = match table::abstract_problem(&row) {
        Err(error) => error,
        Ok(_) => panic!("the abstract problem was read; the file was expected to be missing"),
    };
    assert!(
        matches!(
            error,
            ReaderError::MissingFile {
                kind: "the abstract problem",
                ..
            }
        ),
        "{error:?}"
    );
}

#[test]
fn a_role_symbol_not_declared_fails_typed() {
    let row = row_named("cvc_read5");
    let problem = table::abstract_problem(&row).expect("the abstract problem reads");
    let text = "A0\tIndex\tElement\tsel_9\tsto_0\n";
    let error = table::roles_for(&problem, &row, text).unwrap_err();
    assert!(
        matches!(error, ReaderError::RoleSymbolUnknown { ref name, .. } if name == "sel_9"),
        "{error:?}"
    );
}

#[test]
fn a_malformed_role_line_fails_typed() {
    let row = row_named("cvc_read5");
    let problem = table::abstract_problem(&row).expect("the abstract problem reads");
    let error = table::roles_for(&problem, &row, "A0\tIndex\tElement\tsel_0\n").unwrap_err();
    assert!(
        matches!(
            error,
            ReaderError::MalformedRoleLine {
                line: 1,
                fields: 4,
                ..
            }
        ),
        "{error:?}"
    );
}

#[test]
fn a_malformed_model_line_fails_typed() {
    let row = row_named("h_adm_two_sorts");
    for text in [
        "const\ta\t@__Ary0_0\tArray\textra",
        "bogus\ta",
        "row\ta\t@i",
        "default\t__Ary0",
    ] {
        let error = match table::lifted_model(&row, text) {
            Err(error) => error,
            Ok(_) => panic!("{text}: the model line parsed; a typed failure was expected"),
        };
        assert!(
            matches!(error, ReaderError::MalformedModelLine { .. }),
            "{text}: {error:?}"
        );
    }
}

#[test]
fn a_duplicate_default_fails_typed() {
    let row = row_named("h_adm_two_sorts");
    let text = "default\t__Ary0\t@Elem_0\ndefault\t__Ary0\t@Elem_1\n";
    let error = match table::lifted_model(&row, text) {
        Err(error) => error,
        Ok(_) => panic!("the duplicate default parsed; a typed failure was expected"),
    };
    assert!(
        matches!(error, ReaderError::DuplicateDefault { ref sort, .. } if sort == "__Ary0"),
        "{error:?}"
    );
}

#[test]
fn a_model_row_for_an_undeclared_array_fails_typed() {
    let row = row_named("h_adm_two_sorts");
    let error = match table::lifted_model(&row, "row\tx\t@i\t@e\n") {
        Err(error) => error,
        Ok(_) => panic!("the undeclared array row parsed; a typed failure was expected"),
    };
    assert!(
        matches!(error, ReaderError::ModelRowUnknownArray { ref name, .. } if name == "x"),
        "{error:?}"
    );
}

// One named integrity test per planted failure: each asserts a reader property that the
// corresponding corruption breaks; green on the correct reader, red when the reader is
// mutated to skip a row, misread a column, drop a line, or accept an inconsistency the
// table's own rules forbid.

fn loaded(name: &str) -> table::LoadedRow {
    let row = row_named(name);
    table::load_row(&row).unwrap_or_else(|error| panic!("{name}: {error:?}"))
}

#[test]
fn the_reader_reads_all_rows() {
    let table = table::load_table().expect("the reference table reads");
    assert_eq!(table.rows.len(), table.header.rows, "a row is skipped");
    assert_eq!(table.rows.len(), 42);
    let mut names = table
        .rows
        .iter()
        .map(|row| row.name.clone())
        .collect::<Vec<_>>();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), 42, "a row is read twice or not at all");
}

#[test]
fn the_count_columns_are_in_their_own_places() {
    let row = row_named("h_adm_rw_theorem");
    let counts = row.counts.expect("the row is admitted");
    assert_eq!(counts.instances_raw, 2);
    assert_eq!(counts.row, 1);
    assert_eq!(counts.other, 1);
    assert_eq!(counts.ext, 0);
    assert_eq!(counts.defs, 0);
    assert_eq!(counts.witnesses, 0);
}

#[test]
fn the_expected_column_maps_correctly() {
    let table = table::load_table().expect("the reference table reads");
    let admitted = table
        .rows
        .iter()
        .filter(|row| row.expected == Expected::Admitted)
        .count();
    let refused = table
        .rows
        .iter()
        .filter(|row| row.expected == Expected::Refused)
        .count();
    assert_eq!(admitted, 33, "a row is read as the wrong expected value");
    assert_eq!(refused, 9);
}

#[test]
fn the_class_column_is_parsed() {
    let table = table::load_table().expect("the reference table reads");
    let mut seen = [false; 4];
    for row in &table.rows {
        if let Some(class) = row.class {
            let slot = match class {
                RefusalClass::Nested => 0,
                RefusalClass::InterpretedSort => 1,
                RefusalClass::ConstantArray => 2,
                RefusalClass::Function => 3,
            };
            seen[slot] = true;
        }
    }
    assert!(
        seen.iter().all(|seen| *seen),
        "a refusal class never reached the parsed rows: {seen:?}"
    );
}

#[test]
fn the_role_table_loads_every_line() {
    let loaded = loaded("h_adm_two_sorts");
    assert_eq!(loaded.roles.len(), 2, "a role line is dropped");
}

#[test]
fn models_are_absent_on_unsat_rows() {
    let unsat = loaded("h_adm_unsat");
    assert!(unsat.model.is_none(), "an unsat row carries a model");
    let sat = loaded("h_adm_one_elem");
    assert!(sat.model.is_some(), "an admitted sat row loses its model");
    let text = table_text();
    let original =
        "h_adm_unsat\tQF_AX\tunsat\tunsat\tadmitted\t\t0\t0\t0\t0\t0\t0\t\th_adm_unsat.smt2";
    assert!(text.contains(original), "the unsat row is in the table");
    let bad = text.replace(
        original,
        "h_adm_unsat\tQF_AX\tunsat\tunsat\tadmitted\t\t0\t0\t0\t0\t0\t0\tmodels/h_adm_unsat.json\th_adm_unsat.smt2",
    );
    let error = table::Table::parse(&bad).expect_err("an unsat row naming a model must be refused");
    assert!(
        matches!(error, TableError::InconsistentColumns { .. }),
        "the model column was not checked on an unsat row: {error:?}"
    );
}

#[test]
fn the_header_row_count_is_enforced() {
    let text = table_text();
    let mut lines: Vec<String> = text.lines().map(String::from).collect();
    lines.pop().expect("the table has rows"); // drop the last data row
    let error = table::Table::parse(&lines.join("\n"))
        .expect_err("41 rows under a 42-row header must be refused");
    assert!(
        matches!(error, TableError::RowCountMismatch { .. }),
        "the row count was not compared: {error:?}"
    );
}

#[test]
fn the_status_columns_map_correctly() {
    let table = table::load_table().expect("the reference table reads");
    for row in &table.rows {
        assert_eq!(row.cvc5, row.z3, "{}: the solvers disagree", row.name);
        if row.name == "h_adm_one_elem" {
            assert_eq!(row.cvc5, SolverStatus::Sat, "h_adm_one_elem is sat");
        }
    }
}

fn contrived_row() -> Row {
    Row {
        name: String::from("contrived"),
        logic: String::from("QF_AX"),
        cvc5: SolverStatus::Sat,
        z3: SolverStatus::Sat,
        expected: Expected::Refused,
        class: Some(RefusalClass::ConstantArray),
        counts: None,
        model: None,
        oracle: None,
    }
}

/// A small QF_AX abstract form built in the test: one array sort `A0` over index `I` and
/// element `E`, with `const_symbols` many `K_<n>` nullary constants of the array sort.
fn contrived_problem(const_symbols: usize) -> Problem {
    let mut context = Context::new();
    let array = context.fresh_sort("A0").unwrap();
    let index = context.fresh_sort("I").unwrap();
    let element = context.fresh_sort("E").unwrap();
    let select = context.declare("sel_0", &[array, index], element).unwrap();
    let store = context
        .declare("sto_0", &[array, index, element], array)
        .unwrap();
    let mut declarations = BTreeMap::new();
    declarations.insert("sel_0".to_string(), select);
    declarations.insert("sto_0".to_string(), store);
    for number in 0..const_symbols {
        let name = format!("K_{number}");
        let symbol = context.declare(name.as_str(), &[], array).unwrap();
        declarations.insert(name, symbol);
    }
    let mut sorts = BTreeMap::new();
    sorts.insert("A0".to_string(), array);
    sorts.insert("I".to_string(), index);
    sorts.insert("E".to_string(), element);
    Problem {
        row: String::from("contrived"),
        context,
        assertions: Vec::new(),
        sorts,
        declarations,
    }
}

#[test]
fn two_const_symbols_of_the_array_sort_are_ambiguous() {
    let problem = contrived_problem(2);
    let error =
        table::roles_for(&problem, &contrived_row(), "A0\tI\tE\tsel_0\tsto_0\n").unwrap_err();
    assert!(
        matches!(error, ReaderError::ConstSymbolAmbiguous { .. }),
        "{error:?}"
    );
}

#[test]
fn a_const_array_row_with_no_const_symbol_is_absent() {
    let problem = contrived_problem(0);
    let error =
        table::roles_for(&problem, &contrived_row(), "A0\tI\tE\tsel_0\tsto_0\n").unwrap_err();
    assert!(
        matches!(error, ReaderError::ConstSymbolAbsent { .. }),
        "{error:?}"
    );
}
