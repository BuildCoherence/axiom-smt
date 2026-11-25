//! The one reader of the array reference table and its per-row files: the pinned header,
//! the rows, the abstract problem in a term context, the role table as [`ArrayRoles`],
//! and the lifted model as plain data.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use crate::command::execute;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use crate::session::Session;
use crate::term::{Context, Declaration, Operator, Sort, SortDescriptor, Term};

use super::ArrayRoles;

const TABLE_FILE: &str = "array_rows.tsv";
const COLUMNS: [&str; 14] = [
    "row",
    "logic",
    "cvc5",
    "z3",
    "expected",
    "class",
    "n_instances_raw",
    "n_row",
    "n_other",
    "n_ext",
    "n_defs",
    "n_witnesses",
    "model",
    "oracle",
];
const COUNT_COLUMNS: [&str; 6] = [
    "n_instances_raw",
    "n_row",
    "n_other",
    "n_ext",
    "n_defs",
    "n_witnesses",
];
const ORACLE_PINS: [&str; 5] = [
    "abstract.py",
    "evaluator.py",
    "matcher.py",
    "reader.py",
    "translator.py",
];
const LOGICS: [&str; 2] = ["QF_AX", "QF_AUFLIA"];

/// A header pin the table must carry, missing, duplicated, or malformed in the table text.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum TableError {
    /// A required `#` pin line is absent from the header.
    MissingPin(&'static str),
    /// A `#` pin line appears twice or is not well formed.
    BadPin(&'static str),
    /// The `# columns:` line does not name the fourteen columns in order.
    WrongColumns(String),
    /// The tab-separated header line differs from the pinned column list.
    WrongHeader(String),
    /// A data row does not carry the fourteen columns.
    MalformedRow { row: String, columns: usize },
    /// A column value outside its allowed set, or a count field that is not decimal.
    UnknownColumnValue {
        row: String,
        column: &'static str,
        value: String,
    },
    /// A cross-column rule the header pins is broken on one row.
    InconsistentColumns { row: String, detail: &'static str },
    /// A cross-column rule the header pins is broken at the header level.
    InconsistentHeader(&'static str),
    /// The data-row count differs from the header's `# rows` pin.
    RowCountMismatch { header: usize, actual: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Header {
    pub(super) tool_sha256: String,
    /// Pinned oracle tool files to their sha256.
    pub(super) oracle_sha256: BTreeMap<String, String>,
    pub(super) cvc5_version: String,
    pub(super) cvc5_bin_sha256: String,
    pub(super) cvc5_flags: String,
    pub(super) z3_version: String,
    pub(super) z3_bin_sha256: String,
    pub(super) z3_flags: String,
    pub(super) rows: usize,
    pub(super) library: usize,
    pub(super) hand: usize,
    pub(super) abstracts: usize,
    pub(super) models: usize,
    pub(super) oracle: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SolverStatus {
    Sat,
    Unsat,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Expected {
    Admitted,
    Refused,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RefusalClass {
    Nested,
    InterpretedSort,
    ConstantArray,
    Function,
}

impl RefusalClass {
    /// The table spelling of the class.
    pub(super) fn spelling(self) -> &'static str {
        match self {
            Self::Nested => "nested",
            Self::InterpretedSort => "interpreted-sort",
            Self::ConstantArray => "const-array",
            Self::Function => "function-over-arrays",
        }
    }

    fn parse(value: &str) -> Option<Self> {
        match value {
            "nested" => Some(Self::Nested),
            "interpreted-sort" => Some(Self::InterpretedSort),
            "const-array" => Some(Self::ConstantArray),
            "function-over-arrays" => Some(Self::Function),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Counts {
    /// Axiom instances before duplicates are merged; the admission bound is compared with it.
    pub(super) instances_raw: u64,
    pub(super) row: u64,
    pub(super) other: u64,
    pub(super) ext: u64,
    pub(super) defs: u64,
    pub(super) witnesses: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Row {
    pub(super) name: String,
    pub(super) logic: String,
    pub(super) cvc5: SolverStatus,
    pub(super) z3: SolverStatus,
    pub(super) expected: Expected,
    /// Blank when admitted.
    pub(super) class: Option<RefusalClass>,
    /// Blank when refused.
    pub(super) counts: Option<Counts>,
    /// The lift file name in `models/`; blank for unsat rows.
    pub(super) model: Option<String>,
    /// The pinned translation file name in `oracle/`; blank for refused rows.
    pub(super) oracle: Option<String>,
}

#[derive(Debug)]
pub(super) struct Table {
    pub(super) header: Header,
    pub(super) rows: Vec<Row>,
}

impl Table {
    pub(super) fn parse(text: &str) -> Result<Self, TableError> {
        let lines: Vec<&str> = text.lines().collect();
        let mut index = 0;
        let first = lines
            .first()
            .ok_or_else(|| TableError::WrongHeader(String::from("empty table")))?;
        if *first != "# array reference table" {
            return Err(TableError::WrongHeader(String::from("missing title line")));
        }
        index += 1;
        let mut header = Header {
            tool_sha256: String::new(),
            oracle_sha256: BTreeMap::new(),
            cvc5_version: String::new(),
            cvc5_bin_sha256: String::new(),
            cvc5_flags: String::new(),
            z3_version: String::new(),
            z3_bin_sha256: String::new(),
            z3_flags: String::new(),
            rows: 0,
            library: 0,
            hand: 0,
            abstracts: 0,
            models: 0,
            oracle: 0,
        };
        let mut seen: BTreeMap<&'static str, ()> = BTreeMap::new();
        let mut columns: Vec<String> = Vec::new();
        while index < lines.len() && lines[index].starts_with('#') {
            pin_line(&mut header, &mut seen, &mut columns, lines[index])?;
            index += 1;
        }
        for pin in [
            "tool_sha256",
            "cvc5_version",
            "cvc5_bin_sha256",
            "cvc5_flags",
            "z3_version",
            "z3_bin_sha256",
            "z3_flags",
            "rows",
            "abstracts",
            "columns:",
        ] {
            if !seen.contains_key(pin) {
                return Err(TableError::MissingPin(pin));
            }
        }
        if header.oracle_sha256.len() != ORACLE_PINS.len() {
            return Err(TableError::MissingPin("oracle_sha256"));
        }
        if columns.join(" ") != COLUMNS.join(" ") {
            return Err(TableError::WrongColumns(columns.join(" ")));
        }
        let header_line = lines
            .get(index)
            .ok_or_else(|| TableError::WrongHeader(String::from("missing column header")))?;
        index += 1;
        if *header_line != COLUMNS.join("\t") {
            return Err(TableError::WrongHeader(String::from(
                "column header differs from the pin",
            )));
        }
        let mut rows = Vec::new();
        let mut names = BTreeMap::new();
        for line in &lines[index..] {
            if line.trim().is_empty() {
                continue;
            }
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() != COLUMNS.len() {
                let name = fields.first().copied().unwrap_or_default();
                return Err(TableError::MalformedRow {
                    row: String::from(name),
                    columns: fields.len(),
                });
            }
            let row = parse_row(&fields)?;
            if names.insert(row.name.clone(), ()).is_some() {
                return Err(TableError::InconsistentColumns {
                    row: row.name,
                    detail: "duplicate row name",
                });
            }
            rows.push(row);
        }
        if rows.len() != header.rows {
            return Err(TableError::RowCountMismatch {
                header: header.rows,
                actual: rows.len(),
            });
        }
        if header.abstracts != rows.len() {
            return Err(TableError::InconsistentHeader(
                "abstracts differs from rows",
            ));
        }
        let models = rows.iter().filter(|row| row.model.is_some()).count();
        if header.models != models {
            return Err(TableError::InconsistentHeader(
                "models differs from the table",
            ));
        }
        let oracle = rows.iter().filter(|row| row.oracle.is_some()).count();
        if header.oracle != oracle {
            return Err(TableError::InconsistentHeader(
                "oracle differs from the table",
            ));
        }
        if header.library + header.hand != header.rows {
            return Err(TableError::InconsistentHeader(
                "library plus hand differs from rows",
            ));
        }
        Ok(Self { header, rows })
    }
}

/// One pinned `#` line: a known pin key is retained and may appear once; any other
/// comment line is documentation and passes.
fn pin_line(
    header: &mut Header,
    seen: &mut BTreeMap<&'static str, ()>,
    columns: &mut Vec<String>,
    line: &str,
) -> Result<(), TableError> {
    let body = line.trim_start_matches('#').trim();
    let Some((key, value)) = body.split_once(' ') else {
        return Ok(());
    };
    let mut once = |key: &'static str| -> Result<(), TableError> {
        if seen.insert(key, ()).is_some() {
            return Err(TableError::BadPin(key));
        }
        Ok(())
    };
    match key {
        "tool_sha256" => once("tool_sha256").map(|_| {
            header.tool_sha256 = value.to_owned();
        }),
        "oracle_sha256" => {
            let Some((file, hash)) = value.split_once(' ') else {
                return Ok(());
            };
            if ORACLE_PINS.contains(&file)
                && header
                    .oracle_sha256
                    .insert(String::from(file), String::from(hash))
                    .is_some()
            {
                return Err(TableError::BadPin("oracle_sha256"));
            }
            Ok(())
        }
        "cvc5_version" => once("cvc5_version").map(|_| {
            header.cvc5_version = value.to_owned();
        }),
        "cvc5_bin_sha256" => once("cvc5_bin_sha256").map(|_| {
            header.cvc5_bin_sha256 = value.to_owned();
        }),
        "cvc5_flags" => once("cvc5_flags").map(|_| {
            header.cvc5_flags = value.to_owned();
        }),
        "z3_version" => once("z3_version").map(|_| {
            header.z3_version = value.to_owned();
        }),
        "z3_bin_sha256" => once("z3_bin_sha256").map(|_| {
            header.z3_bin_sha256 = value.to_owned();
        }),
        "z3_flags" => once("z3_flags").map(|_| {
            header.z3_flags = value.to_owned();
        }),
        "rows" => {
            let parts: Vec<&str> = value.split_whitespace().collect();
            if parts.len() != 5 || parts[1] != "library" || parts[3] != "hand" {
                return Ok(());
            }
            once("rows").and_then(|()| {
                header.rows = parts[0].parse().map_err(|_| TableError::BadPin("rows"))?;
                header.library = parts[2].parse().map_err(|_| TableError::BadPin("rows"))?;
                header.hand = parts[4].parse().map_err(|_| TableError::BadPin("rows"))?;
                Ok(())
            })
        }
        "abstracts" => {
            let parts: Vec<&str> = value.split_whitespace().collect();
            if parts.len() != 5 || parts[1] != "models" || parts[3] != "oracle" {
                return Ok(());
            }
            once("abstracts").and_then(|()| {
                header.abstracts = parts[0]
                    .parse()
                    .map_err(|_| TableError::BadPin("abstracts"))?;
                header.models = parts[2]
                    .parse()
                    .map_err(|_| TableError::BadPin("abstracts"))?;
                header.oracle = parts[4]
                    .parse()
                    .map_err(|_| TableError::BadPin("abstracts"))?;
                Ok(())
            })
        }
        "columns:" => once("columns:").map(|()| {
            columns.extend(value.split_whitespace().map(String::from));
        }),
        _ => Ok(()),
    }
}

fn parse_row(fields: &[&str]) -> Result<Row, TableError> {
    let name = String::from(fields[0]);
    let unknown = |column: &'static str, value: &str| TableError::UnknownColumnValue {
        row: name.clone(),
        column,
        value: String::from(value),
    };
    if name.is_empty() {
        return Err(unknown("row", ""));
    }
    if !LOGICS.contains(&fields[1]) {
        return Err(unknown("logic", fields[1]));
    }
    let status = |value: &str| match value {
        "sat" => Ok(SolverStatus::Sat),
        "unsat" => Ok(SolverStatus::Unsat),
        other => Err(unknown("cvc5", other)),
    };
    let cvc5 = status(fields[2])?;
    let z3 = status(fields[3])?;
    let expected = match fields[4] {
        "admitted" => Expected::Admitted,
        "refused" => Expected::Refused,
        other => return Err(unknown("expected", other)),
    };
    let (class, counts) = match expected {
        Expected::Admitted => {
            if !fields[5].is_empty() {
                return Err(TableError::InconsistentColumns {
                    row: name,
                    detail: "class is not blank on an admitted row",
                });
            }
            let values = (0..6)
                .map(|offset| -> Result<u64, TableError> {
                    fields[6 + offset]
                        .parse::<u64>()
                        .map_err(|_| unknown(COUNT_COLUMNS[offset], fields[6 + offset]))
                })
                .collect::<Result<Vec<u64>, TableError>>()?;
            let counts = Counts {
                instances_raw: values[0],
                row: values[1],
                other: values[2],
                ext: values[3],
                defs: values[4],
                witnesses: values[5],
            };
            if counts.row + counts.other + counts.ext != counts.instances_raw {
                return Err(TableError::InconsistentColumns {
                    row: name,
                    detail: "the lemma classes do not add to the raw instances",
                });
            }
            (None, Some(counts))
        }
        Expected::Refused => {
            if fields[5].is_empty() {
                return Err(TableError::InconsistentColumns {
                    row: name,
                    detail: "class is blank on a refused row",
                });
            }
            let class =
                RefusalClass::parse(fields[5]).ok_or_else(|| unknown("class", fields[5]))?;
            if fields[6..12].iter().any(|field| !field.is_empty()) {
                return Err(TableError::InconsistentColumns {
                    row: name,
                    detail: "counts are not blank on a refused row",
                });
            }
            (Some(class), None)
        }
    };
    let model = (!fields[12].is_empty()).then(|| String::from(fields[12]));
    let oracle = (!fields[13].is_empty()).then(|| String::from(fields[13]));
    match (cvc5, expected, model.is_some(), oracle.is_some()) {
        (SolverStatus::Unsat, _, true, _) => {
            return Err(TableError::InconsistentColumns {
                row: name,
                detail: "a lifted model on an unsat row",
            });
        }
        (SolverStatus::Sat, Expected::Admitted, false, _) => {
            return Err(TableError::InconsistentColumns {
                row: name,
                detail: "no lifted model on an admitted sat row",
            });
        }
        (SolverStatus::Sat, Expected::Refused, true, _) => {
            return Err(TableError::InconsistentColumns {
                row: name,
                detail: "a lifted model on a refused row",
            });
        }
        (_, Expected::Refused, _, true) => {
            return Err(TableError::InconsistentColumns {
                row: name,
                detail: "an oracle translation on a refused row",
            });
        }
        (_, Expected::Admitted, _, false) => {
            return Err(TableError::InconsistentColumns {
                row: name,
                detail: "no oracle translation on an admitted row",
            });
        }
        _ => {}
    }
    if cvc5 != z3 {
        return Err(TableError::InconsistentColumns {
            row: name,
            detail: "the solver verdicts disagree",
        });
    }
    Ok(Row {
        name,
        logic: String::from(fields[1]),
        cvc5,
        z3,
        expected,
        class,
        counts,
        model,
        oracle,
    })
}

/// The fixture directory the table and its per-row files live in.
pub(super) fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("array")
}

/// A file the table names, or a per-row file, failing to read.
#[derive(Debug)]
pub(super) enum ReaderError {
    /// The file could not be read.
    Io { path: PathBuf, message: String },
    /// The table text itself fails its pins.
    Table(TableError),
    /// A file the table names is absent.
    MissingFile {
        row: String,
        kind: &'static str,
        path: PathBuf,
    },
    /// A form of the abstract script is not an admitted command.
    UnrecognizedCommand { row: String, command: String },
    /// The script is not balanced SMT-LIB text.
    MalformedScript { row: String, detail: String },
    /// The ordinary command route rejected a form of the script.
    CommandRejected { row: String, detail: String },
    /// A declared sort the term context cannot name.
    UnsupportedSort { row: String, sort: String },
    /// Rebuilding a captured term or symbol in the fresh context failed.
    RebuildFailed { row: String, detail: String },
    /// A role-table name is not declared in the abstract problem.
    RoleSymbolUnknown { row: String, name: String },
    /// A role-table line is not the five names.
    MalformedRoleLine {
        row: String,
        line: usize,
        fields: usize,
    },
    /// A const-array row names no store-all constant.
    ConstSymbolAbsent { row: String, array: String },
    /// Two store-all constants carry the array sort.
    ConstSymbolAmbiguous { row: String, array: String },
    /// A lifted-model line is not one of the three kinds with its fields.
    MalformedModelLine {
        row: String,
        line: usize,
        detail: &'static str,
    },
    /// Two defaults for one array sort.
    DuplicateDefault { row: String, sort: String },
    /// A row line for an array constant the model never declared.
    ModelRowUnknownArray { row: String, name: String },
}

/// The abstract problem of one row in a fresh term context: every declared sort and
/// function of the script, and its assertions as context terms.
pub(super) struct Problem {
    pub(super) row: String,
    pub(super) context: Context,
    pub(super) assertions: Vec<Term>,
    /// Display name to declared sort, every sort of the script.
    pub(super) sorts: BTreeMap<String, Sort>,
    /// Display name to declared function, every declaration of the script.
    pub(super) declarations: BTreeMap<String, Declaration>,
}

pub(super) fn load_table() -> Result<Table, ReaderError> {
    let path = fixture_dir().join(TABLE_FILE);
    let text = read_file(&path, "", "the table")?;
    Table::parse(&text).map_err(ReaderError::Table)
}

/// The abstract problem of one row, read from its file.
pub(super) fn abstract_problem(row: &Row) -> Result<Problem, ReaderError> {
    let path = fixture_dir()
        .join("abstract")
        .join(format!("{}.smt2", row.name));
    let text = read_file(&path, &row.name, "the abstract problem")?;
    problem_from_text(&row.name, &text)
}

/// The abstract script through the crate's ordinary command route, from inline text: every
/// form but `check-sat` and `exit` executes, then the query capture is rebuilt in a fresh
/// context. The one reader of an abstract problem.
pub(super) fn problem_from_text(name: &str, text: &str) -> Result<Problem, ReaderError> {
    let mut session = session_from_text(name, text)?;
    let snapshot = session
        .prepare_query(&[], CheckLimits::default())
        .map_err(|error| ReaderError::CommandRejected {
            row: name.to_owned(),
            detail: format!("{error:?}"),
        })?;
    rebuild_problem(name, &snapshot)
}

fn session_from_text(name: &str, text: &str) -> Result<Session, ReaderError> {
    let mut session = Session::new();
    let mut reader = SExprReader::new(format!("{name}.smt2"));
    reader
        .feed(text.as_bytes())
        .map_err(|error| ReaderError::MalformedScript {
            row: name.to_owned(),
            detail: format!("{error:?}"),
        })?;
    reader.finish();
    loop {
        let form = reader
            .next_form()
            .map_err(|error| ReaderError::MalformedScript {
                row: name.to_owned(),
                detail: format!("{error:?}"),
            })?;
        match form {
            ReadOutcome::Item(form) => match form_head(&form).as_deref() {
                // The reader builds the problem; it does not solve it or end the script.
                Some("check-sat") | Some("exit") => {}
                Some(_) => {
                    execute(&mut session, form, CheckLimits::default()).map_err(|error| {
                        ReaderError::CommandRejected {
                            row: name.to_owned(),
                            detail: format!("{error:?}"),
                        }
                    })?;
                }
                None => {
                    return Err(ReaderError::UnrecognizedCommand {
                        row: name.to_owned(),
                        command: String::from("<bare atom>"),
                    })
                }
            },
            ReadOutcome::NeedMore => {
                return Err(ReaderError::MalformedScript {
                    row: name.to_owned(),
                    detail: String::from("incomplete script"),
                })
            }
            ReadOutcome::Eof => break,
        }
    }
    Ok(session)
}

impl Session {
    pub(crate) fn array_reference_session_for_test(
        name: &str,
        text: &str,
        roles_text: &str,
    ) -> Result<Self, String> {
        let mut session = session_from_text(name, text).map_err(|error| format!("{error:?}"))?;
        let snapshot = session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|error| format!("{error:?}"))?;
        let problem = rebuild_problem(name, &snapshot).map_err(|error| format!("{error:?}"))?;
        let parsed =
            parse_roles(&problem, name, None, roles_text).map_err(|error| format!("{error:?}"))?;
        let sort_of = |sort| -> Result<Sort, String> {
            match problem.context.sort_name(sort) {
                Ok(Some(name)) => session
                    .lookup_sort(name)
                    .map_err(|error| format!("{error:?}")),
                Ok(None) if sort == problem.context.bool_sort() => Ok(session.bool_sort()),
                Ok(None) => Err(String::from("an array role names an unnamed sort")),
                Err(error) => Err(format!("{error:?}")),
            }
        };
        let declaration_of = |declaration| -> Result<Declaration, String> {
            let name = problem
                .context
                .declaration(declaration)
                .map_err(|error| format!("{error:?}"))?
                .name;
            session
                .lookup_declaration(name)
                .map_err(|error| format!("{error:?}"))
        };
        let roles = parsed
            .into_iter()
            .map(|role| {
                Ok(ArrayRoles {
                    array: sort_of(role.array)?,
                    index: sort_of(role.index)?,
                    element: sort_of(role.element)?,
                    select: declaration_of(role.select)?,
                    store: declaration_of(role.store)?,
                    constant_array: role.constant_array.map(declaration_of).transpose()?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        session
            .enable_array_roles_for_test(roles)
            .map_err(|error| format!("{error:?}"))?;
        Ok(session)
    }
}

fn form_head(form: &SExpr) -> Option<String> {
    let SExprKind::List(children) = &form.kind else {
        return None;
    };
    let SExprKind::Atom(token) = &children.first()?.kind else {
        return None;
    };
    Some(token.text.clone())
}

/// Rebuilds the captured sorts, declarations and assertion terms in a fresh context.
fn rebuild_problem(name: &str, snapshot: &QuerySnapshot) -> Result<Problem, ReaderError> {
    let mut context = Context::new();
    let bool_sort = context.bool_sort();
    let mut sort_names: BTreeMap<String, Sort> = BTreeMap::new();
    sort_names.insert(String::from("Bool"), bool_sort);
    let mut sort_map: HashMap<Sort, Sort> = HashMap::new();
    for (old, captured) in snapshot.live_sorts() {
        let new = match snapshot.sort_descriptor(old) {
            Some(SortDescriptor::Boolean) => context.bool_sort(),
            Some(SortDescriptor::Uninterpreted(sort)) => {
                context
                    .fresh_sort(sort)
                    .map_err(|error| ReaderError::RebuildFailed {
                        row: name.to_owned(),
                        detail: format!("{error:?}"),
                    })?
            }
            other => {
                return Err(ReaderError::UnsupportedSort {
                    row: name.to_owned(),
                    sort: format!("{other:?}"),
                })
            }
        };
        let label = captured
            .name
            .clone()
            .unwrap_or_else(|| format!("<unnamed sort {}>", sort_names.len()));
        sort_names.insert(label, new);
        sort_map.insert(old, new);
    }
    let sort_of = |sort: Sort| -> Result<Sort, ReaderError> {
        if let Some(&new) = sort_map.get(&sort) {
            return Ok(new);
        }
        match snapshot.sort_descriptor(sort) {
            Some(SortDescriptor::Boolean) => Ok(bool_sort),
            _ => Err(ReaderError::RebuildFailed {
                row: name.to_owned(),
                detail: String::from("a captured sort left the capture"),
            }),
        }
    };
    let mut declaration_names: BTreeMap<String, Declaration> = BTreeMap::new();
    let mut declaration_map: HashMap<Declaration, Declaration> = HashMap::new();
    for (old, captured) in snapshot.live_declarations() {
        let arguments = captured
            .arguments
            .iter()
            .map(|sort| sort_of(*sort))
            .collect::<Result<Vec<Sort>, ReaderError>>()?;
        let result = sort_of(captured.result)?;
        let new = context
            .declare(&captured.name, &arguments, result)
            .map_err(|error| ReaderError::RebuildFailed {
                row: name.to_owned(),
                detail: format!("{error:?}"),
            })?;
        declaration_names.insert(captured.name.clone(), new);
        declaration_map.insert(old, new);
    }
    let mut rebuilt: HashMap<Term, Term> = HashMap::new();
    let assertions = snapshot
        .assertions()
        .iter()
        .map(|assertion| {
            rebuild_term(
                name,
                assertion.term,
                snapshot,
                &mut context,
                &declaration_map,
                &mut rebuilt,
            )
        })
        .collect::<Result<Vec<Term>, ReaderError>>()?;
    Ok(Problem {
        row: name.to_owned(),
        context,
        assertions,
        sorts: sort_names,
        declarations: declaration_names,
    })
}

/// One term at a time, children before parents, through the captured term views.
fn rebuild_term(
    row: &str,
    root: Term,
    snapshot: &QuerySnapshot,
    context: &mut Context,
    declarations: &HashMap<Declaration, Declaration>,
    rebuilt: &mut HashMap<Term, Term>,
) -> Result<Term, ReaderError> {
    let fail = |detail: String| ReaderError::RebuildFailed {
        row: row.to_owned(),
        detail,
    };
    let mut stack: Vec<(Term, Option<Vec<Term>>)> = vec![(root, None)];
    while let Some((term, arguments)) = stack.pop() {
        if rebuilt.contains_key(&term) {
            continue;
        }
        let view = snapshot
            .term(term)
            .ok_or_else(|| fail(String::from("a term left the capture")))?;
        match arguments {
            None => {
                let mut pending = Vec::with_capacity(view.arguments.len());
                for &argument in &view.arguments {
                    pending.push(argument);
                }
                stack.push((term, Some(pending)));
                for &argument in &view.arguments {
                    if !rebuilt.contains_key(&argument) {
                        stack.push((argument, None));
                    }
                }
            }
            Some(pending) => {
                let arguments = pending
                    .iter()
                    .map(|argument| {
                        rebuilt
                            .get(argument)
                            .copied()
                            .ok_or_else(|| fail(String::from("an argument was not rebuilt")))
                    })
                    .collect::<Result<Vec<Term>, ReaderError>>()?;
                let operator = match view.operator {
                    Operator::Apply(declaration) => Operator::Apply(
                        declarations
                            .get(&declaration)
                            .copied()
                            .ok_or_else(|| fail(String::from("a declaration left the capture")))?,
                    ),
                    operator => operator,
                };
                let new_term = context
                    .construct(operator, &arguments)
                    .map_err(|error| fail(format!("{error:?}")))?;
                rebuilt.insert(term, new_term);
            }
        }
    }
    rebuilt
        .get(&root)
        .copied()
        .ok_or_else(|| fail(String::from("the root term was not rebuilt")))
}

/// The role table of one row: one line per array sort, five names looked up in the
/// problem's declared sorts and functions. The abstract builder names a store-all
/// constant `K_<n>`, a nullary declaration of the array sort; that symbol is the
/// `constant_array` of the role whose array sort it carries.
pub(super) fn roles_for(
    problem: &Problem,
    row: &Row,
    text: &str,
) -> Result<Vec<ArrayRoles>, ReaderError> {
    parse_roles(problem, &row.name, row.class, text)
}

/// The role lines of one problem, from text: five or six names per array sort, the sixth
/// an explicit `constant_array` declaration (`none` for no constructor) where present.
pub(super) fn parse_roles(
    problem: &Problem,
    row_name: &str,
    class: Option<RefusalClass>,
    text: &str,
) -> Result<Vec<ArrayRoles>, ReaderError> {
    let mut roles = Vec::new();
    for (number, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 5 && fields.len() != 6 {
            return Err(ReaderError::MalformedRoleLine {
                row: row_name.to_owned(),
                line: number + 1,
                fields: fields.len(),
            });
        }
        let sort_of = |name: &str| -> Result<Sort, ReaderError> {
            problem
                .sorts
                .get(name)
                .copied()
                .ok_or_else(|| ReaderError::RoleSymbolUnknown {
                    row: row_name.to_owned(),
                    name: String::from(name),
                })
        };
        let declaration_of =
            |name: &str| -> Result<Declaration, ReaderError> {
                problem.declarations.get(name).copied().ok_or_else(|| {
                    ReaderError::RoleSymbolUnknown {
                        row: row_name.to_owned(),
                        name: String::from(name),
                    }
                })
            };
        let array = sort_of(fields[0])?;
        let index = sort_of(fields[1])?;
        let element = sort_of(fields[2])?;
        let select = declaration_of(fields[3])?;
        let store = declaration_of(fields[4])?;
        let constant_array = match fields.get(5).copied() {
            None => constant_symbol(problem, row_name, class, array)?,
            Some("none") => None,
            Some(name) => Some(declaration_of(name)?),
        };
        roles.push(ArrayRoles {
            array,
            index,
            element,
            select,
            store,
            constant_array,
        });
    }
    Ok(roles)
}

fn constant_symbol(
    problem: &Problem,
    row_name: &str,
    class: Option<RefusalClass>,
    array: Sort,
) -> Result<Option<Declaration>, ReaderError> {
    let mut found = None;
    for (name, &declaration) in &problem.declarations {
        if !name.starts_with("K_") {
            continue;
        }
        let view = problem.context.declaration(declaration).map_err(|error| {
            ReaderError::RebuildFailed {
                row: row_name.to_owned(),
                detail: format!("{error:?}"),
            }
        })?;
        if view.arguments.is_empty() && view.result == array {
            if found.is_some() {
                return Err(ReaderError::ConstSymbolAmbiguous {
                    row: row_name.to_owned(),
                    array: array_name(problem, array),
                });
            }
            found = Some(declaration);
        }
    }
    if found.is_none() && class == Some(RefusalClass::ConstantArray) {
        return Err(ReaderError::ConstSymbolAbsent {
            row: row_name.to_owned(),
            array: array_name(problem, array),
        });
    }
    Ok(found)
}

fn array_name(problem: &Problem, array: Sort) -> String {
    problem
        .sorts
        .iter()
        .find(|(_, sort)| **sort == array)
        .map(|(name, _)| name.clone())
        .unwrap_or_default()
}

/// Plain data of one lifted model: every constant's value and sort name, the rows of
/// every array-sorted constant in file order, and one default per array sort.
#[derive(Clone)]
pub(super) struct LiftedModel {
    /// Constant name to its value and sort name.
    pub(super) constants: BTreeMap<String, (String, String)>,
    /// Array constant name to its (index value, element value) rows.
    pub(super) rows: BTreeMap<String, Vec<(String, String)>>,
    /// Array sort name to its default element value.
    pub(super) defaults: BTreeMap<String, String>,
}

pub(super) fn lifted_model(row: &Row, text: &str) -> Result<LiftedModel, ReaderError> {
    let mut model = LiftedModel {
        constants: BTreeMap::new(),
        rows: BTreeMap::new(),
        defaults: BTreeMap::new(),
    };
    for (number, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let bad = || ReaderError::MalformedModelLine {
            row: row.name.clone(),
            line: number + 1,
            detail: "an unknown line kind or a wrong field count",
        };
        match (fields.first().copied(), fields.len()) {
            (Some("const"), 4) => {
                if fields[1..].iter().any(|field| field.is_empty()) {
                    return Err(ReaderError::MalformedModelLine {
                        row: row.name.clone(),
                        line: number + 1,
                        detail: "a blank field",
                    });
                }
                if model
                    .constants
                    .insert(
                        String::from(fields[1]),
                        (String::from(fields[2]), String::from(fields[3])),
                    )
                    .is_some()
                {
                    return Err(ReaderError::MalformedModelLine {
                        row: row.name.clone(),
                        line: number + 1,
                        detail: "a duplicate constant",
                    });
                }
            }
            (Some("row"), 4) => {
                if fields[2].is_empty() || fields[3].is_empty() {
                    return Err(ReaderError::MalformedModelLine {
                        row: row.name.clone(),
                        line: number + 1,
                        detail: "a blank field",
                    });
                }
                if !model.constants.contains_key(fields[1]) {
                    return Err(ReaderError::ModelRowUnknownArray {
                        row: row.name.clone(),
                        name: String::from(fields[1]),
                    });
                }
                model
                    .rows
                    .entry(String::from(fields[1]))
                    .or_default()
                    .push((String::from(fields[2]), String::from(fields[3])));
            }
            (Some("default"), 3) => {
                if fields[1].is_empty() || fields[2].is_empty() {
                    return Err(ReaderError::MalformedModelLine {
                        row: row.name.clone(),
                        line: number + 1,
                        detail: "a blank field",
                    });
                }
                if model
                    .defaults
                    .insert(String::from(fields[1]), String::from(fields[2]))
                    .is_some()
                {
                    return Err(ReaderError::DuplicateDefault {
                        row: row.name.clone(),
                        sort: String::from(fields[1]),
                    });
                }
            }
            _ => return Err(bad()),
        }
    }
    Ok(model)
}

/// Every file of one row: the abstract problem, its roles, the lift when the table names
/// one, and the pinned oracle translation when the table names one.
pub(super) struct LoadedRow {
    pub(super) row: Row,
    pub(super) problem: Problem,
    pub(super) roles: Vec<ArrayRoles>,
    pub(super) model: Option<LiftedModel>,
    pub(super) oracle: Option<PathBuf>,
}

pub(super) fn load_row(row: &Row) -> Result<LoadedRow, ReaderError> {
    let problem = abstract_problem(row)?;
    let roles_path = fixture_dir()
        .join("abstract")
        .join(format!("{}.roles", row.name));
    let roles_text = read_file(&roles_path, &row.name, "the role table")?;
    let roles = roles_for(&problem, row, &roles_text)?;
    let model = match row.model.as_ref() {
        Some(name) => {
            let path = fixture_dir().join("models").join(name);
            let text = read_file(&path, &row.name, "the lifted model")?;
            Some(lifted_model(row, &text)?)
        }
        None => None,
    };
    let oracle = row
        .oracle
        .as_ref()
        .map(|name| fixture_dir().join("oracle").join(name))
        .map(|path| {
            if path.is_file() {
                Ok(path)
            } else {
                Err(ReaderError::MissingFile {
                    row: row.name.clone(),
                    kind: "the oracle translation",
                    path,
                })
            }
        })
        .transpose()?;
    Ok(LoadedRow {
        row: row.clone(),
        problem,
        roles,
        model,
        oracle,
    })
}

fn read_file(path: &Path, row: &str, kind: &'static str) -> Result<String, ReaderError> {
    match std::fs::read_to_string(path) {
        Ok(text) => Ok(text),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            Err(ReaderError::MissingFile {
                row: row.to_owned(),
                kind,
                path: path.to_owned(),
            })
        }
        Err(error) => Err(ReaderError::Io {
            path: path.to_owned(),
            message: error.to_string(),
        }),
    }
}
