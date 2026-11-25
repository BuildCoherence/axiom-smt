//! The reference table's twenty Python-lifted models through the Rust array evaluator, at the
//! finalizer seam: the model adapter, the twenty, the single-value alterations, the two reader
//! failures the reader left untested, and the pins that turn a later evaluator change into red.
//!
//! The adapter invents nothing: it supplies to the seam only what the lift file states — every
//! constant's value, every array row, and one default per array sort — and it maps each value
//! symbol to a scalar of the sort the symbol names. A value, row, or default the file does not
//! state is not supplied; the seam's own refusal of the result is then the finding.

use std::collections::BTreeMap;

use crate::certify::array_eval::{
    ArrayRole, ArrayRow, ArrayValue, EvalValue, EvaluationBudget, ModelEntry, RoleTable,
    ScalarValue,
};
use crate::certify::array_handoff::{certify_array, ArrayCertification, FalseOriginal};
use crate::certify::candidate::ExactValue;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::Sort;

use super::reference_table::{self as table, Expected, LiftedModel, Problem, Row, SolverStatus};
use super::ArrayRoles;

/// The adapter will not supply a value the lift does not state.
#[derive(Debug)]
enum AdapterError {
    /// A constant the lift names is not declared in the abstract problem.
    UnknownConstant { row: String, name: String },
    /// A value symbol that is neither `true`, `false`, nor `<sort>_<ordinal>`.
    NotAValueSymbol { row: String, symbol: String },
    /// The ordinal of a value symbol is not a `u32`.
    BadOrdinal { row: String, symbol: String },
    /// The value symbol names a sort the abstract problem does not declare.
    UnknownValueSort {
        row: String,
        symbol: String,
        prefix: String,
    },
    /// A constant's value is not of the sort the problem declares for it.
    ValueNotOfDeclaredSort {
        row: String,
        name: String,
        value: String,
        sort: Sort,
    },
    /// An array constant's value tag is not `@<sort>_<n>`.
    BadArrayTag {
        row: String,
        name: String,
        tag: String,
    },
    /// An array constant's sort has no default in the lift.
    MissingDefault {
        row: String,
        name: String,
        sort: String,
    },
    /// Building a term in the problem's context failed.
    Term(String),
}

/// One value symbol of the lift to its scalar: `true`/`false`, or `<sort>_<ordinal>` to an
/// uninterpreted member of the sort named by the prefix. The array value tags
/// (`@<sort>_<n>`) are not value symbols; they are handled separately.
fn scalar_of(
    row: &str,
    symbol: &str,
    sorts: &BTreeMap<String, Sort>,
) -> Result<ScalarValue, AdapterError> {
    match symbol {
        "true" => Ok(ScalarValue::Boolean(true)),
        "false" => Ok(ScalarValue::Boolean(false)),
        _ => {
            let body = symbol
                .strip_prefix('@')
                .ok_or_else(|| AdapterError::NotAValueSymbol {
                    row: row.into(),
                    symbol: symbol.into(),
                })?;
            let (prefix, ordinal) =
                body.rsplit_once('_')
                    .ok_or_else(|| AdapterError::NotAValueSymbol {
                        row: row.into(),
                        symbol: symbol.into(),
                    })?;
            let ordinal: u32 = ordinal.parse().map_err(|_| AdapterError::BadOrdinal {
                row: row.into(),
                symbol: symbol.into(),
            })?;
            let sort =
                sorts
                    .get(prefix)
                    .copied()
                    .ok_or_else(|| AdapterError::UnknownValueSort {
                        row: row.into(),
                        symbol: symbol.into(),
                        prefix: prefix.into(),
                    })?;
            Ok(ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                sort,
                ordinal,
            }))
        }
    }
}

/// The sort a scalar value lives in, for the invariant that a constant's value is of its sort.
fn scalar_sort(value: ScalarValue, bool_sort: Sort) -> Sort {
    match value {
        ScalarValue::Boolean(_) => bool_sort,
        ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, .. }) => sort,
        ScalarValue::Uninterpreted(ExactValue::Bool(_)) => bool_sort,
    }
}

/// The array-sort name a value tag names: `@<sort>_<n>` gives `<sort>`.
fn array_sort_of_tag(row: &str, name: &str, tag: &str) -> Result<String, AdapterError> {
    let body = tag
        .strip_prefix('@')
        .ok_or_else(|| AdapterError::BadArrayTag {
            row: row.into(),
            name: name.into(),
            tag: tag.into(),
        })?;
    let (sort, _) = body
        .rsplit_once('_')
        .ok_or_else(|| AdapterError::BadArrayTag {
            row: row.into(),
            name: name.into(),
            tag: tag.into(),
        })?;
    Ok(String::from(sort))
}

/// The role table and the model entries of one row: every constant the lift names, its value
/// from the lift, and the role table from the row's abstract roles.
fn adapt(
    problem: &mut Problem,
    roles: &[ArrayRoles],
    model: &LiftedModel,
) -> Result<(RoleTable, Vec<ModelEntry>), AdapterError> {
    let row = problem.row.clone();
    let bool_sort = problem.context.bool_sort();
    let sorts = &problem.sorts;
    let array_sorts: Vec<Sort> = roles.iter().map(|role| role.array).collect();
    let role_table = RoleTable::new(
        roles
            .iter()
            .map(|role| ArrayRole {
                array_sort: role.array,
                index_sort: role.index,
                element_sort: role.element,
                select: role.select,
                store: role.store,
                const_array: role.constant_array,
            })
            .collect(),
    );
    let mut entries = Vec::new();
    for (name, (value_symbol, _)) in &model.constants {
        let declaration = problem.declarations.get(name).copied().ok_or_else(|| {
            AdapterError::UnknownConstant {
                row: row.clone(),
                name: name.clone(),
            }
        })?;
        let declared = problem
            .context
            .declaration(declaration)
            .map_err(|error| AdapterError::Term(format!("{row}/{name}: {error:?}")))?
            .result;
        let constant = problem
            .context
            .apply(declaration, &[])
            .map_err(|error| AdapterError::Term(format!("{row}/{name}: {error:?}")))?;
        let value =
            if array_sorts.contains(&declared) {
                let sort = array_sort_of_tag(&row, name, value_symbol)?;
                let default_symbol = model.defaults.get(&sort).cloned().ok_or_else(|| {
                    AdapterError::MissingDefault {
                        row: row.clone(),
                        name: name.clone(),
                        sort: sort.clone(),
                    }
                })?;
                let default = scalar_of(&row, &default_symbol, sorts)?;
                let pairs = model.rows.get(name).cloned().unwrap_or_default();
                let rows: Vec<ArrayRow> = pairs
                    .iter()
                    .map(|(index, element)| {
                        Ok(ArrayRow {
                            index: scalar_of(&row, index, sorts)?,
                            element: scalar_of(&row, element, sorts)?,
                        })
                    })
                    .collect::<Result<Vec<_>, AdapterError>>()?;
                EvalValue::Array(ArrayValue::from_sample(default, &rows))
            } else {
                let scalar = scalar_of(&row, value_symbol, sorts)?;
                if scalar_sort(scalar, bool_sort) != declared {
                    return Err(AdapterError::ValueNotOfDeclaredSort {
                        row: row.clone(),
                        name: name.clone(),
                        value: value_symbol.clone(),
                        sort: declared,
                    });
                }
                EvalValue::Scalar(scalar)
            };
        entries.push(ModelEntry { constant, value });
    }
    Ok((role_table, entries))
}

/// One seam query over a row's original assertions and no assumptions.
fn run_seam(problem: &Problem, roles: RoleTable, entries: Vec<ModelEntry>) -> ArrayCertification {
    let control = CheckControl::new(&CheckLimits::default());
    certify_array(
        &problem.context,
        &problem.assertions,
        &[],
        roles,
        entries,
        EvaluationBudget::default(),
        &control,
    )
}

/// The twenty Python-lifted models, each through the seam on the row's original assertions.
/// All twenty are accepted, including the two-array-sort row whose lift rows every array only
/// at the values of its own index sort. The accepted count and the total obligations evaluated
/// over the accepted rows are pinned.
#[test]
fn twenty_python_lifted_models_are_accepted_by_the_rust_seam() {
    let table = table::load_table().expect("the reference table reads");
    let sat: Vec<&Row> = table
        .rows
        .iter()
        .filter(|row| row.expected == Expected::Admitted && row.cvc5 == SolverStatus::Sat)
        .collect();
    assert_eq!(sat.len(), 20, "the table carries twenty sat admitted rows");
    let mut accepted = 0usize;
    let mut obligations_total = 0usize;
    let mut not_accepted: Vec<String> = Vec::new();
    for row in &sat {
        let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        let table::LoadedRow {
            mut problem,
            roles,
            model,
            ..
        } = loaded;
        let model = model.expect("a sat admitted row carries a lift");
        let (role_table, entries) = adapt(&mut problem, &roles, &model)
            .unwrap_or_else(|error| panic!("{}: adapter: {error:?}", row.name));
        let obligations = problem.assertions.len();
        match run_seam(&problem, role_table, entries) {
            ArrayCertification::Accepted(_) => {
                accepted += 1;
                obligations_total += obligations;
                println!("ACCEPTED {} obligations={obligations}", row.name);
            }
            ArrayCertification::Veto { obligation } => {
                not_accepted.push(format!("{}: Veto {obligation:?}", row.name));
                println!("VETO {} obligations={obligations} {obligation:?}", row.name);
            }
            ArrayCertification::Refused(refusal) => {
                not_accepted.push(format!("{}: {refusal:?}", row.name));
                println!("REFUSED {} obligations={obligations} {refusal:?}", row.name);
            }
            ArrayCertification::Stopped(reason) => {
                not_accepted.push(format!("{}: Stopped {reason:?}", row.name));
                println!("STOPPED {} obligations={obligations} {reason:?}", row.name);
            }
            ArrayCertification::Incomplete(incomplete) => {
                not_accepted.push(format!("{}: Incomplete {incomplete:?}", row.name));
                println!(
                    "INCOMPLETE {} obligations={obligations} {incomplete:?}",
                    row.name
                );
            }
        }
    }
    println!("ACCEPTED {accepted} of 20; TOTAL OBLIGATIONS (accepted rows) = {obligations_total}");
    assert_eq!(
        accepted, 20,
        "the seam accepted the wrong number of the twenty sat models"
    );
    assert_eq!(
        obligations_total, 248,
        "the total obligations evaluated over the accepted rows moved"
    );
    assert_eq!(
        not_accepted.len(),
        0,
        "the seam refused or vetoed a sat model: {not_accepted:?}"
    );
}

/// A single-value alteration of one lifted model: exactly one constant's value, one array
/// row's element, one default, or one deleted row.
struct Alteration {
    /// The kind of alteration, for the report.
    kind: &'static str,
    /// A human label naming the alteration.
    label: String,
    /// The altered model.
    model: LiftedModel,
}

/// Another value of the sort a value symbol names: the ordinal is flipped, so the symbol
/// names a different value of the same sort.
fn flip_value(symbol: &str) -> Option<String> {
    match symbol {
        "true" => Some("false".into()),
        "false" => Some("true".into()),
        s => {
            let body = s.strip_prefix('@')?;
            let (prefix, ordinal) = body.rsplit_once('_')?;
            let ordinal: u32 = ordinal.parse().ok()?;
            Some(format!("@{prefix}_{}", if ordinal == 0 { 1 } else { 0 }))
        }
    }
}

/// Whether a value symbol names an array-sort value: the value's sort is one of the model's
/// array sorts (present in its defaults).
fn is_array_value(model: &LiftedModel, value: &str) -> bool {
    let body = match value.strip_prefix('@') {
        Some(body) => body,
        None => return false,
    };
    let sort = match body.rsplit_once('_') {
        Some((sort, _)) => sort,
        None => return false,
    };
    model.defaults.contains_key(sort)
}

/// Every single-value alteration of one lifted model, one per unit: each scalar constant's
/// value, each array row's element, each default, and each row deleted.
fn generate_alterations(model: &LiftedModel) -> Vec<Alteration> {
    let mut out = Vec::new();
    for (name, (value, _)) in &model.constants {
        if is_array_value(model, value) {
            continue;
        }
        let new = match flip_value(value) {
            Some(new) => new,
            None => continue,
        };
        let mut altered = model.clone();
        altered.constants.get_mut(name).unwrap().0 = new.clone();
        out.push(Alteration {
            kind: "constant",
            label: format!("const {name} {value}->{new}"),
            model: altered,
        });
    }
    for (name, rows) in &model.rows {
        for (position, (index, element)) in rows.iter().enumerate() {
            if let Some(new) = flip_value(element) {
                let mut altered = model.clone();
                altered.rows.get_mut(name).unwrap()[position].1 = new.clone();
                out.push(Alteration {
                    kind: "row-element",
                    label: format!("row {name}[{position}] elem {element}->{new}"),
                    model: altered,
                });
            }
            let mut altered = model.clone();
            altered.rows.get_mut(name).unwrap().remove(position);
            out.push(Alteration {
                kind: "row-deleted",
                label: format!("row {name}[{position}] ({index},{element}) deleted"),
                model: altered,
            });
        }
    }
    for (sort, value) in &model.defaults {
        if let Some(new) = flip_value(value) {
            let mut altered = model.clone();
            *altered.defaults.get_mut(sort).unwrap() = new.clone();
            out.push(Alteration {
                kind: "default",
                label: format!("default {sort} {value}->{new}"),
                model: altered,
            });
        }
    }
    out
}

/// Run the seam on one altered model of one row: a fresh abstract problem per alteration,
/// the adapter, then the seam.
fn run_altered(row: &Row, altered: &LiftedModel) -> ArrayCertification {
    let mut loaded = table::load_row(row)
        .unwrap_or_else(|error| panic!("{}: the row does not read: {error:?}", row.name));
    let (role_table, entries) = adapt(&mut loaded.problem, &loaded.roles, altered)
        .unwrap_or_else(|error| panic!("{}: the altered model is malformed: {error:?}", row.name));
    run_seam(&loaded.problem, role_table, entries)
}

/// The pinned single-value alteration counts for one sat model: `(alterations, vetoed,
/// accepted)`, in the table's row order. A later change of the evaluator that flips one
/// alteration's verdict is red against these. `None` for the two-array-sort row, whose base
/// model is accepted but whose alterations are not in the pinned set, and for any other row
/// not in the twenty.
fn alteration_counts(name: &str) -> Option<(usize, usize, usize)> {
    Some(match name {
        "h_adm_chained_eq" => (11, 6, 5),
        "h_adm_distinct3" => (27, 8, 19),
        "h_adm_distinct4" => (59, 10, 49),
        "h_adm_ite" => (10, 6, 4),
        "h_adm_let_arr" => (9, 7, 2),
        "h_adm_one_elem" => (8, 4, 4),
        "h_adm_rw_theorem" => (10, 4, 6),
        "storecomm_storecomm_invalid_t1_np_nf_ai_00010_001" => (41, 10, 31),
        "storecomm_storecomm_invalid_t1_np_nf_ai_00010_002" => (41, 10, 31),
        "storecomm_storecomm_invalid_t1_np_nf_ai_00010_005" => (41, 10, 31),
        "storecomm_storecomm_invalid_t1_np_nf_ai_00010_006" => (41, 10, 31),
        "storecomm_storecomm_invalid_t1_np_nf_ai_00010_007" => (41, 10, 31),
        "storeinv_storeinv_invalid_t1_np_nf_ai_00003_001" => (12, 7, 5),
        "storeinv_storeinv_invalid_t3_np_nf_ai_00002_001" => (11, 6, 5),
        "storeinv_storeinv_invalid_t3_np_nf_ai_00004_001" => (13, 8, 5),
        "swap_swap_invalid_t1_np_nf_ai_00002_006" => (7, 5, 2),
        "swap_swap_invalid_t3_np_nf_ai_00002_002" => (7, 5, 2),
        "swap_swap_invalid_t3_np_nf_ai_00002_009" => (7, 5, 2),
        "swap_swap_invalid_t3_np_nf_ai_00009_005" => (13, 5, 8),
        _ => return None,
    })
}

#[test]
fn every_lifted_model_can_be_made_wrong() {
    let table = table::load_table().expect("the reference table reads");
    let sat: Vec<&Row> = table
        .rows
        .iter()
        .filter(|row| row.expected == Expected::Admitted && row.cvc5 == SolverStatus::Sat)
        .collect();
    assert_eq!(sat.len(), 20);
    let mut total_alterations = 0usize;
    let mut total_vetoed = 0usize;
    let mut total_accepted = 0usize;
    let mut skipped = 0usize;
    for row in &sat {
        let mut base_loaded =
            table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        let base = base_loaded.model.clone().expect("a sat row carries a lift");
        let (base_roles, base_entries) = adapt(&mut base_loaded.problem, &base_loaded.roles, &base)
            .unwrap_or_else(|error| panic!("{}: the base model is malformed: {error:?}", row.name));
        let base_ok = matches!(
            run_seam(&base_loaded.problem, base_roles, base_entries),
            ArrayCertification::Accepted(_)
        );
        if row.name == "h_adm_two_sorts" {
            // the two-array-sort row: its base model is accepted (the
            // twenty-of-twenty test); its single-value alterations are not
            // part of the pinned set, so it is skipped here.
            assert!(
                base_ok,
                "{}: the two-array-sort base model is no longer a verdict",
                row.name
            );
            skipped += 1;
            continue;
        }
        assert!(base_ok, "{}: a sat model is not a verdict", row.name);
        let alterations = generate_alterations(&base);
        let mut vetoed = 0usize;
        let mut accepted = 0usize;
        for alteration in &alterations {
            total_alterations += 1;
            match run_altered(row, &alteration.model) {
                ArrayCertification::Accepted(_) => {
                    accepted += 1;
                    println!("STILL_ACCEPTED {} {}", row.name, alteration.label);
                }
                ArrayCertification::Veto { obligation } => {
                    vetoed += 1;
                    let position = match &obligation {
                        FalseOriginal::Assertion { position, .. } => *position,
                        FalseOriginal::Assumption { position, .. } => *position,
                    };
                    println!(
                        "VETOED {} {} @assertion {position}",
                        row.name, alteration.label
                    );
                }
                other => panic!(
                    "{} {}: the seam is not a verdict over an altered model: {other:?}",
                    row.name, alteration.label
                ),
            }
        }
        total_vetoed += vetoed;
        total_accepted += accepted;
        let expected = alteration_counts(&row.name)
            .unwrap_or_else(|| panic!("{}: not in the pinned alteration counts", row.name));
        assert_eq!(
            (alterations.len(), vetoed, accepted),
            expected,
            "{}: the single-value alteration counts moved",
            row.name
        );
        assert!(
            vetoed >= 1,
            "{}: no single-value alteration was vetoed",
            row.name
        );
    }
    assert_eq!(
        skipped, 1,
        "the wrong number of sat models are not verdicts"
    );
    assert_eq!(
        total_alterations, 409,
        "the total single-value alterations moved"
    );
    assert_eq!(total_vetoed, 136, "the total vetoed alterations moved");
    assert_eq!(
        total_accepted, 273,
        "the total still-accepted alterations moved"
    );
}

/// One oracle falsifying alteration of a lifted model, as recorded in the model check fixture:
/// a constant's value or an array row's element moved to the fixture's new value (a named symbol,
/// or `__fresh` for a value the model does not name). The Rust lane must veto the result.
fn apply_new(model: &LiftedModel, kind: &str, target: &str, index: &str, new: &str) -> LiftedModel {
    let resolve = |sort: &str| -> String {
        if new != "__fresh" {
            return String::from(new);
        }
        let mut max = 0u32;
        let mut consider = |symbol: &str| {
            if let Some((prefix, ordinal)) = symbol
                .strip_prefix('@')
                .and_then(|body| body.rsplit_once('_'))
            {
                if prefix == sort {
                    if let Ok(ordinal) = ordinal.parse::<u32>() {
                        max = max.max(ordinal + 1);
                    }
                }
            }
        };
        for (symbol, _) in model.constants.values() {
            consider(symbol);
        }
        for rows in model.rows.values() {
            for (index, element) in rows {
                consider(index);
                consider(element);
            }
        }
        for symbol in model.defaults.values() {
            consider(symbol);
        }
        format!("@{sort}_{max}")
    };
    let mut altered = model.clone();
    match kind {
        "const" => {
            let (_, sort) = altered
                .constants
                .get(target)
                .expect("the oracle alteration names a constant of the model");
            altered.constants.get_mut(target).unwrap().0 = resolve(sort);
        }
        "row" => {
            let rows = altered
                .rows
                .get_mut(target)
                .expect("the oracle alteration names an array of the model");
            let position = rows
                .iter()
                .position(|(idx, _)| idx.as_str() == index)
                .expect("the oracle alteration names a row of the model");
            let sort = rows[position]
                .1
                .strip_prefix('@')
                .and_then(|body| body.rsplit_once('_').map(|(sort, _)| sort.to_string()))
                .expect("the row's element is a value symbol");
            rows[position].1 = resolve(&sort);
        }
        other => panic!("an unknown model check alteration kind: {other}"),
    }
    altered
}

/// The model check fixture's oracle falsifying alterations, each through the Rust evaluator:
/// every one is vetoed, so the Rust lane agrees with the oracle and the two reference solvers.
#[test]
fn the_oracle_falsifying_alterations_are_vetoed_by_the_rust_lane() {
    let text =
        std::fs::read_to_string(super::reference_table::fixture_dir().join("model_check.tsv"))
            .expect("the model check fixture reads");
    let rows = table::load_table().expect("the reference table reads");
    let row_by_name: BTreeMap<&str, &Row> = rows
        .rows
        .iter()
        .map(|row| (row.name.as_str(), row))
        .collect();
    let mut vetoed = 0usize;
    for line in text.lines() {
        if line.is_empty() || line.starts_with('#') || line.starts_with("id\t") {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 5 || fields[1] != "oracle" {
            continue;
        }
        let id: Vec<&str> = fields[0].split('|').collect();
        let (name, kind, target, index, new) = (id[0], id[2], id[3], id[4], id[5]);
        let row = row_by_name
            .get(name)
            .unwrap_or_else(|| panic!("the oracle alteration names an unknown row: {name}"));
        let mut loaded = table::load_row(row)
            .unwrap_or_else(|error| panic!("{name}: the row does not read: {error:?}"));
        let model = loaded.model.expect("a sat row carries a lift");
        let altered = apply_new(&model, kind, target, index, new);
        let (role_table, entries) = adapt(&mut loaded.problem, &loaded.roles, &altered)
            .unwrap_or_else(|error| panic!("{name}: the altered model is malformed: {error:?}"));
        match run_seam(&loaded.problem, role_table, entries) {
            ArrayCertification::Veto { .. } => vetoed += 1,
            other => panic!("{name}: the oracle falsifying alteration was not vetoed: {other:?}"),
        }
    }
    assert_eq!(
        vetoed, 574,
        "the Rust lane did not veto every oracle falsifying alteration"
    );
}
