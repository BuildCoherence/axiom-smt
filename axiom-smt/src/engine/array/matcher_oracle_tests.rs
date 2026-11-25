//! The independent instance matcher over the reference table's pinned oracle translations:
//! every admitted row's translation is accepted inside a node budget linear in the
//! translation's term count, with the oracle's instance counts by class.

use crate::certify::array_instances::{
    match_array_instances, ArrayRole, InstanceBudget, RoleTable, Verdict,
};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::Operator;

use super::reference_table::{self as table, Expected, Problem, Row};

/// Nodes the matcher may read per live term of the translation's context. Each added
/// assertion's shape match reads a bounded number of nodes and the witness audit visits each
/// shared term once, so a constant factor of the shared size bounds the whole run.
const NODES_PER_TERM: u64 = 8;

/// The oracle names the k-th array sort of the role table `__Ary<k>`; every other role name
/// is the original's.
fn oracle_roles(row: &Row, translation: &Problem) -> RoleTable {
    let path = table::fixture_dir()
        .join("abstract")
        .join(format!("{}.roles", row.name));
    let text = std::fs::read_to_string(path).unwrap();
    let sort = |name: &str| translation.sorts[name];
    let declaration = |name: &str| translation.declarations[name];
    RoleTable::new(
        text.lines()
            .filter(|line| !line.trim().is_empty())
            .enumerate()
            .map(|(position, line)| {
                let fields = line.split('\t').collect::<Vec<_>>();
                ArrayRole {
                    array_sort: sort(&format!("__Ary{position}")),
                    index_sort: sort(fields[1]),
                    element_sort: sort(fields[2]),
                    select: declaration(fields[3]),
                    store: declaration(fields[4]),
                }
            })
            .collect(),
    )
}

/// The translation's original part: the abstract problem's assertions, then one definition
/// `(= __L<k> term)` per let-bound name the oracle expanded into a fresh constant. Every
/// later assertion is an added instance.
fn original_count(row: &Row, translation: &Problem, abstract_assertions: usize) -> usize {
    let definitions = row.counts.expect("admitted rows carry counts").defs as usize;
    let count = abstract_assertions + definitions;
    for &assertion in &translation.assertions[abstract_assertions..count] {
        let view = translation.context.term(assertion).unwrap();
        assert_eq!(view.operator, Operator::Equal, "{}: a definition", row.name);
        let Operator::Apply(constant) =
            translation.context.term(view.argument(0)).unwrap().operator
        else {
            panic!("{}: a definition names a constant", row.name);
        };
        let name = translation.context.declaration(constant).unwrap().name;
        assert!(
            name.starts_with("__L"),
            "{}: a definition names a fresh constant, not {name}",
            row.name
        );
    }
    count
}

#[test]
fn every_oracle_translation_is_accepted_with_the_oracles_counts() {
    let reference = table::load_table().expect("the reference table reads");
    let mut accepted = 0;
    let mut definitions = 0;
    for row in reference
        .rows
        .iter()
        .filter(|row| row.expected == Expected::Admitted)
    {
        let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{error:?}"));
        let path = loaded.oracle.expect("admitted rows carry a translation");
        let text = std::fs::read_to_string(path).unwrap();
        let translation = table::problem_from_text(&row.name, &text)
            .unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
        let originals = original_count(row, &translation, loaded.problem.assertions.len());
        let counts = row.counts.expect("admitted rows carry counts");
        definitions += counts.defs;
        assert_eq!(
            (translation.assertions.len() - originals) as u64,
            counts.instances_raw,
            "{}: one added assertion per oracle instance",
            row.name
        );
        let terms = translation.context.storage_stats().live_terms as u64;
        let verdict = match_array_instances(
            &translation.context,
            &translation.assertions[..originals],
            &[],
            &translation.assertions,
            &oracle_roles(row, &translation),
            InstanceBudget {
                nodes: NODES_PER_TERM * terms,
            },
            &CheckControl::new(&CheckLimits::default()),
        );
        let Verdict::Accepted(matched) = verdict else {
            panic!(
                "{}: the oracle translation is not accepted: {verdict:?}",
                row.name
            );
        };
        assert_eq!(
            (
                matched.same_index as u64,
                matched.other_index as u64,
                matched.extensionality as u64
            ),
            (counts.row, counts.other, counts.ext),
            "{}: the instance counts by class",
            row.name
        );
        accepted += 1;
    }
    assert_eq!(accepted, 33, "the admitted rows");
    assert_eq!(definitions, 14, "the definition constants of the table");
}
