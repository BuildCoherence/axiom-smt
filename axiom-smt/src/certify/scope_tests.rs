use super::*;
use crate::query::CheckLimits;
use crate::session::Session;

fn snapshot(members: usize) -> QuerySnapshot {
    let mut session = Session::new();
    let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
    for _ in 0..members {
        session.push(1).unwrap();
        session.assert(truth, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    session.pop(members).unwrap();
    snapshot
}

fn checker(snapshot: &QuerySnapshot) -> CertificateChecker<'_> {
    let builder = super::super::CertificateBuilder::new(snapshot).unwrap();
    CertificateChecker::new_lemma(snapshot, builder.binding().clone()).unwrap()
}

fn assert_matrix_agreement(checker: &CertificateChecker<'_>, matrix: &[Vec<bool>]) {
    let assert_pair = |source: usize, target: usize, subset: bool| {
        let live = |index| checker.scopes.get(index).is_some_and(Option::is_some);
        let expected = live(source) && live(target) && subset;
        assert_eq!(
            checker.validity_in_scope(
                ClauseValidity::Scope(ScopeId::new(source as u32)),
                ScopeId::new(target as u32),
            ),
            expected,
            "source={source}, target={target}",
        );
    };
    for (source, row) in matrix.iter().enumerate() {
        for (target, &subset) in row.iter().enumerate() {
            assert_pair(source, target, subset);
        }
        assert_pair(source, checker.scopes.len(), false);
    }
    for target in 0..=checker.scopes.len() {
        assert_pair(checker.scopes.len(), target, false);
    }
}

fn insert(checker: &mut CertificateChecker<'_>, matrix: &mut Vec<Vec<bool>>, members: &[usize]) {
    let index = checker.scopes.len();
    let scope = CheckedScope::from_members(
        checker.scope_member_words,
        members.iter().copied().map(ScopeMemberId::new),
    );
    let mut row = vec![false; index + 1];
    for (other_index, other) in checker.scopes.iter().enumerate() {
        matrix[other_index].push(false);
        if let Some(other) = other {
            matrix[other_index][index] = other.is_subset_of(&scope);
            row[other_index] = scope.is_subset_of(other);
        }
    }
    row[index] = true;
    matrix.push(row);
    checker.insert_scope(ScopeId::new(index as u32), scope);
    assert_matrix_agreement(checker, matrix);
}

#[test]
fn scope_chain_matches_matrix_through_insertions_and_deletions() {
    let snapshot = snapshot(130);
    let mut checker = checker(&snapshot);
    let mut matrix = vec![vec![true]];
    for size in [0, 130, 64, 64, 1, 129, 65, 0] {
        insert(&mut checker, &mut matrix, &(0..size).collect::<Vec<_>>());
        assert!(matches!(checker.scope_subsets, ScopeSubsets::Chain(_)));
    }
    for index in [0, 3, 4, 8] {
        checker.remove_introduction(RetainedIntroduction::Scope(ScopeId::new(index)));
        assert_matrix_agreement(&checker, &matrix);
    }
    insert(&mut checker, &mut matrix, &[0, 2]);
    assert!(matches!(checker.scope_subsets, ScopeSubsets::Chain(_)));
    insert(&mut checker, &mut matrix, &[1, 3]);
    assert!(matches!(checker.scope_subsets, ScopeSubsets::Matrix(_)));
    checker.remove_introduction(RetainedIntroduction::Scope(ScopeId::new(1)));
    insert(&mut checker, &mut matrix, &[1, 3]);
    insert(&mut checker, &mut matrix, &[]);
}

#[test]
fn arbitrary_scope_subsets_match_matrix() {
    let snapshot = snapshot(130);
    let mut checker = checker(&snapshot);
    let mut matrix = vec![vec![true]];
    let mut seed = 7125u64;
    for iteration in 0..64 {
        let members = (0..130)
            .filter(|_| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed >> 63 != 0
            })
            .collect::<Vec<_>>();
        insert(&mut checker, &mut matrix, &members);
        if iteration % 4 == 0 {
            checker.remove_introduction(RetainedIntroduction::Scope(ScopeId::new(iteration / 2)));
            assert_matrix_agreement(&checker, &matrix);
        }
    }
}

#[test]
fn occurrence_members_are_positions_in_the_binding() {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let mut terms = Vec::new();
    for index in 0..5 {
        let declaration = session
            .declare(format!("p{index}"), &[], bool_sort)
            .unwrap();
        terms.push(session.apply(declaration, &[]).unwrap());
    }
    let mut ids = Vec::new();
    for &term in &terms[..3] {
        ids.push(session.assert(term, None).unwrap());
    }
    session.push(1).unwrap();
    let missing = session.assert(terms[3], None).unwrap();
    session.pop(1).unwrap();
    let snapshot = session
        .prepare_query(&[terms[3], terms[4]], CheckLimits::default())
        .unwrap();
    let mut checker = checker(&snapshot);
    assert!(checker.positional_members);
    let occurrences = ids
        .iter()
        .map(|&id| InputOccurrence::Assertion(id))
        .chain((0..2).map(InputOccurrence::Assumption))
        .collect::<Vec<_>>();
    let table = occurrences
        .iter()
        .enumerate()
        .map(|(index, &occurrence)| (occurrence, ScopeMemberId::new(index)))
        .collect::<HashMap<_, _>>();
    let absent = [
        InputOccurrence::Assertion(missing),
        InputOccurrence::Assumption(2),
    ];
    for positional in [true, false] {
        if !positional {
            checker.positional_members = false;
            checker.occurrence_members = table.clone();
        }
        for (index, &occurrence) in occurrences.iter().enumerate() {
            let member = Some(ScopeMemberId::new(index));
            assert_eq!(checker.occurrence_member(occurrence), member);
            assert_eq!(
                checker.input_member(occurrence),
                checker.binding.input_term(occurrence).zip(member)
            );
        }
        for occurrence in absent {
            assert_eq!(checker.occurrence_member(occurrence), None);
            assert_eq!(checker.input_member(occurrence), None);
        }
    }
}

#[test]
#[ignore = "manual release-mode scope construction measurement"]
fn measure_scope_insertion_depth_sweep() {
    for depth in [128usize, 512, 1024, 2048, 4096, 8192] {
        let snapshot = snapshot(depth);
        let mut checker = checker(&snapshot);
        let mut elapsed = std::time::Duration::ZERO;
        for index in 1..=depth {
            let scope = CheckedScope::from_members(
                checker.scope_member_words,
                (0..index).map(ScopeMemberId::new),
            );
            let start = std::time::Instant::now();
            checker.insert_scope(ScopeId::new(index as u32), scope);
            elapsed += start.elapsed();
        }
        eprintln!(
            "DEPTH_SWEEP S={} insertion_ns={}",
            depth + 1,
            elapsed.as_nanos()
        );
    }
}
