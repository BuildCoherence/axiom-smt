#[cfg(test)]
use crate::definition;
use crate::definition::{DefinitionError, DefinitionErrorKind};
use crate::elaboration::ElaborateError;
#[cfg(test)]
use crate::elaboration::ElaboratedTerm;
use crate::engine::array::ArrayRoles;
#[cfg(test)]
use crate::reader::Syntax;
use crate::reader::{SExpr, SExprKind, SourceSpan, TokenKind};
use crate::session::{Session, SessionError};
use crate::term::{Arity, Declaration, Sort};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum InternalArrayElaborationError {
    Preparation(DefinitionError),
    Lowering(ElaborateError),
}

enum PreparedSort {
    Existing(Sort),
    Array { index: usize, element: usize },
}

struct SortStep {
    span: SourceSpan,
    sort: PreparedSort,
}

fn prepare_sort(session: &Session, original: &SExpr) -> Result<Vec<SortStep>, DefinitionError> {
    let mut pending = vec![(original, false)];
    let mut steps = Vec::new();
    let mut results = Vec::new();
    while let Some((form, finish)) = pending.pop() {
        let sort = if finish {
            let element = results.pop().expect("element sort");
            let index = results.pop().expect("index sort");
            PreparedSort::Array { index, element }
        } else {
            match &form.kind {
                SExprKind::Atom(token)
                    if matches!(
                        token.kind,
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                    ) =>
                {
                    PreparedSort::Existing(session.lookup_sort(&token.text).map_err(|error| {
                        DefinitionError {
                            span: form.span.clone(),
                            kind: DefinitionErrorKind::Session(error),
                        }
                    })?)
                }
                SExprKind::List(items)
                    if matches!(items.first().map(|item| &item.kind),
                        Some(SExprKind::Atom(token)) if token.text == "Array"
                            && matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)) =>
                {
                    if items.len() != 3 {
                        return Err(DefinitionError {
                            span: form.span.clone(),
                            kind: DefinitionErrorKind::Arity {
                                expected: Arity::Exact(2),
                                actual: items.len() - 1,
                            },
                        });
                    }
                    pending.push((form, true));
                    pending.push((&items[2], false));
                    pending.push((&items[1], false));
                    continue;
                }
                _ => {
                    return Err(DefinitionError {
                        span: form.span.clone(),
                        kind: DefinitionErrorKind::UnsupportedTerm(String::from(
                            "sort application",
                        )),
                    });
                }
            }
        };
        results.push(steps.len());
        steps.push(SortStep {
            span: form.span.clone(),
            sort,
        });
    }
    Ok(steps)
}

impl Session {
    pub(crate) fn validate_array_sort_form(&self, original: &SExpr) -> Result<(), DefinitionError> {
        prepare_sort(self, original).map(|_| ())
    }

    pub(crate) fn elaborate_array_sort(
        &mut self,
        original: &SExpr,
    ) -> Result<Sort, DefinitionError> {
        let prepared = prepare_sort(self, original)?;
        let mut sorts = Vec::with_capacity(prepared.len());
        for step in prepared {
            let sort = match step.sort {
                PreparedSort::Existing(sort) => sort,
                PreparedSort::Array { index, element } => self
                    .intern_array_sort(sorts[index], sorts[element])
                    .map_err(|error| DefinitionError {
                        span: step.span,
                        kind: DefinitionErrorKind::Session(error),
                    })?,
            };
            sorts.push(sort);
        }
        Ok(*sorts.last().expect("one root sort"))
    }

    pub(crate) fn intern_array_sort(
        &mut self,
        index: Sort,
        element: Sort,
    ) -> Result<Sort, SessionError> {
        if let Some(roles) = self
            .array_roles()
            .find(|roles| roles.index == index && roles.element == element)
        {
            return Ok(roles.array);
        }
        self.validate_sort(index)?;
        self.validate_sort(element)?;
        let mut suffix = self.context.storage_stats().live_sorts;
        let (array_name, select_name, store_name) = loop {
            let names = (
                format!("@array!{suffix}"),
                format!("@select!{suffix}"),
                format!("@store!{suffix}"),
            );
            if !self.sort_names.contains_key(&names.0)
                && self.function_symbol(&names.1).is_none()
                && self.function_symbol(&names.2).is_none()
            {
                break names;
            }
            suffix = suffix.checked_add(1).ok_or(SessionError::ScopeOverflow)?;
        };
        let array = self.declare_sort(array_name)?;
        let select = self.declare(select_name, &[array, index], element)?;
        let store = self.declare(store_name, &[array, index, element], array)?;
        self.scopes
            .last_mut()
            .expect("base scope")
            .array_roles
            .push(ArrayRoles {
                array,
                index,
                element,
                select,
                store,
                constant_array: None,
            });
        Ok(array)
    }

    pub(crate) fn array_roles(&self) -> impl Iterator<Item = ArrayRoles> + '_ {
        self.scopes
            .iter()
            .flat_map(|scope| scope.array_roles.iter().copied())
    }

    /// The roles of each array sort live in `snapshot`, with its index and element descriptors.
    pub(crate) fn captured_arrays(
        &self,
        snapshot: &crate::query::QuerySnapshot,
    ) -> Vec<crate::engine::bv_query::CapturedArray> {
        snapshot.captured_arrays().to_vec()
    }

    /// Whether `declaration` is an array role: `Some(true)` for a store, `Some(false)` for a select.
    pub(crate) fn array_role(&self, declaration: Declaration) -> Option<bool> {
        self.array_roles().find_map(|roles| {
            if roles.store == declaration {
                Some(true)
            } else if roles.select == declaration {
                Some(false)
            } else {
                None
            }
        })
    }

    pub(crate) fn array_operator(&self, name: &str, sort: Sort) -> Option<Declaration> {
        let roles = self.array_roles().find(|roles| roles.array == sort)?;
        match name {
            "select" => Some(roles.select),
            "store" => Some(roles.store),
            _ => None,
        }
    }

    pub(super) fn ensure_array_reduction_available(&self) -> Result<(), SessionError> {
        if self.config.logic != crate::query::Logic::QfAx
            && !self.config.logic.has_arrays()
            && self.array_roles().next().is_some()
        {
            return Err(SessionError::ArrayReductionUnavailable);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn elaborate_array_sort_for_test(
        &mut self,
        original: SExpr,
    ) -> Result<Sort, DefinitionError> {
        self.elaborate_array_sort(&original)
    }

    #[cfg(test)]
    pub(crate) fn elaborate_array_term_for_test(
        &mut self,
        original: SExpr,
    ) -> Result<ElaboratedTerm, InternalArrayElaborationError> {
        definition::validate_array_term(self, &original)
            .map_err(InternalArrayElaborationError::Preparation)?;
        let syntax = Syntax::from_tree(&original);
        crate::elaboration::elaborate_array_root(self, original, syntax.root())
            .map_err(InternalArrayElaborationError::Lowering)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::elaboration::{elaborate, elaborate_assertion, elaborate_assertion_term};
    use crate::query::{CheckLimits, SessionConfig};
    use crate::reader::{ReadOutcome, SExprReader, Syntax};
    use crate::session::{CheckError, CheckStatus, SessionError};
    use crate::term::Operator;

    fn form(text: &str) -> SExpr {
        let mut reader = SExprReader::new("array-syntax.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected one form");
        };
        form
    }

    fn setup() -> Session {
        let mut session = Session::new();
        let index = session.declare_sort("I").unwrap();
        let element = session.declare_sort("E").unwrap();
        session.declare("i", &[], index).unwrap();
        session.declare("j", &[], index).unwrap();
        session.declare("e", &[], element).unwrap();
        session.declare("v", &[], element).unwrap();
        session
    }

    fn array(session: &mut Session, text: &str) -> Sort {
        session.elaborate_array_sort_for_test(form(text)).unwrap()
    }

    fn term(session: &mut Session, text: &str) -> ElaboratedTerm {
        session.elaborate_array_term_for_test(form(text)).unwrap()
    }

    fn with_array() -> Session {
        let mut session = setup();
        let sort = array(&mut session, "(Array I E)");
        session.declare("a", &[], sort).unwrap();
        session
    }

    #[test]
    fn array_syntax_uses_typed_roles_and_interns_sort_pairs() {
        let mut session = with_array();
        let role = session.array_roles().next().unwrap();
        assert_eq!(session.array_roles().count(), 1);
        assert_eq!(array(&mut session, "(Array I E)"), role.array);
        session.define_sort("Alias", role.index).unwrap();
        assert_eq!(array(&mut session, "(Array Alias E)"), role.array);
        assert_eq!(session.array_roles().count(), 1);
        let selected = term(&mut session, "(select a i)");
        let stored = term(&mut session, "(store a i e)");
        assert_eq!(session.term_sort(selected.term).unwrap(), role.element);
        assert_eq!(session.term_sort(stored.term).unwrap(), role.array);
        assert_eq!(
            session.term(selected.term).unwrap().operator,
            Operator::Apply(role.select)
        );
        assert_eq!(
            session.term(stored.term).unwrap().operator,
            Operator::Apply(role.store)
        );
        let select = session.declaration(role.select).unwrap();
        assert_eq!(select.arguments, &[role.array, role.index]);
        assert_eq!(select.result, role.element);
        let store = session.declaration(role.store).unwrap();
        assert_eq!(store.arguments, &[role.array, role.index, role.element]);
        assert_eq!(store.result, role.array);
        assert_eq!(role.constant_array, None);
    }

    #[test]
    fn array_syntax_sort_mismatches_fail_before_session_mutation() {
        let mut session = with_array();
        for source in [
            "(select a e)",
            "(select i i)",
            "(store a e e)",
            "(store a i i)",
            "(select a)",
            "(select a i e)",
            "(store a i)",
            "(store a i e e)",
            "(= (select a i) (select a e))",
        ] {
            let before = (
                session.stats(),
                session.query_generation(),
                session.mutation_epoch,
            );
            let roles: Vec<_> = session.array_roles().collect();
            let error = session
                .elaborate_array_term_for_test(form(source))
                .unwrap_err();
            match &error {
                InternalArrayElaborationError::Preparation(DefinitionError { kind, .. }) => {
                    assert!(
                        matches!(
                            kind,
                            DefinitionErrorKind::SortMismatch { .. }
                                | DefinitionErrorKind::Arity { .. }
                                | DefinitionErrorKind::UnsupportedTerm(_)
                        ),
                        "{source}: {error:?}"
                    );
                }
                _ => panic!("{source}: validation must precede lowering: {error:?}"),
            }
            assert_eq!(
                (
                    session.stats(),
                    session.query_generation(),
                    session.mutation_epoch
                ),
                before
            );
            assert_eq!(session.array_roles().collect::<Vec<_>>(), roles);
        }
    }

    #[test]
    fn array_syntax_outside_arraysex_fails_before_session_mutation() {
        let mut session = with_array();
        for source in [
            "((as const (Array I E)) e)",
            "(= (select a i) ((as const (Array I E)) e))",
            "((_ map f) a)",
            "(= (select a i) (+ e e))",
        ] {
            let before = (
                session.stats(),
                session.query_generation(),
                session.mutation_epoch,
            );
            assert!(
                session.elaborate_array_term_for_test(form(source)).is_err(),
                "{source}"
            );
            assert_eq!(
                (
                    session.stats(),
                    session.query_generation(),
                    session.mutation_epoch
                ),
                before
            );
        }
        for source in [
            "(Array I Missing)",
            "(Array (Array I E) Missing)",
            "(Array I)",
            "(Set I E)",
            "(Array I E E)",
        ] {
            let before = (
                session.stats(),
                session.query_generation(),
                session.mutation_epoch,
            );
            assert!(
                session.elaborate_array_sort_for_test(form(source)).is_err(),
                "{source}"
            );
            assert_eq!(
                (
                    session.stats(),
                    session.query_generation(),
                    session.mutation_epoch
                ),
                before
            );
        }
    }

    #[test]
    fn array_syntax_roles_refuse_all_query_preparation_and_check() {
        let mut session = with_array();
        session.push(1).unwrap();
        let before = session.query_generation();
        let check = session.check(&[], CheckLimits::default());
        assert_eq!(
            check,
            Err(CheckError::Input(SessionError::ArrayReductionUnavailable))
        );
        let query = session.prepare_query(&[], CheckLimits::default());
        assert!(matches!(
            query,
            Err(SessionError::ArrayReductionUnavailable)
        ));
        let controlled = session.prepare_controlled_query(&[], CheckLimits::default());
        assert!(matches!(
            controlled,
            Err(SessionError::ArrayReductionUnavailable)
        ));
        assert_eq!(session.check_status(), None);
        assert_eq!(session.query_generation(), before);
    }

    #[test]
    fn array_syntax_read_over_write_counterexample_never_reaches_uf_solver() {
        let mut session = with_array();
        let contradiction = term(&mut session, "(distinct (select (store a i e) i) e)");
        session.assert(contradiction.term, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Err(CheckError::Input(SessionError::ArrayReductionUnavailable))
        );
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn array_syntax_prepared_check_cannot_bypass_role_refusal() {
        let mut session = setup();
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        array(&mut session, "(Array I E)");
        assert_eq!(
            session.check_prepared(prepared),
            Err(CheckError::Input(SessionError::ArrayReductionUnavailable))
        );
        assert_eq!(session.check_status(), None);

        let mut session = setup();
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        array(&mut session, "(Array I E)");
        let (answer, panicked) = session.check_prepared_competition(prepared);
        assert_eq!(
            answer,
            Err(CheckError::Input(SessionError::ArrayReductionUnavailable))
        );
        assert!(!panicked);
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn array_syntax_internal_names_do_not_replace_user_symbols() {
        let mut session = setup();
        let suffix = session.context.storage_stats().live_sorts;
        let reserved_sort = session.declare_sort(format!("@array!{suffix}")).unwrap();
        let next_suffix = session.context.storage_stats().live_sorts;
        let boolean = session.bool_sort();
        let select_name = format!("@select!{next_suffix}");
        let select = session.declare(&select_name, &[], boolean).unwrap();
        let store_name = format!("@store!{next_suffix}");
        let store = session.declare(&store_name, &[], boolean).unwrap();
        let sort = array(&mut session, "(Array I E)");
        assert_ne!(sort, reserved_sort);
        assert_eq!(
            session.lookup_sort(&format!("@array!{suffix}")),
            Ok(reserved_sort)
        );
        assert_eq!(session.lookup_declaration(&select_name), Ok(select));
        assert_eq!(session.lookup_declaration(&store_name), Ok(store));
        let roles = session.array_roles().next().unwrap();
        assert_ne!(roles.select, select);
        assert_ne!(roles.store, store);
    }

    #[test]
    fn array_syntax_same_index_with_different_elements_has_distinct_roles() {
        let mut session = setup();
        let first = array(&mut session, "(Array I E)");
        let second = array(&mut session, "(Array I I)");
        assert_ne!(first, second);
        assert_eq!(session.array_roles().count(), 2);
        assert_eq!(array(&mut session, "(Array I E)"), first);
        assert_eq!(array(&mut session, "(Array I I)"), second);
    }

    #[test]
    fn array_syntax_pop_retires_roles_and_reused_names_get_fresh_entries() {
        let mut session = setup();
        let base = array(&mut session, "(Array I E)");
        session.push(1).unwrap();
        session.declare_sort("S").unwrap();
        let old = array(&mut session, "(Array S S)");
        assert_eq!(session.array_roles().count(), 2);
        session.pop(1).unwrap();
        assert_eq!(
            session
                .array_roles()
                .map(|role| role.array)
                .collect::<Vec<_>>(),
            vec![base]
        );
        session.push(1).unwrap();
        session.declare_sort("S").unwrap();
        let new = array(&mut session, "(Array S S)");
        assert_ne!(new, old);
        assert_eq!(session.sort_name(old), Err(SessionError::RetiredSort));
        session.pop(1).unwrap();
        assert_eq!(session.array_roles().count(), 1);
    }

    #[test]
    fn array_syntax_reset_and_reset_assertions_clear_roles_and_restore_check() {
        for full_reset in [false, true] {
            let mut session = with_array();
            session.push(2).unwrap();
            array(&mut session, "(Array E I)");
            if full_reset {
                session.reset().unwrap();
            } else {
                session.reset_assertions().unwrap();
            }
            assert_eq!(session.array_roles().count(), 0);
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Sat)
            );
        }
        let mut session = setup();
        session.push(1).unwrap();
        array(&mut session, "(Array I E)");
        session.pop(1).unwrap();
        assert_eq!(session.array_roles().count(), 0);
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
    }

    #[test]
    fn array_syntax_public_sort_reader_refuses_with_and_without_set_logic() {
        for prefix in ["", "(set-logic QF_UF)"] {
            for source in [
                "(declare-const a (Array I E))",
                "(declare-fun a () (Array I E))",
                "(declare-fun f ((Array I E)) E)",
                "(define-sort A () (Array I E))",
            ] {
                let mut session = setup();
                if !prefix.is_empty() {
                    execute(&mut session, form(prefix), CheckLimits::default()).unwrap();
                }
                let before = session.stats();
                assert!(
                    execute(&mut session, form(source), CheckLimits::default()).is_err(),
                    "{prefix}{source}"
                );
                assert_eq!(session.stats(), before);
            }
        }
        let mut session = setup();
        let outcome = execute(
            &mut session,
            form("(set-logic QF_AX)"),
            CheckLimits::default(),
        )
        .unwrap();
        assert!(matches!(
            outcome.kind,
            CommandOutcomeKind::Request(CommandRequest::SetLogic(crate::query::Logic::QfAx))
        ));
    }

    #[test]
    fn array_syntax_public_elaborators_cannot_use_internal_roles() {
        let mut session = with_array();
        for source in ["(select a i)", "(store a i e)"] {
            let before = session.stats();
            assert!(elaborate(&mut session, form(source)).is_err());
            assert!(elaborate_assertion(&mut session, form(source)).is_err());
            let syntax = Syntax::from_tree(&form(source));
            assert!(elaborate_assertion_term(&mut session, syntax.root()).is_err());
            assert_eq!(session.stats(), before);
        }
        assert_eq!(session.config(), SessionConfig::default());
    }

    #[test]
    fn array_syntax_public_uf_functions_named_select_and_store_keep_working() {
        let mut session = setup();
        let sort = session.lookup_sort("I").unwrap();
        session.declare("select", &[sort, sort], sort).unwrap();
        session.declare("store", &[sort, sort, sort], sort).unwrap();
        let value = elaborate(&mut session, form("(select (store i j i) j)")).unwrap();
        assert_eq!(session.term_sort(value.term), Ok(sort));
        let outcome = execute(
            &mut session,
            form("(assert (= i i))"),
            CheckLimits::default(),
        )
        .unwrap();
        assert!(matches!(outcome.kind, CommandOutcomeKind::Applied(_)));
    }
}
