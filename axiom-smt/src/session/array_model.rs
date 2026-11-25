use super::*;
use crate::certify::array_eval::{
    ArrayEvaluator, ArrayRole, ArrayRow, ArrayValue, EvalValue, RoleTable, ScalarValue,
};
use crate::certify::array_handoff::CertifiedArrayCandidate;
use crate::certify::candidate::ExactValue;
use std::sync::Mutex;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct ArrayValueRef {
    handle: ModelHandle,
    pub sort: Sort,
    index: usize,
    pub boolean: Option<bool>,
}

impl ReadbackValue for ArrayValueRef {
    fn sort(self) -> Sort {
        self.sort
    }
}

pub(super) struct ArrayReadbackModel {
    candidate: CertifiedArrayCandidate,
    values: Mutex<Vec<(Sort, EvalValue)>>,
}

impl ArrayReadbackModel {
    pub(super) fn new(candidate: CertifiedArrayCandidate) -> Self {
        Self {
            candidate,
            values: Mutex::new(Vec::new()),
        }
    }

    fn validate_boolean_carriers(&self, session: &Session) -> Result<(), ModelAccessError> {
        let canonical = |value: ScalarValue| match value {
            ScalarValue::Boolean(_) => true,
            ScalarValue::Uninterpreted(ExactValue::Bool(_)) => false,
            ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, .. }) => {
                sort != session.bool_sort()
            }
        };
        for value in self.candidate.model().values() {
            let valid = match value {
                EvalValue::Scalar(value) => canonical(*value),
                EvalValue::Array(array) => {
                    canonical(*array.sample_default())
                        && array
                            .raw_rows()
                            .iter()
                            .all(|row| canonical(row.index) && canonical(row.element))
                }
            };
            if !valid {
                return Err(ModelAccessError::Internal);
            }
        }
        Ok(())
    }

    fn intern(
        &self,
        handle: ModelHandle,
        sort: Sort,
        value: EvalValue,
    ) -> Result<ArrayValueRef, ModelAccessError> {
        let boolean = match value {
            EvalValue::Scalar(ScalarValue::Boolean(value)) => Some(value),
            _ => None,
        };
        let mut values = self.values.lock().map_err(|_| ModelAccessError::Internal)?;
        let index = match values
            .iter()
            .position(|(candidate_sort, candidate)| *candidate_sort == sort && candidate == &value)
        {
            Some(index) => index,
            None => {
                values.push((sort, value));
                values.len() - 1
            }
        };
        Ok(ArrayValueRef {
            handle,
            sort,
            index,
            boolean,
        })
    }

    fn value(
        &self,
        handle: ModelHandle,
        value: ArrayValueRef,
    ) -> Result<EvalValue, ModelAccessError> {
        if value.handle != handle {
            return Err(ModelAccessError::UnknownAbstractValue);
        }
        self.values
            .lock()
            .map_err(|_| ModelAccessError::Internal)?
            .get(value.index)
            .filter(|(sort, _)| *sort == value.sort)
            .map(|(_, value)| value.clone())
            .ok_or(ModelAccessError::UnknownAbstractValue)
    }

    pub(super) fn get_value(
        &self,
        session: &Session,
        handle: ModelHandle,
        term: Term,
    ) -> Result<ArrayValueRef, ModelAccessError> {
        self.validate_boolean_carriers(session)?;
        let sort = session.term_sort(term).map_err(ModelAccessError::Input)?;
        let roles = session
            .array_roles()
            .map(|role| ArrayRole {
                array_sort: role.array,
                index_sort: role.index,
                element_sort: role.element,
                select: role.select,
                store: role.store,
                const_array: role.constant_array,
            })
            .collect();
        let evaluator = ArrayEvaluator::new(
            &session.context,
            RoleTable::new(roles),
            self.candidate.model().clone(),
        );
        let value = evaluator
            .value(term, &CheckControl::new(&CheckLimits::default()))
            .map_err(|_| ModelAccessError::Internal)?;
        self.intern(handle, sort, value)
    }

    pub(super) fn render_model(
        &self,
        session: &Session,
        handle: ModelHandle,
    ) -> Result<String, ModelAccessError> {
        self.candidate
            .authorize(self.candidate.entries())
            .map_err(|_| ModelAccessError::Internal)?;
        self.validate_boolean_carriers(session)?;
        let renderer = ArrayRenderer {
            session,
            model: self,
            handle,
        };
        let mut output = String::from("(");
        for scope in &session.scopes {
            for &declaration in &scope.declarations {
                let signature = session
                    .declaration(declaration)
                    .map_err(ModelAccessError::Input)?;
                if session.array_roles().any(|role| {
                    declaration == role.select
                        || declaration == role.store
                        || Some(declaration) == role.constant_array
                }) {
                    continue;
                }
                if !signature.arguments.is_empty() {
                    return Err(ModelAccessError::Internal);
                }
                output.push_str(&format!(
                    "\n  (define-fun |{}| () {} {})",
                    signature.name,
                    renderer.sort_text(signature.result)?,
                    renderer.value_text(
                        self.declaration_value(session, declaration)?,
                        signature.result
                    )?
                ));
            }
        }
        output.push_str("\n)");
        Ok(output)
    }

    fn declaration_value(
        &self,
        session: &Session,
        declaration: Declaration,
    ) -> Result<&EvalValue, ModelAccessError> {
        let term = self
            .candidate
            .entries()
            .iter()
            .find(|entry| {
                session
                    .context
                    .term(entry.constant)
                    .is_ok_and(|view| view.operator == Operator::Apply(declaration))
            })
            .ok_or(ModelAccessError::Internal)?
            .constant;
        self.candidate
            .model()
            .value(term)
            .ok_or(ModelAccessError::Internal)
    }

    pub(super) fn render_value(
        &self,
        session: &Session,
        handle: ModelHandle,
        value: ArrayValueRef,
    ) -> Result<String, ModelAccessError> {
        ArrayRenderer {
            session,
            model: self,
            handle,
        }
        .value_text(&self.value(handle, value)?, value.sort)
    }

    pub(super) fn readback(
        &self,
        session: &Session,
        handle: ModelHandle,
        term: &SExpr,
    ) -> Result<String, ModelAccessError> {
        self.validate_boolean_carriers(session)?;
        let renderer = ArrayRenderer {
            session,
            model: self,
            handle,
        };
        let value = ReadbackEvaluator::new(session, &renderer).evaluate(term)?;
        self.render_value(session, handle, value)
    }
}

struct ArrayRenderer<'a> {
    session: &'a Session,
    model: &'a ArrayReadbackModel,
    handle: ModelHandle,
}

fn scalar_key(value: ScalarValue) -> (u8, u32) {
    match value {
        ScalarValue::Boolean(value) | ScalarValue::Uninterpreted(ExactValue::Bool(value)) => {
            (0, u32::from(value))
        }
        ScalarValue::Uninterpreted(ExactValue::Uninterpreted { ordinal, .. }) => (1, ordinal),
    }
}

impl ArrayRenderer<'_> {
    fn sort_text(&self, sort: Sort) -> Result<String, ModelAccessError> {
        if let Some(role) = self.session.array_roles().find(|role| role.array == sort) {
            return Ok(format!(
                "(Array {} {})",
                self.sort_text(role.index)?,
                self.sort_text(role.element)?
            ));
        }
        Ok(self
            .session
            .sort_name(sort)
            .map_err(ModelAccessError::Input)?
            .map_or_else(|| String::from("Bool"), |name| format!("|{name}|")))
    }

    fn sort_index(&self, sort: Sort) -> Result<usize, ModelAccessError> {
        std::iter::once(self.session.bool_sort())
            .chain(
                self.session
                    .scopes
                    .iter()
                    .flat_map(|scope| scope.sorts.iter().map(|(_, sort)| *sort)),
            )
            .position(|candidate| candidate == sort)
            .ok_or(ModelAccessError::Internal)
    }

    fn scalar_text(&self, value: ScalarValue) -> Result<String, ModelAccessError> {
        match value {
            ScalarValue::Boolean(value) | ScalarValue::Uninterpreted(ExactValue::Bool(value)) => {
                Ok(value.to_string())
            }
            ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, ordinal }) => Ok(format!(
                "(as @m{}_{}_{}_{} {})",
                self.handle.owner,
                self.handle.generation,
                self.sort_index(sort)?,
                ordinal,
                self.sort_text(sort)?
            )),
        }
    }

    fn value_text(&self, value: &EvalValue, sort: Sort) -> Result<String, ModelAccessError> {
        match value {
            EvalValue::Scalar(value) => self.typed_scalar_text(*value, sort),
            EvalValue::Array(value) => {
                let role = self
                    .session
                    .array_roles()
                    .find(|role| role.array == sort)
                    .ok_or(ModelAccessError::Internal)?;
                let mut rows = value.raw_rows().to_vec();
                rows.sort_by_key(|row| scalar_key(row.index));
                if rows.windows(2).any(|pair| {
                    pair[0].index == pair[1].index && pair[0].element != pair[1].element
                }) {
                    return Err(ModelAccessError::Internal);
                }
                let mut output = "(store ".repeat(rows.len());
                output.push_str(&format!(
                    "((as const {}) {})",
                    self.sort_text(sort)?,
                    self.typed_scalar_text(*value.sample_default(), role.element)?
                ));
                for row in rows {
                    output.push_str(&format!(
                        " {} {})",
                        self.typed_scalar_text(row.index, role.index)?,
                        self.typed_scalar_text(row.element, role.element)?
                    ));
                }
                Ok(output)
            }
        }
    }

    fn typed_scalar_text(
        &self,
        value: ScalarValue,
        sort: Sort,
    ) -> Result<String, ModelAccessError> {
        let actual = match value {
            ScalarValue::Boolean(_) | ScalarValue::Uninterpreted(ExactValue::Bool(_)) => {
                self.session.bool_sort()
            }
            ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, .. }) => sort,
        };
        if actual != sort || self.session.array_roles().any(|role| role.array == sort) {
            return Err(ModelAccessError::Internal);
        }
        self.scalar_text(value)
    }

    fn eval(
        &self,
        operator: Operator,
        sort: Sort,
        args: &[ArrayValueRef],
    ) -> Result<ArrayValueRef, ModelAccessError> {
        let values = args
            .iter()
            .map(|&value| self.model.value(self.handle, value))
            .collect::<Result<Vec<_>, _>>()?;
        let boolean = |index: usize| -> Result<bool, ModelAccessError> {
            match values.get(index) {
                Some(EvalValue::Scalar(ScalarValue::Boolean(value))) => Ok(*value),
                _ => Err(ModelAccessError::WrongValueSort),
            }
        };
        let scalar = |index: usize| -> Result<ScalarValue, ModelAccessError> {
            match values.get(index) {
                Some(EvalValue::Scalar(value)) => Ok(*value),
                _ => Err(ModelAccessError::WrongValueSort),
            }
        };
        let result = match operator {
            Operator::BoolConst(value) => EvalValue::Scalar(ScalarValue::Boolean(value)),
            Operator::Not => EvalValue::Scalar(ScalarValue::Boolean(!boolean(0)?)),
            Operator::And => EvalValue::Scalar(ScalarValue::Boolean(boolean(0)? & boolean(1)?)),
            Operator::Or => EvalValue::Scalar(ScalarValue::Boolean(boolean(0)? | boolean(1)?)),
            Operator::Xor => EvalValue::Scalar(ScalarValue::Boolean(boolean(0)? ^ boolean(1)?)),
            Operator::Implies => {
                EvalValue::Scalar(ScalarValue::Boolean(!boolean(0)? | boolean(1)?))
            }
            Operator::Equal | Operator::Distinct => {
                if args.windows(2).any(|pair| pair[0].sort != pair[1].sort) {
                    return Err(ModelAccessError::WrongValueSort);
                }
                let distinct = (0..values.len())
                    .all(|i| (i + 1..values.len()).all(|j| values[i] != values[j]));
                let equal = values.windows(2).all(|pair| pair[0] == pair[1]);
                EvalValue::Scalar(ScalarValue::Boolean(if operator == Operator::Equal {
                    equal
                } else {
                    distinct
                }))
            }
            Operator::Ite => {
                if args[1].sort != args[2].sort {
                    return Err(ModelAccessError::WrongValueSort);
                }
                values[if boolean(0)? { 1 } else { 2 }].clone()
            }
            Operator::Apply(declaration) => {
                if let Some(role) = self
                    .session
                    .array_roles()
                    .find(|role| role.select == declaration || role.store == declaration)
                {
                    let expected = if declaration == role.select {
                        vec![role.array, role.index]
                    } else {
                        vec![role.array, role.index, role.element]
                    };
                    if args.iter().map(|arg| arg.sort).collect::<Vec<_>>() != expected {
                        return Err(ModelAccessError::WrongValueSort);
                    }
                    let Some(EvalValue::Array(array)) = values.first() else {
                        return Err(ModelAccessError::WrongValueSort);
                    };
                    let index = scalar(1)?;
                    if declaration == role.select {
                        EvalValue::Scalar(
                            array
                                .raw_rows()
                                .iter()
                                .find(|row| row.index == index)
                                .map_or(*array.sample_default(), |row| row.element),
                        )
                    } else {
                        let element = scalar(2)?;
                        let mut rows = array
                            .raw_rows()
                            .iter()
                            .copied()
                            .filter(|row| row.index != index)
                            .collect::<Vec<_>>();
                        if element != *array.sample_default() {
                            rows.push(ArrayRow { index, element });
                        }
                        EvalValue::Array(ArrayValue::from_sample(*array.sample_default(), &rows))
                    }
                } else {
                    if !args.is_empty() {
                        return Err(ModelAccessError::InvalidValueTerm);
                    }
                    self.model
                        .declaration_value(self.session, declaration)?
                        .clone()
                }
            }
            Operator::BitVector(_) => return Err(ModelAccessError::InvalidValueTerm),
        };
        self.model.intern(self.handle, sort, result)
    }
}

impl ReadbackBackend for ArrayRenderer<'_> {
    type Value = ArrayValueRef;
    fn boolean(&self, value: bool) -> Result<Self::Value, ModelAccessError> {
        self.model.intern(
            self.handle,
            self.session.bool_sort(),
            EvalValue::Scalar(ScalarValue::Boolean(value)),
        )
    }
    fn abstract_value(&self, name: &str, sort: Sort) -> Result<Self::Value, ModelAccessError> {
        for value in self.model.candidate.model().values() {
            let mut scalars = Vec::new();
            match value {
                EvalValue::Scalar(value) => scalars.push(*value),
                EvalValue::Array(array) => {
                    scalars.push(*array.sample_default());
                    for row in array.raw_rows() {
                        scalars.extend([row.index, row.element]);
                    }
                }
            }
            for scalar in scalars {
                if let ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                    sort: actual,
                    ordinal,
                }) = scalar
                {
                    let expected = format!(
                        "@m{}_{}_{}_{}",
                        self.handle.owner,
                        self.handle.generation,
                        self.sort_index(actual)?,
                        ordinal
                    );
                    if name == expected {
                        if actual != sort {
                            return Err(ModelAccessError::WrongValueSort);
                        }
                        return self
                            .model
                            .intern(self.handle, sort, EvalValue::Scalar(scalar));
                    }
                }
            }
        }
        Err(ModelAccessError::UnknownAbstractValue)
    }
    fn eval_operator(
        &self,
        operator: Operator,
        sort: Sort,
        args: &[Self::Value],
    ) -> Result<Self::Value, ModelAccessError> {
        self.eval(operator, sort, args)
    }
    fn array_symbol(
        &self,
        name: &str,
        args: &[Self::Value],
    ) -> Option<Result<Self::Value, ModelAccessError>> {
        if !matches!(name, "select" | "store") {
            return None;
        }
        Some((|| {
            let expected = if name == "select" { 2 } else { 3 };
            if args.len() != expected {
                return Err(ModelAccessError::InvalidValueTerm);
            }
            let role = self
                .session
                .array_roles()
                .find(|role| role.array == args[0].sort)
                .ok_or(ModelAccessError::WrongValueSort)?;
            self.eval(
                if name == "select" {
                    Operator::Apply(role.select)
                } else {
                    Operator::Apply(role.store)
                },
                if name == "select" {
                    role.element
                } else {
                    role.array
                },
                args,
            )
        })())
    }
    fn const_array(&self, sort: Sort, value: Self::Value) -> Result<Self::Value, ModelAccessError> {
        let role = self
            .session
            .array_roles()
            .find(|role| role.array == sort)
            .ok_or(ModelAccessError::WrongValueSort)?;
        if value.sort != role.element {
            return Err(ModelAccessError::WrongValueSort);
        }
        let EvalValue::Scalar(default) = self.model.value(self.handle, value)? else {
            return Err(ModelAccessError::WrongValueSort);
        };
        self.model.intern(
            self.handle,
            sort,
            EvalValue::Array(ArrayValue::from_sample(default, &[])),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::array_eval::{EvaluationBudget, ModelEntry};
    use crate::certify::array_handoff::{certify_array, ArrayCertification};

    #[test]
    fn array_model_rejects_noncanonical_boolean_values_before_readback() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfAx,
            ..SessionConfig::default()
        })
        .unwrap();
        let boolean = session.bool_sort();
        let p = session.declare("p", &[], boolean).unwrap();
        let q = session.declare("q", &[], boolean).unwrap();
        let p = session.apply(p, &[]).unwrap();
        let q = session.apply(q, &[]).unwrap();
        let original = session.construct(Operator::Distinct, &[p, q]).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let mut reader = crate::reader::SExprReader::new("boolean-alias");
        reader.feed(b"(distinct p q)").unwrap();
        reader.finish();
        let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("one readback term")
        };
        let mut rejected = Vec::new();
        for malformed in [
            ScalarValue::Uninterpreted(ExactValue::Bool(true)),
            ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                sort: boolean,
                ordinal: 0,
            }),
        ] {
            let entries = vec![
                ModelEntry {
                    constant: p,
                    value: EvalValue::Scalar(ScalarValue::Boolean(true)),
                },
                ModelEntry {
                    constant: q,
                    value: EvalValue::Scalar(malformed),
                },
            ];
            let ArrayCertification::Accepted(candidate) = certify_array(
                &session.context,
                &[original],
                &[],
                RoleTable::new(vec![]),
                entries,
                EvaluationBudget::default(),
                &CheckControl::new(&CheckLimits::default()),
            ) else {
                panic!("the actual certifier accepts the noncanonical carrier")
            };
            let model = ArrayReadbackModel::new(candidate);
            let printed = model.render_model(&session, handle);
            let native = model
                .get_value(&session, handle, original)
                .and_then(|value| model.render_value(&session, handle, value));
            let direct = model
                .get_value(&session, handle, q)
                .and_then(|value| model.render_value(&session, handle, value));
            let readback = model.readback(&session, handle, &form);
            println!("accepted malformed={malformed:?}; model={printed:?}; native-composite={native:?}; direct={direct:?}; readback-composite={readback:?}");
            rejected.push((
                printed.is_err(),
                native.is_err(),
                direct.is_err(),
                readback.is_err(),
            ));
        }
        assert_eq!(rejected, vec![(true, true, true, true); 2]);
    }

    #[test]
    fn array_model_rejects_a_noncanonical_boolean_array_default_before_readback() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfAx,
            ..SessionConfig::default()
        })
        .unwrap();
        let boolean = session.bool_sort();
        let index = session.declare_sort("I").unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        // A Boolean element sort leaves the array route without a model, so the readback's handle
        // comes from the check before the array's declaration.
        let array = session.declare_array_sort(index, boolean).unwrap();
        let declaration = session.declare("a", &[], array).unwrap();
        let constant = session.apply(declaration, &[]).unwrap();
        let mut reader = crate::reader::SExprReader::new("array-default");
        reader.feed(b"a").unwrap();
        reader.finish();
        let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("one readback term")
        };
        let mut rejected = Vec::new();
        // Only the default carries the malformed Boolean; the array has no rows.
        for malformed in [
            ScalarValue::Uninterpreted(ExactValue::Bool(true)),
            ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                sort: boolean,
                ordinal: 0,
            }),
        ] {
            let entries = vec![ModelEntry {
                constant,
                value: EvalValue::Array(ArrayValue::from_sample(malformed, &[])),
            }];
            let ArrayCertification::Accepted(candidate) = certify_array(
                &session.context,
                &[],
                &[],
                RoleTable::new(vec![]),
                entries,
                EvaluationBudget::default(),
                &CheckControl::new(&CheckLimits::default()),
            ) else {
                panic!("no original uses this constant")
            };
            let model = ArrayReadbackModel::new(candidate);
            let printed = model.render_model(&session, handle);
            let direct = model
                .get_value(&session, handle, constant)
                .and_then(|value| model.render_value(&session, handle, value));
            let readback = model.readback(&session, handle, &form);
            println!("accepted default={malformed:?}; model={printed:?}; direct={direct:?}; readback={readback:?}");
            rejected.push((printed, direct, readback));
        }
        let refused = (
            Err(ModelAccessError::Internal),
            Err(ModelAccessError::Internal),
            Err(ModelAccessError::Internal),
        );
        assert_eq!(rejected, vec![refused.clone(), refused]);
    }

    #[test]
    fn array_model_duplicate_entries_use_certified_last_value_for_all_readback() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfAx,
            ..SessionConfig::default()
        })
        .unwrap();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let constant = session.apply(declaration, &[]).unwrap();
        let negative = session
            .context
            .construct(Operator::Not, &[constant])
            .unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let mut reader = crate::reader::SExprReader::new("duplicate-entry");
        reader.feed(b"p").unwrap();
        reader.finish();
        let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("one readback term")
        };
        let mut observations = Vec::new();
        for (last, assertion) in [(false, negative), (true, constant)] {
            let entries = vec![
                ModelEntry {
                    constant,
                    value: EvalValue::Scalar(ScalarValue::Boolean(!last)),
                },
                ModelEntry {
                    constant,
                    value: EvalValue::Scalar(ScalarValue::Boolean(last)),
                },
            ];
            let ArrayCertification::Accepted(candidate) = certify_array(
                &session.context,
                &[assertion],
                &[],
                RoleTable::new(vec![]),
                entries,
                EvaluationBudget::default(),
                &CheckControl::new(&CheckLimits::default()),
            ) else {
                panic!("the actual certifier accepts the last entry")
            };
            let model = ArrayReadbackModel::new(candidate);
            let native = model.get_value(&session, handle, constant).unwrap();
            let native = model.render_value(&session, handle, native).unwrap();
            let printed = model.render_model(&session, handle).unwrap();
            let readback = model.readback(&session, handle, &form).unwrap();
            println!("certified p={last}; native={native}; readback={readback}; model={printed}");
            observations.push((
                native == last.to_string(),
                printed.contains(&format!("(define-fun |p| () Bool {last})")),
                readback == last.to_string(),
            ));
        }
        assert_eq!(observations, vec![(true, true, true), (true, true, true)]);
    }

    #[test]
    fn array_model_duplicate_entries_do_not_expose_overridden_abstract_values() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfAx,
            ..SessionConfig::default()
        })
        .unwrap();
        let sort = session.declare_sort("I").unwrap();
        let declaration = session.declare("i", &[], sort).unwrap();
        let constant = session.apply(declaration, &[]).unwrap();
        let original = session
            .context
            .construct(Operator::Equal, &[constant, constant])
            .unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let entries = (0..2)
            .map(|ordinal| ModelEntry {
                constant,
                value: EvalValue::Scalar(ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                    sort,
                    ordinal,
                })),
            })
            .collect();
        let ArrayCertification::Accepted(candidate) = certify_array(
            &session.context,
            &[original],
            &[],
            RoleTable::new(vec![]),
            entries,
            EvaluationBudget::default(),
            &CheckControl::new(&CheckLimits::default()),
        ) else {
            panic!("the duplicate scalar model is valid")
        };
        let model = ArrayReadbackModel::new(candidate);
        let renderer = ArrayRenderer {
            session: &session,
            model: &model,
            handle,
        };
        let index = renderer.sort_index(sort).unwrap();
        let old = format!("@m{}_{}_{}_0", handle.owner, handle.generation, index);
        let current = format!("@m{}_{}_{}_1", handle.owner, handle.generation, index);
        let printed = model.render_model(&session, handle).unwrap();
        assert!(printed.contains(&current), "{printed}");
        assert!(!printed.contains(&old), "{printed}");
        assert_eq!(
            renderer.abstract_value(&old, sort),
            Err(ModelAccessError::UnknownAbstractValue)
        );
        assert!(renderer.abstract_value(&current, sort).is_ok());
    }

    #[test]
    fn array_model_renderer_refuses_malformed_unused_values_without_partial_output() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfAx,
            ..SessionConfig::default()
        })
        .unwrap();
        let index = session.declare_sort("I").unwrap();
        let element = session.declare_sort("E").unwrap();
        let array = session.declare_array_sort(index, element).unwrap();
        let declaration = session.declare("a", &[], array).unwrap();
        let constant = session.apply(declaration, &[]).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let scalar =
            |sort, ordinal| ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, ordinal });
        for value in [
            EvalValue::Scalar(ScalarValue::Boolean(false)),
            EvalValue::Scalar(scalar(array, 0)),
            EvalValue::Array(ArrayValue::from_sample(ScalarValue::Boolean(false), &[])),
            EvalValue::Array(ArrayValue::from_sample(
                scalar(element, 0),
                &[ArrayRow {
                    index: scalar(element, 0),
                    element: scalar(element, 1),
                }],
            )),
            EvalValue::Array(ArrayValue::from_sample(
                scalar(element, 0),
                &[
                    ArrayRow {
                        index: scalar(index, 0),
                        element: scalar(element, 1),
                    },
                    ArrayRow {
                        index: scalar(index, 0),
                        element: scalar(element, 2),
                    },
                ],
            )),
        ] {
            let entries = vec![ModelEntry { constant, value }];
            let ArrayCertification::Accepted(candidate) = certify_array(
                &session.context,
                &[],
                &[],
                RoleTable::new(vec![]),
                entries,
                EvaluationBudget::default(),
                &CheckControl::new(&CheckLimits::default()),
            ) else {
                panic!("no original uses this constant");
            };
            assert_eq!(
                ArrayReadbackModel::new(candidate).render_model(&session, handle),
                Err(ModelAccessError::Internal)
            );
        }
        assert!(session.serialize_model(handle).is_ok());
    }
}
