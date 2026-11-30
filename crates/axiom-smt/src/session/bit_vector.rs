use super::*;
use crate::elaboration::bv_syntax::{self, Sort as PreparedSort};
use crate::term::{BitVectorDescriptor, BitVectorOperation, BitVectorOperator, SortDescriptor};

impl Session {
    pub(crate) fn mark_fp_array_lowering(&mut self) {
        self.fp_array_lowering = true;
    }

    pub(crate) fn copy_bit_vector_operation(
        &mut self,
        snapshot: &QuerySnapshot,
        operation: BitVectorOperation,
        arguments: &[Term],
    ) -> Result<Term, SessionError> {
        let descriptor = snapshot
            .bit_vector_descriptor(operation)
            .ok_or(TermError::InvalidBitVector)?;
        if let Some(literal) = &descriptor.literal {
            if !arguments.is_empty() || descriptor.operator.is_some() {
                return Err(TermError::InvalidBitVector.into());
            }
            self.bit_vector_literal(
                literal,
                descriptor.width.ok_or(TermError::InvalidBitVector)?,
            )
        } else {
            self.bit_vector_apply(
                descriptor.operator.ok_or(TermError::InvalidBitVector)?,
                arguments,
            )
        }
    }
    #[cold]
    pub(super) fn validate_bit_vector_declaration(
        &self,
        name: &str,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<(), SessionError> {
        // Array roles are interned with their array, index and element arguments.
        let role = self.config.logic.has_arrays() && name.starts_with('@');
        if (!arguments.is_empty() && !self.config.logic.has_functions() && !role)
            || crate::term::BitVectorOperator::parse(name).is_some()
        {
            return Err(TermError::InvalidBitVector.into());
        }
        // A role's array sort gains its roles row once its select and store are declared.
        if role {
            return Ok(());
        }
        for &sort in arguments {
            self.prepared_bit_vector_sort(sort)?;
        }
        self.prepared_bit_vector_sort(result)?;
        Ok(())
    }

    #[cold]
    pub(super) fn with_bit_vector_command_terms<T, E>(
        &mut self,
        build: impl FnOnce(&mut Session) -> Result<T, E>,
    ) -> Result<T, E> {
        let checkpoint = self.context.bit_vector_checkpoint();
        let active_sorts = self.active_sorts.clone();
        let result = self.with_command_term_tail(build);
        if result.is_err() {
            self.context.rollback_bit_vectors(checkpoint);
            self.active_sorts = active_sorts;
        }
        result
    }

    pub(crate) fn ensure_bit_vector_logic(&self) -> Result<(), SessionError> {
        if !self.config.logic.is_bit_vector() {
            return Err(TermError::InvalidBitVector.into());
        }
        Ok(())
    }

    /// Selects an admitted logic before any declaration or assertion is present.
    pub fn set_logic(&mut self, logic: Logic) -> Result<(), SessionError> {
        let config = SessionConfig {
            logic,
            ..self.config
        };
        if config == self.config {
            if logic == Logic::Uf
                && self.scopes.len() == 1
                && self.active_sorts.len() == 1
                && self.stats().active_declarations == 0
                && self.stats().active_definitions == 0
                && self.stats().active_assertions == 0
            {
                self.native_uf_source = true;
            }
            return Ok(());
        }
        Self::validate_config(config)?;
        if self.stats().active_declarations != 0
            || self.stats().active_definitions != 0
            || self.stats().active_assertions != 0
            || self.scopes.len() != 1
            || self.active_sorts.len() != 1
        {
            return Err(SessionError::StaleQuery);
        }
        let generation = self.next_query_generation()?;
        self.config = config;
        self.native_uf_source = logic == Logic::Uf;
        self.commit_mutation(generation);
        Ok(())
    }

    /// Interns an exact positive bit-vector width in a QF_BV session.
    pub fn bit_vector_sort(&mut self, width: u32) -> Result<Sort, SessionError> {
        self.ensure_bit_vector_logic()?;
        let sort = self.context.bit_vector_sort(width)?;
        self.active_sorts.insert(sort);
        Ok(sort)
    }

    /// Returns a live bit-vector sort's exact width.
    pub fn bit_vector_width(&self, sort: Sort) -> Result<Option<u32>, SessionError> {
        self.validate_sort(sort)?;
        Ok(self.context.bit_vector_width(sort)?)
    }

    /// Constructs an exact decimal bit-vector literal without allocating by width.
    pub fn bit_vector_literal(&mut self, decimal: &str, width: u32) -> Result<Term, SessionError> {
        self.ensure_bit_vector_logic()?;
        let term = self.context.bit_vector_literal(decimal, width)?;
        self.active_sorts.insert(self.context.term_sort(term)?);
        Ok(term)
    }

    /// Constructs an admitted bit-vector operation with live ordered arguments.
    pub fn bit_vector_apply(
        &mut self,
        operator: BitVectorOperator,
        arguments: &[Term],
    ) -> Result<Term, SessionError> {
        self.ensure_bit_vector_logic()?;
        for &term in arguments {
            self.validate_term(term)?;
        }
        let term = self.context.bit_vector_apply(operator, arguments)?;
        self.active_sorts.insert(self.context.term_sort(term)?);
        Ok(term)
    }

    /// Returns an authenticated bit-vector operation's exact metadata.
    pub fn bit_vector_descriptor(
        &self,
        operation: BitVectorOperation,
    ) -> Result<BitVectorDescriptor, SessionError> {
        Ok(self.context.bit_vector_descriptor(operation)?)
    }

    pub(crate) fn prepared_bit_vector_sort(
        &self,
        sort: Sort,
    ) -> Result<PreparedSort, SessionError> {
        self.validate_sort(sort)?;
        match self.context.sort_descriptor(sort)? {
            SortDescriptor::Boolean => Ok(PreparedSort::Bool),
            SortDescriptor::BitVector(width) => Ok(PreparedSort::BitVector(*width)),
            _ if self.config.logic.has_arrays()
                && self.array_roles().any(|roles| roles.array == sort) =>
            {
                Ok(PreparedSort::Array(sort))
            }
            SortDescriptor::Uninterpreted(_) if self.config.logic.has_functions() => {
                Ok(PreparedSort::Uninterpreted(sort))
            }
            _ => Err(TermError::InvalidBitVector.into()),
        }
    }

    pub(crate) fn bit_vector_template_operator(
        &mut self,
        operator: BitVectorOperator,
        sorts: &[Sort],
    ) -> Result<Operator, SessionError> {
        let operation = self.context.bit_vector_operation(operator, sorts)?;
        let result = self.context.bit_vector_descriptor(operation)?.result;
        self.active_sorts.insert(result);
        Ok(Operator::BitVector(operation))
    }

    pub(crate) fn bit_vector_environment(
        &self,
    ) -> Result<Arc<bv_syntax::public::PublicEnvironment>, SessionError> {
        let scope = self.scopes.last().expect("base scope");
        if let Some(environment) = scope
            .bit_vector_environment
            .read()
            .expect("BV environment cache lock")
            .as_ref()
        {
            if environment.is_current(scope.declarations.len(), scope.definitions.len()) {
                return Ok(Arc::clone(environment));
            }
        }
        let mut parent: Option<Arc<bv_syntax::public::PublicEnvironment>> = None;
        for scope in &self.scopes {
            let mut cached = scope
                .bit_vector_environment
                .write()
                .expect("BV environment cache lock");
            let mut initialized = None;
            let environment = match cached.as_mut() {
                Some(environment) => environment,
                None => initialized.insert(Arc::new(
                    parent
                        .as_ref()
                        .map(|parent| parent.child())
                        .unwrap_or_default(),
                )),
            };
            if !environment.is_current(scope.declarations.len(), scope.definitions.len()) {
                let delta =
                    environment.prepare_extension(self, &scope.declarations, &scope.definitions)?;
                Arc::make_mut(environment).extend(delta);
            }
            parent = Some(Arc::clone(environment));
            if let Some(initialized) = initialized {
                *cached = Some(initialized);
            }
        }
        Ok(parent.expect("base scope"))
    }
}

#[cfg(test)]
#[path = "bit_vector_tests.rs"]
mod tests;
