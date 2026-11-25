use crate::engine::bv_compose::{census, ComposeError, ComposeLimits, Metrics};
use crate::engine::bv_preprocess::{compile_input, preprocess_with_limit};

impl BvProblem {
    pub(crate) fn census_model_guard(
        &self,
        candidate: &crate::engine::bv_compose::Candidate,
        control: &CheckControl,
    ) -> Result<(), ComposeError> {
        match guard(self, candidate, control) {
            GuardOutcome::Accepted => {
                census::update(|counters| counters.original_model_check = "accepted");
                Ok(())
            }
            GuardOutcome::Rejected => {
                census::update(|counters| counters.original_model_check = "rejected");
                Err(ComposeError::IncompleteSolver)
            }
            GuardOutcome::Stopped(reason) => {
                census::update(|counters| counters.original_model_check = "stopped");
                Err(ComposeError::Stopped(reason))
            }
        }
    }

    pub(crate) fn survey_preprocess(
        &self,
        control: &CheckControl,
    ) -> Result<Option<BvProblem>, ComposeError> {
        match preprocess(self, control)? {
            PreprocessOutcome::Unsat => Ok(None),
            PreprocessOutcome::Transformed(transformed, record) => {
                compile_input(self, &transformed, &record, control,
                    crate::certify::bitblast_compare::DEFAULT_COMPARE_WORK)?;
                Ok(Some(transformed))
            }
        }
    }

    pub(crate) fn decide_with_census(
        &self,
        budget: &AigBudget,
        limits: &ComposeLimits,
        control: &CheckControl,
    ) -> Result<(BvOutcome, Metrics), ComposeError> {
        census::phase("preprocess");
        let result = (|| match preprocess_with_limit(self, control, limits.max_nodes)? {
            PreprocessOutcome::Unsat => Ok((BvOutcome::Unsatisfiable, Metrics::default())),
            PreprocessOutcome::Transformed(transformed, record) => {
                let input = compile_input(self, &transformed, &record, control, limits.max_nodes)?;
                let (outcome, metrics) = census::decide(input, budget, limits, control)?;
                match outcome {
                    BvOutcome::Satisfiable(candidate) => {
                        census::phase("reconstruction");
                        let reconstructed =
                            reconstruct(self, &transformed, &candidate, &record, control)
                                .map_err(ComposeError::Stopped)?;
                        match guard(self, &reconstructed, control) {
                            GuardOutcome::Accepted => {
                                Ok((BvOutcome::Satisfiable(reconstructed), metrics))
                            }
                            GuardOutcome::Rejected => census::decide(self, budget, limits, control),
                            GuardOutcome::Stopped(reason) => {
                                Ok((BvOutcome::Unknown(reason), metrics))
                            }
                        }
                    }
                    outcome => Ok((outcome, metrics)),
                }
            }
        })();
        match result {
            Err(ComposeError::Stopped(reason)) => {
                Ok((BvOutcome::Unknown(reason), Metrics::default()))
            }
            result => result,
        }
    }
}
