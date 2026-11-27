use super::*;
use crate::certify::bv_rewrite::{self, Guard, Instance, Rule};
use crate::certify::bv_roots::{Error, Root};
use checked_roots::View;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub(super) struct Payload {
    pub(super) flattened: BvProblem,
    pub(super) substituted: BvProblem,
    pub(super) augmented: BvProblem,
    pub(super) substitution: Vec<Instance<IrId>>,
    pub(super) embedded: Vec<Instance<IrId>>,
    pub(super) substitution_image: Vec<usize>,
    pub(super) embedded_image: Vec<usize>,
}

fn scope(problem: &BvProblem, walk: &mut Walk<'_>) -> Result<Guard<IrId>, StopReason> {
    let mut roots = Vec::with_capacity(problem.roots().len());
    for root in problem.roots() {
        walk.visit()?;
        roots.push(Root {
            ordinal: root.ordinal,
            node: root.node,
        });
    }
    Ok(Guard {
        epoch: problem.epoch(),
        roots: Arc::from(roots),
    })
}

fn invalid() -> ComposeError {
    ComposeError::RootNormalization(Error::InvalidRecord)
}

pub(super) fn preprocess(
    outcome: PreprocessOutcome,
    control: &CheckControl,
    passes: CheckedPasses,
) -> Result<PreprocessOutcome, ComposeError> {
    let PreprocessOutcome::Transformed(flattened, mut record) = outcome else {
        return Err(invalid());
    };
    let mut walk = Walk::new(control);
    let (substituted, substitution_image, substitution, mut steps) = if passes.substitution {
        let definitions = find_definitions(&flattened, flattened.roots(), &mut walk)
            .map_err(ComposeError::Stopped)?;
        let pos = positions(flattened.nodes(), &mut walk).map_err(ComposeError::Stopped)?;
        let (redirect, dropped, steps) =
            build_substitution(&definitions, flattened.nodes(), &pos, &mut walk)
                .map_err(ComposeError::Stopped)?;
        let guard = scope(&flattened, &mut walk).map_err(ComposeError::Stopped)?;
        let mut substitution = Vec::with_capacity(steps.len());
        for step in &steps {
            walk.visit().map_err(ComposeError::Stopped)?;
            let definition = definitions
                .iter()
                .find(|definition| {
                    definition.variable == step.variable
                        && definition.rhs == step.right_hand_side
                        && dropped.contains(&definition.ordinal)
                })
                .ok_or_else(invalid)?;
            let root = flattened
                .roots()
                .iter()
                .find(|root| root.ordinal == definition.ordinal)
                .ok_or_else(invalid)?;
            substitution.push(Instance {
                rule: Rule::Substitution,
                premises: vec![Root {
                    ordinal: root.ordinal,
                    node: root.node,
                }],
                guard: guard.clone(),
                variable: step.variable,
                rhs: step.right_hand_side,
                width: flattened.nodes()[pos[&step.variable]]
                    .width
                    .map(|width| width.get()),
                value: None,
            });
        }
        let (substituted, substitution_image) = flattened
            .substitute(&redirect, &dropped, control)
            .map_err(|failure| match failure {
                ProducerFailure::Stopped(reason) => ComposeError::Stopped(reason),
                ProducerFailure::Invalid(_) => invalid(),
            })?;
        (substituted, substitution_image, substitution, steps)
    } else {
        (
            flattened.clone(),
            walk.copy(&record.value_source)
                .map_err(ComposeError::Stopped)?,
            Vec::new(),
            Vec::new(),
        )
    };
    let (augmented, transformed, embedded_image, embedded) = if passes.embedded {
        let pos = positions(substituted.nodes(), &mut walk).map_err(ComposeError::Stopped)?;
        let (polarity, embedded_steps) =
            find_embedded(&substituted, &pos, &mut walk).map_err(|failure| match failure {
                FoldFailure::Stopped(reason) => ComposeError::Stopped(reason),
            })?;
        let augmented = if polarity.is_empty() {
            substituted.with_roots(
                walk.copy(substituted.roots())
                    .map_err(ComposeError::Stopped)?,
                control,
            )
        } else {
            substituted.with_boolean_constants(control)
        }
        .map_err(ComposeError::Stopped)?;
        let guard = scope(&augmented, &mut walk).map_err(ComposeError::Stopped)?;
        let mut embedded = Vec::with_capacity(embedded_steps.len());
        for step in embedded_steps {
            walk.visit().map_err(ComposeError::Stopped)?;
            let root = substituted
                .roots()
                .iter()
                .find(|root| root.node == step.right_hand_side)
                .ok_or_else(invalid)?;
            embedded.push(Instance {
                rule: Rule::Embedded,
                premises: vec![Root {
                    ordinal: root.ordinal,
                    node: root.node,
                }],
                guard: guard.clone(),
                variable: step.variable,
                rhs: step.right_hand_side,
                width: None,
                value: step.constant,
            });
            steps.push(step);
        }
        let (transformed, embedded_image) =
            apply_embedded(&substituted, &polarity, &mut walk, control).map_err(|failure| {
                match failure {
                    FoldFailure::Stopped(reason) => ComposeError::Stopped(reason),
                }
            })?;
        (augmented, transformed, embedded_image, embedded)
    } else {
        let (transformed, embedded_image) =
            apply_embedded(&substituted, &FxHashMap::default(), &mut walk, control).map_err(
                |failure| match failure {
                    FoldFailure::Stopped(reason) => ComposeError::Stopped(reason),
                },
            )?;
        (substituted.clone(), transformed, embedded_image, Vec::new())
    };
    let mut value_source = Vec::with_capacity(substitution_image.len());
    for &position in &substitution_image {
        walk.visit().map_err(ComposeError::Stopped)?;
        value_source.push(embedded_image[position]);
    }
    record.steps = steps;
    record.value_source = value_source;
    record.rewrites = Some(Box::new(Payload {
        flattened,
        substituted,
        augmented,
        substitution,
        embedded,
        substitution_image,
        embedded_image,
    }));
    control.poll().map_err(ComposeError::Stopped)?;
    Ok(PreprocessOutcome::Transformed(transformed, record))
}

pub(super) fn check(
    payload: &Payload,
    target: &BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<(), Error> {
    bv_rewrite::check(
        View(&payload.flattened),
        View(&payload.substituted),
        &payload.substitution,
        &payload.substitution_image,
        control,
        limit,
        Rule::Substitution,
    )?;
    bv_rewrite::check_augmentation(
        View(&payload.substituted),
        View(&payload.augmented),
        control,
        limit,
    )?;
    bv_rewrite::check(
        View(&payload.augmented),
        View(target),
        &payload.embedded,
        &payload.embedded_image,
        control,
        limit,
        Rule::Embedded,
    )
}
