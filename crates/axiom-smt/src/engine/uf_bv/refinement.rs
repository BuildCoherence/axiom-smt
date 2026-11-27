use std::collections::hash_map::RandomState;
use std::hash::BuildHasher;

use super::*;

use crate::certify::bv_eval::uf::POLL_INTERVAL;

pub(super) fn poll_count(control: &CheckControl, count: usize) -> Result<(), Error> {
    if count.is_multiple_of(POLL_INTERVAL) {
        control.poll().map_err(Error::Stopped)?;
    }
    Ok(())
}

pub(super) fn application_groups<S: BuildHasher>(
    applications: &[AbstractApplication],
    control: &CheckControl,
    hasher: S,
) -> Result<Vec<Vec<usize>>, Error> {
    let mut positions = HashMap::with_hasher(hasher);
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (index, application) in applications.iter().enumerate() {
        poll_count(control, index)?;
        let position = *positions.entry(application.declaration).or_insert_with(|| {
            let position = groups.len();
            groups.push(Vec::new());
            position
        });
        groups[position].push(index);
    }
    Ok(groups)
}

pub(super) fn forecast_pairs(groups: &[Vec<usize>], control: &CheckControl) -> Result<u64, Error> {
    let mut total = 0u64;
    for (index, group) in groups.iter().enumerate() {
        poll_count(control, index)?;
        let n = u64::try_from(group.len()).map_err(|_| Error::IdentitySpace)?;
        total = total
            .checked_add(
                n.checked_mul(n.saturating_sub(1))
                    .ok_or(Error::IdentitySpace)?
                    / 2,
            )
            .ok_or(Error::IdentitySpace)?;
    }
    Ok(total)
}

pub(super) struct Refinement<'a> {
    pub(super) reduced: &'a Reduced,
    pub(super) installed: HashSet<(usize, usize)>,
    pub(super) lemmas: Vec<IrId>,
    pub(super) eager: bool,
    pub(super) array_lemmas: Vec<crate::certify::uf_bv::ArrayLemma<IrId>>,
    pub(super) array_installed: HashSet<IrId>,
    pub(super) arithmetic: super::arithmetic::State,
}

impl<'a> Refinement<'a> {
    pub(super) fn new(
        context: &Context,
        arena: &mut IrArena,
        reduced: &'a Reduced,
        control: &CheckControl,
        limits: &Limits,
        stats: &mut Stats,
    ) -> Result<Self, Error> {
        stats.applications = reduced.applications.len();
        let groups = application_groups(&reduced.applications, control, RandomState::new())?;
        stats.pairs = forecast_pairs(&groups, control)?;
        let eager = stats.pairs <= limits.seed_pairs.min(EAGER_PAIR_LIMIT);
        stats.mode = if eager { "eager-seed" } else { "lazy" };
        let mut state = Self {
            reduced,
            installed: HashSet::new(),
            lemmas: Vec::new(),
            eager,
            array_lemmas: Vec::new(),
            array_installed: HashSet::new(),
            arithmetic: super::arithmetic::State::default(),
        };
        state.install_arrays(context, arena, reduced.arrays.seeds(), control, limits)?;
        if eager {
            for group in &groups {
                for (position, &left) in group.iter().enumerate() {
                    for &right in &group[position + 1..] {
                        control.poll().map_err(Error::Stopped)?;
                        state.install(context, arena, &[(left, right)], control, limits)?;
                    }
                }
            }
        }
        Ok(state)
    }

    /// Installs each schema's lemma once; returns how many were new.
    pub(super) fn install_arrays(
        &mut self,
        context: &Context,
        arena: &mut IrArena,
        schemas: Vec<crate::certify::uf_bv::Schema<IrId>>,
        control: &CheckControl,
        limits: &Limits,
    ) -> Result<usize, Error> {
        let mut added = 0;
        for (index, schema) in schemas.into_iter().enumerate() {
            poll_count(control, index)?;
            let node =
                self.reduced
                    .arrays
                    .lemma_node(context, arena, &schema, &self.reduced.map)?;
            if self.array_installed.insert(node) {
                if self.lemmas.len() + self.array_lemmas.len() >= limits.lemmas {
                    return Err(Error::Incomplete(Bound::Lemmas(limits.lemmas)));
                }
                self.array_lemmas
                    .push(crate::certify::uf_bv::ArrayLemma { schema, node });
                added += 1;
            }
        }
        Ok(added)
    }

    pub(super) fn install(
        &mut self,
        context: &Context,
        arena: &mut IrArena,
        required: &[(usize, usize)],
        control: &CheckControl,
        limits: &Limits,
    ) -> Result<usize, Error> {
        let mut added = 0;
        for (index, &(left, right)) in required.iter().enumerate() {
            poll_count(control, index)?;
            let pair = (left.min(right), left.max(right));
            if self.installed.insert(pair) {
                if self.lemmas.len() >= limits.lemmas {
                    return Err(Error::Incomplete(Bound::Lemmas(limits.lemmas)));
                }
                self.lemmas.push(congruence(
                    context,
                    arena,
                    self.reduced,
                    left,
                    right,
                    control,
                )?);
                added += 1;
            }
        }
        Ok(added)
    }
}
