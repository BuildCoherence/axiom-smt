use std::collections::{HashMap, VecDeque};

use crate::term::{Declaration, Sort};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Constructor {
    pub(crate) declaration: Declaration,
    pub(crate) tester: Declaration,
    pub(crate) selectors: Vec<Declaration>,
    pub(crate) fields: Vec<Sort>,
    pub(crate) finite: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DatatypeSort {
    pub(crate) sort: Sort,
    pub(crate) constructors: Vec<Constructor>,
    pub(crate) finite: bool,
}

/// A datatype sort's constructors as the parsed declaration of its head lists them, read apart from
/// the translated signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DeclaredSort {
    pub(crate) sort: Sort,
    pub(crate) constructors: Vec<DeclaredConstructor>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DeclaredConstructor {
    /// The name the translation gives the constructor's declaration.
    pub(crate) name: String,
    pub(crate) fields: usize,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Signature {
    pub(crate) sorts: Vec<DatatypeSort>,
}

impl Signature {
    pub(crate) fn sort_index(&self, sort: Sort) -> Option<usize> {
        self.sorts.iter().position(|instance| instance.sort == sort)
    }

    pub(crate) fn classify(&mut self, bool_sort: Sort) {
        let indices: HashMap<_, _> = self
            .sorts
            .iter()
            .enumerate()
            .map(|(index, instance)| (instance.sort, index))
            .collect();
        let mut dependencies = vec![Vec::new(); self.sorts.len()];
        let mut pending_sorts: Vec<_> = self
            .sorts
            .iter()
            .map(|instance| instance.constructors.len())
            .collect();
        let mut constructors = Vec::new();
        let mut queue = VecDeque::new();
        for (sort, instance) in self.sorts.iter().enumerate() {
            for (constructor, metadata) in instance.constructors.iter().enumerate() {
                let index = constructors.len();
                let mut count = 0;
                let mut infinite_field = false;
                for &field in &metadata.fields {
                    if field == bool_sort {
                        continue;
                    }
                    if let Some(&dependency) = indices.get(&field) {
                        count += 1;
                        dependencies[dependency].push(index);
                    } else {
                        infinite_field = true;
                    }
                }
                constructors.push((sort, constructor, count, infinite_field));
                if count == 0 && !infinite_field {
                    queue.push_back(index);
                }
            }
        }
        let mut finite_constructors = vec![false; constructors.len()];
        let mut finite_sorts = vec![false; self.sorts.len()];
        while let Some(index) = queue.pop_front() {
            if std::mem::replace(&mut finite_constructors[index], true) {
                continue;
            }
            let sort = constructors[index].0;
            pending_sorts[sort] -= 1;
            if pending_sorts[sort] == 0 {
                finite_sorts[sort] = true;
                for &dependent in &dependencies[sort] {
                    constructors[dependent].2 -= 1;
                    if constructors[dependent].2 == 0 && !constructors[dependent].3 {
                        queue.push_back(dependent);
                    }
                }
            }
        }
        for (instance, finite) in self.sorts.iter_mut().zip(finite_sorts) {
            instance.finite = finite;
        }
        for ((sort, constructor, _, _), finite) in constructors.into_iter().zip(finite_constructors)
        {
            self.sorts[sort].constructors[constructor].finite = finite;
        }
    }
}
