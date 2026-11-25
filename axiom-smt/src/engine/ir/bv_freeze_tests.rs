impl IrArena {
    pub(crate) fn rewrite_bv_node(
        &mut self,
        original: IrId,
        arguments: &[IrId],
    ) -> Result<IrId, BvError> {
        let source = self.check_bv_source(original)?;
        self.check_arity(Arity::Exact(source.arguments.len()), arguments.len())?;
        for (&before, &after) in source.arguments.iter().zip(arguments) {
            self.check_sort(after, self.view(before)?.sort)?;
        }
        let rewritten = match source.kind {
            IrKind::Ground(Operator::Apply(_)) => original,
            IrKind::Ground(operator) => self.intern_ground(operator, source.sort, arguments)?,
            IrKind::BitVector(_) => self.intern(source.kind, source.sort, arguments, &[])?,
            _ => return Err(BvError::UnsupportedNode(original)),
        };
        self.check_bv_source(rewritten)?;
        Ok(rewritten)
    }

    fn check_bv_source(&self, id: IrId) -> Result<BvSourceNode, BvError> {
        let view = self.view(id)?;
        let arguments: Vec<_> = view.arguments().collect();
        let constant = match view.kind {
            IrKind::Ground(Operator::Apply(declaration)) => {
                self.check_arity(Arity::Exact(0), arguments.len())?;
                let signature = self
                    .signatures
                    .get(&declaration)
                    .ok_or(BvError::UnsupportedNode(id))?;
                if !signature.0.is_empty() || signature.1 != view.sort {
                    return Err(BvError::UnsupportedNode(id));
                }
                None
            }
            IrKind::Ground(operator) => {
                if operator != Operator::Ite {
                    self.check_sort(id, self.boolean)?;
                }
                self.check_ground(operator, view.sort, &arguments)?;
                None
            }
            IrKind::BitVector(BvKind::Constant(_)) => {
                self.check_arity(Arity::Exact(0), arguments.len())?;
                let bits = self.bv_constant_bits(id)?;
                if bits.len() != self.bv_sort_width(view.sort)?.get() as usize {
                    return Err(BvError::UnsupportedNode(id));
                }
                Some(Arc::from(bits))
            }
            IrKind::BitVector(kind) => {
                let arity = match kind {
                    BvKind::Not
                    | BvKind::Negate
                    | BvKind::BitSelect(_)
                    | BvKind::Overflow(BvOverflow::Nego)
                    | BvKind::Extract(..)
                    | BvKind::Repeat(..)
                    | BvKind::ZeroExtend(..)
                    | BvKind::SignExtend(..)
                    | BvKind::RotateLeft(..)
                    | BvKind::RotateRight(..) => 1,
                    _ => 2,
                };
                self.check_arity(Arity::Exact(arity), arguments.len())?;
                let (sort, width) = match kind {
                    BvKind::Concat => {
                        let high = self.bv_width(arguments[0])?;
                        let low = self.bv_width(arguments[1])?;
                        if high == low {
                            self.check_sort(arguments[1], self.view(arguments[0])?.sort)?;
                        }
                        (self.view(arguments[0])?.sort, high)
                    }
                    _ => self.bv_operands(&arguments)?,
                };
                let word_width = match kind {
                    BvKind::Concat => {
                        let low = self.bv_width(arguments[1])?;
                        let total = u64::from(width.get()) + u64::from(low.get());
                        u32::try_from(total).map_err(|_| BvError::WidthOverflow(total))?
                    }
                    BvKind::Extract(upper, lower) => {
                        if upper >= width.get() {
                            return Err(BvError::BitOutOfRange {
                                width: width.get(),
                                index: upper,
                            });
                        }
                        if upper < lower {
                            return Err(BvError::ExtractBounds {
                                width: width.get(),
                                upper,
                                lower,
                            });
                        }
                        upper - lower + 1
                    }
                    BvKind::Repeat(count) => {
                        if count == 0 {
                            return Err(BvError::ZeroWidth);
                        }
                        let total = u64::from(count) * u64::from(width.get());
                        u32::try_from(total).map_err(|_| BvError::WidthOverflow(total))?
                    }
                    BvKind::ZeroExtend(count) | BvKind::SignExtend(count) => {
                        let total = u64::from(width.get()) + u64::from(count);
                        u32::try_from(total).map_err(|_| BvError::WidthOverflow(total))?
                    }
                    BvKind::Comp => 1,
                    _ => width.get(),
                };
                let predicate = matches!(
                    kind,
                    BvKind::Compare(_) | BvKind::Overflow(_) | BvKind::BitSelect(_)
                );
                let expected = if predicate {
                    self.boolean
                } else if matches!(
                    kind,
                    BvKind::Concat
                        | BvKind::Comp
                        | BvKind::Extract(..)
                        | BvKind::Repeat(..)
                        | BvKind::ZeroExtend(..)
                        | BvKind::SignExtend(..)
                ) {
                    view.sort
                } else {
                    sort
                };
                if view.sort != expected {
                    return Err(IrError::SortMismatch {
                        expected,
                        actual: view.sort,
                    }
                    .into());
                }
                if matches!(kind, BvKind::Comp) {
                    let actual = self.bv_sort_width(view.sort)?;
                    if actual.get() != 1 {
                        return Err(BvError::WidthMismatch {
                            expected: 1,
                            actual: actual.get(),
                        });
                    }
                }
                if let BvKind::BitSelect(index) = kind {
                    if index >= width.get() {
                        return Err(BvError::BitOutOfRange {
                            width: width.get(),
                            index,
                        });
                    }
                }
                if !predicate {
                    let actual = self.bv_sort_width(view.sort)?;
                    if actual.get() != word_width {
                        return Err(BvError::WidthMismatch {
                            expected: word_width,
                            actual: actual.get(),
                        });
                    }
                }
                None
            }
            _ => return Err(BvError::UnsupportedNode(id)),
        };
        let width = if view.sort == self.boolean {
            None
        } else {
            let width = self.bv_sort_width(view.sort)?;
            Some(width)
        };
        Ok(BvSourceNode {
            id,
            kind: view.kind,
            sort: view.sort,
            width,
            arguments: arguments.into(),
            constant,
        })
    }

    pub(crate) fn freeze_bv_problem(&mut self, roots: &[IrId]) -> Result<BvProblem, BvError> {
        self.freeze_bv_problem_controlled(roots, || Ok::<_, BvError>(()))
    }

    pub(crate) fn freeze_bv_problem_controlled<E>(
        &mut self,
        roots: &[IrId],
        mut visit: impl FnMut() -> Result<(), E>,
    ) -> Result<BvProblem, E>
    where
        E: From<BvError>,
    {
        let mut occurrences = Vec::new();
        for (ordinal, &node) in roots.iter().enumerate() {
            visit()?;
            self.check_sort(node, self.boolean).map_err(BvError::from)?;
            occurrences.push(BvRootOccurrence {
                ordinal: u32::try_from(ordinal).map_err(|_| BvError::Ir(IrError::IdExhausted))?,
                node,
            });
        }
        let mut nodes = Vec::new();
        let mut visited = FxHashSet::default();
        for &root in roots {
            visit()?;
            let mut pending = vec![(root, false)];
            while let Some((id, emit)) = pending.pop() {
                visit()?;
                if visited.contains(&id) {
                    continue;
                }
                let node = self.check_bv_source(id)?;
                if !emit {
                    pending.push((id, true));
                    for &child in node.arguments.iter().rev() {
                        visit()?;
                        pending.push((child, false));
                    }
                } else {
                    visited.insert(id);
                    nodes.push(node);
                }
            }
        }
        let mut widths = std::collections::BTreeMap::new();
        for node in &nodes {
            visit()?;
            if let Some(width) = node.width {
                widths.insert(node.sort.identity_key(), (node.sort, width));
            }
        }
        let mut ordered_widths = Vec::new();
        for width in widths.into_values() {
            visit()?;
            ordered_widths.push(width);
        }
        let mut atoms = Vec::new();
        let mut seen_atoms = FxHashSet::default();
        for node in &nodes {
            visit()?;
            let atom = match node.kind {
                IrKind::Ground(Operator::Equal) => Some(
                    self.intern_equality_atom(node.arguments[0], node.arguments[1])
                        .map_err(BvError::from)?,
                ),
                IrKind::Ground(Operator::Apply(_) | Operator::Distinct) | IrKind::BitVector(_)
                    if node.sort == self.boolean =>
                {
                    Some(self.intern_boolean_atom(node.id).map_err(BvError::from)?)
                }
                _ => None,
            };
            if let Some(atom) = atom {
                if seen_atoms.insert(atom) {
                    atoms.push((atom, self.atom(atom).map_err(BvError::from)?));
                }
            }
        }
        Ok(BvProblem {
            epoch: self.epoch(),
            boolean: self.boolean,
            nodes: nodes.into(),
            widths: ordered_widths.into(),
            roots: occurrences.into(),
            atoms: atoms.into(),
        })
    }
}
