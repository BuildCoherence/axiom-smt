use crate::certify::uf_bv::{
    check_uf_reduction, CheckBudget, CheckError, CheckOperation, CheckedReduction, Coverage,
    Reduction,
};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{BvError, IrArena, IrError, IrId, IrKind};
use crate::query::CheckLimits;
use crate::term::{Context, Declaration, Operator};

pub(super) struct Env {
    pub(super) context: Context,
    pub(super) arena: IrArena,
    pub(super) declarations: Vec<Declaration>,
    pub(super) roots: Vec<IrId>,
    pub(super) reduced_roots: Vec<IrId>,
    pub(super) mapping: Vec<(IrId, IrId)>,
    pub(super) lemmas: Vec<IrId>,
    pub(super) arguments: [Vec<IrId>; 2],
    pub(super) applications: [IrId; 2],
    pub(super) outputs: [IrId; 2],
}

impl Env {
    pub(super) fn new(width: u32, arity: usize, boolean_result: bool) -> Self {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let word = arena.intern_bv_sort(&mut context, width).unwrap();
        let boolean = context.bool_sort();
        let sorts: Vec<_> = (0..arity)
            .map(|position| if position == 1 { boolean } else { word })
            .collect();
        let mut declarations = Vec::new();
        let mut arguments = [Vec::new(), Vec::new()];
        let mut mapping = Vec::new();
        for (side, side_arguments) in arguments.iter_mut().enumerate() {
            for (position, &sort) in sorts.iter().enumerate() {
                let declaration = context
                    .declare(format!("input_{side}_{position}"), &[], sort)
                    .unwrap();
                declarations.push(declaration);
                let node = arena
                    .intern_application(declaration, &[], sort, &[])
                    .unwrap();
                side_arguments.push(node);
                mapping.push((node, node));
            }
        }
        let result = if boolean_result { boolean } else { word };
        let function = context.declare("function", &sorts, result).unwrap();
        declarations.push(function);
        declarations.push(context.declare("unused", &[], result).unwrap());
        let left = arena
            .intern_application(function, &sorts, result, &arguments[0])
            .unwrap();
        let right = arena
            .intern_application(function, &sorts, result, &arguments[1])
            .unwrap();
        let root = arena
            .intern_ground(Operator::Equal, boolean, &[left, right])
            .unwrap();
        let outputs = ["result_left", "result_right"].map(|name| {
            let declaration = context.declare(name, &[], result).unwrap();
            arena
                .intern_application(declaration, &[], result, &[])
                .unwrap()
        });
        let reduced = arena
            .intern_ground(Operator::Equal, boolean, &outputs)
            .unwrap();
        mapping.extend([(left, outputs[0]), (right, outputs[1]), (root, reduced)]);
        let mut env = Self {
            context,
            arena,
            declarations,
            roots: vec![root],
            reduced_roots: vec![reduced],
            mapping,
            lemmas: Vec::new(),
            arguments,
            applications: [left, right],
            outputs,
        };
        let premises: Vec<_> = (0..arity)
            .map(|position| env.equal([env.arguments[0][position], env.arguments[1][position]]))
            .collect();
        let lemma = env.implication(&premises, outputs);
        env.lemmas.push(lemma);
        env
    }

    pub(super) fn equal(&mut self, arguments: [IrId; 2]) -> IrId {
        self.arena
            .intern_ground(Operator::Equal, self.context.bool_sort(), &arguments)
            .unwrap()
    }

    pub(super) fn implication(&mut self, premises: &[IrId], outputs: [IrId; 2]) -> IrId {
        let mut antecedent = premises[0];
        for &premise in &premises[1..] {
            antecedent = self
                .arena
                .intern_ground(
                    Operator::And,
                    self.context.bool_sort(),
                    &[antecedent, premise],
                )
                .unwrap();
        }
        let conclusion = self.equal(outputs);
        self.arena
            .intern_ground(
                Operator::Implies,
                self.context.bool_sort(),
                &[antecedent, conclusion],
            )
            .unwrap()
    }

    pub(super) fn run(
        &self,
        coverage: Coverage,
    ) -> Result<CheckedReduction, CheckError<IrId, IrError, BvError>> {
        self.run_with(
            coverage,
            CheckBudget::unbounded(),
            &CheckControl::new(&CheckLimits::default()),
        )
    }

    pub(super) fn run_with(
        &self,
        coverage: Coverage,
        budget: CheckBudget,
        control: &CheckControl,
    ) -> Result<CheckedReduction, CheckError<IrId, IrError, BvError>> {
        check_uf_reduction(
            &self.context,
            &self.arena,
            Reduction {
                original_declarations: &self.declarations,
                original_roots: &self.roots,
                supplied_mapping: &self.mapping,
                reduced_roots: &self.reduced_roots,
                lemmas: &self.lemmas,
                coverage,
            },
            budget,
            control,
        )
    }
}

#[test]
fn checks_unary_and_mixed_arguments_at_arbitrary_widths() {
    for width in [1, 63, 64, 127, 256] {
        for arity in [1, 2, 3] {
            for boolean in [false, true] {
                let env = Env::new(width, arity, boolean);
                assert_eq!(
                    env.run(Coverage::Eager),
                    Ok(CheckedReduction {
                        applications: 2,
                        lemmas: 1
                    })
                );
            }
        }
    }
}

#[test]
fn partial_mode_accepts_a_valid_subset_and_eager_requires_coverage() {
    let mut env = Env::new(4, 1, false);
    env.lemmas.clear();
    assert_eq!(
        env.run(Coverage::Partial),
        Ok(CheckedReduction {
            applications: 2,
            lemmas: 0
        })
    );
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::MissingPairs {
            expected: 1,
            actual: 0
        })
    );
}

#[test]
fn preserves_repeated_root_occurrences_and_shared_applications() {
    let mut env = Env::new(4, 2, false);
    env.roots.push(env.roots[0]);
    env.reduced_roots.push(env.reduced_roots[0]);
    assert_eq!(
        env.run(Coverage::Eager),
        Ok(CheckedReduction {
            applications: 2,
            lemmas: 1
        })
    );
    env.reduced_roots.pop();
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::WrongRoots));
}

#[test]
fn checks_nested_applications_using_rewritten_argument_positions() {
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let declaration = env.context.declare("outer", &[sort], sort).unwrap();
    env.declarations.push(declaration);
    let outer = env.applications.map(|child| {
        env.arena
            .intern_application(declaration, &[sort], sort, &[child])
            .unwrap()
    });
    let output = ["outer_left", "outer_right"].map(|name| {
        let declaration = env.context.declare(name, &[], sort).unwrap();
        env.arena
            .intern_application(declaration, &[], sort, &[])
            .unwrap()
    });
    let root = env.equal(outer);
    let reduced = env.equal(output);
    env.roots.push(root);
    env.reduced_roots.push(reduced);
    env.mapping.extend([
        (outer[0], output[0]),
        (outer[1], output[1]),
        (root, reduced),
    ]);
    let premise = env.equal(env.outputs);
    let lemma = env.implication(&[premise], output);
    env.lemmas.push(lemma);
    assert_eq!(
        env.run(Coverage::Eager),
        Ok(CheckedReduction {
            applications: 4,
            lemmas: 2
        })
    );
    let wrong = env.equal(env.applications);
    env.lemmas[1] = env.implication(&[wrong], output);
    assert_eq!(env.run(Coverage::Eager), Err(CheckError::WrongPremise(1)));
}

#[test]
fn checks_ordinary_bv_payload_and_mapped_arguments() {
    let mut env = Env::new(4, 1, false);
    let original = env
        .arena
        .intern_bv_add(env.applications[0], env.applications[1])
        .unwrap();
    let reduced = env
        .arena
        .intern_bv_add(env.outputs[0], env.outputs[1])
        .unwrap();
    let root = env.equal([original, env.arguments[0][0]]);
    let reduced_root = env.equal([reduced, env.arguments[0][0]]);
    env.mapping
        .extend([(original, reduced), (root, reduced_root)]);
    env.roots.push(root);
    env.reduced_roots.push(reduced_root);
    assert!(env.run(Coverage::Eager).is_ok());
    let wrong = env
        .arena
        .intern_bv_subtract(env.outputs[0], env.outputs[1])
        .unwrap();
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == original)
        .unwrap()
        .1 = wrong;
    let reduced_root = env.equal([wrong, env.arguments[0][0]]);
    env.reduced_roots[1] = reduced_root;
    env.mapping
        .iter_mut()
        .find(|entry| entry.0 == root)
        .unwrap()
        .1 = reduced_root;
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::ChangedNode(original))
    );
}

#[test]
fn budget_and_cancel_are_typed_non_acceptances() {
    let env = Env::new(4, 1, false);
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        env.run_with(
            Coverage::Eager,
            CheckBudget {
                nodes: 0,
                pairs: u64::MAX
            },
            &control
        ),
        Err(CheckError::Incomplete(CheckOperation::OriginalTraversal))
    );
    assert_eq!(
        env.run_with(
            Coverage::Eager,
            CheckBudget {
                nodes: u64::MAX,
                pairs: 0
            },
            &control
        ),
        Err(CheckError::Incomplete(CheckOperation::PairCoverage))
    );
    let stopped = CheckControl::new(&CheckLimits::default());
    stopped
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    assert_eq!(
        env.run_with(Coverage::Eager, CheckBudget::unbounded(), &stopped),
        Err(CheckError::Stopped(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Steps
        )))
    );
}

#[test]
fn eager_counts_three_pairs_without_trusting_emitted_pair_tags() {
    let mut env = Env::new(4, 1, false);
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let IrKind::Ground(Operator::Apply(function)) =
        env.arena.view(env.applications[0]).unwrap().kind
    else {
        panic!()
    };
    let declaration = env.context.declare("third_input", &[], sort).unwrap();
    env.declarations.push(declaration);
    let argument = env
        .arena
        .intern_application(declaration, &[], sort, &[])
        .unwrap();
    let application = env
        .arena
        .intern_application(function, &[sort], sort, &[argument])
        .unwrap();
    let declaration = env.context.declare("third_output", &[], sort).unwrap();
    let output = env
        .arena
        .intern_application(declaration, &[], sort, &[])
        .unwrap();
    let root = env.equal([env.applications[0], application]);
    let reduced = env.equal([env.outputs[0], output]);
    env.mapping
        .extend([(argument, argument), (application, output), (root, reduced)]);
    env.roots.push(root);
    env.reduced_roots.push(reduced);
    assert_eq!(
        env.run(Coverage::Eager),
        Err(CheckError::MissingPairs {
            expected: 3,
            actual: 1
        })
    );
    for side in 0..2 {
        let premise = env.equal([env.arguments[side][0], argument]);
        let lemma = env.implication(&[premise], [env.outputs[side], output]);
        env.lemmas.push(lemma);
    }
    assert_eq!(
        env.run(Coverage::Eager),
        Ok(CheckedReduction {
            applications: 3,
            lemmas: 3
        })
    );
}

#[test]
fn reduction_node_budget_is_per_invocation_and_refuses_at_exact_bound() {
    let env = Env::new(4, 3, false);
    let control = CheckControl::new(&CheckLimits::default());
    let budget = |nodes| CheckBudget {
        nodes,
        pairs: u64::MAX,
    };
    let mut low = 0;
    let mut high = 4096;
    assert!(env
        .run_with(Coverage::Eager, budget(high), &control)
        .is_ok());
    while low < high {
        let middle = low + (high - low) / 2;
        if env
            .run_with(Coverage::Eager, budget(middle), &control)
            .is_ok()
        {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    assert!(low > 0);
    let expected = CheckedReduction {
        applications: 2,
        lemmas: 1,
    };
    assert_eq!(
        env.run_with(Coverage::Eager, budget(low), &control),
        Ok(expected)
    );
    assert_eq!(
        env.run_with(Coverage::Eager, budget(low), &control),
        Ok(expected)
    );
    assert!(matches!(
        env.run_with(Coverage::Eager, budget(low - 1), &control),
        Err(CheckError::Incomplete(_))
    ));
}

#[test]
fn reduction_node_budget_matches_the_independent_visit_count() {
    let env = Env::new(4, 3, false);
    let control = CheckControl::new(&CheckLimits::default());
    // Traversal: 33; binding: 30; lemma: 10; eager coverage: 3.
    let visits = 76;
    let expected = CheckedReduction {
        applications: 2,
        lemmas: 1,
    };
    for _ in 0..2 {
        assert_eq!(
            env.run_with(
                Coverage::Eager,
                CheckBudget {
                    nodes: visits,
                    pairs: 1
                },
                &control
            ),
            Ok(expected)
        );
    }
    assert_eq!(
        env.run_with(
            Coverage::Eager,
            CheckBudget {
                nodes: visits - 1,
                pairs: 1
            },
            &control
        ),
        Err(CheckError::Incomplete(CheckOperation::PairCoverage))
    );
}

mod arithmetic_checks {
    use crate::certify::uf_bv::{ArithmeticLemma, ArithmeticSchema};
    use crate::engine::ir::{BvComparison, BvKind};
    use crate::engine::uf_bv::*;
    use crate::query::CheckLimits;

    struct Fixture {
        context: Context,
        arena: IrArena,
        declarations: Vec<Declaration>,
        original_roots: Vec<IrId>,
        reduced_roots: Vec<IrId>,
        mapping: HashMap<IrId, IrId>,
        application: arithmetic::Application,
    }

    impl Fixture {
        fn new(kind: BvKind, width: u32) -> Self {
            let mut context = Context::new();
            let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
            let word = arena.intern_bv_sort(&mut context, width).unwrap();
            let declarations: Vec<_> = ["x", "y", "unused"]
                .map(|name| context.declare(name, &[], word).unwrap())
                .into();
            let [left, right] = [0, 1].map(|index| {
                arena
                    .intern_bv_variable(&context, declarations[index])
                    .unwrap()
            });
            let source = match kind {
                BvKind::Multiply => arena.intern_bv_multiply(left, right),
                BvKind::Udiv => arena.intern_bv_udiv(left, right),
                BvKind::Urem => arena.intern_bv_urem(left, right),
                BvKind::Sdiv => arena.intern_bv_sdiv(left, right),
                BvKind::Srem => arena.intern_bv_srem(left, right),
                _ => unreachable!(),
            }
            .unwrap();
            let fresh = context.declare("result", &[], word).unwrap();
            let result = arena.intern_bv_variable(&context, fresh).unwrap();
            let root = arena.intern_bv_equal(source, left).unwrap();
            let reduced = arena.intern_bv_equal(result, left).unwrap();
            Self {
                context,
                arena,
                declarations,
                original_roots: vec![root],
                reduced_roots: vec![reduced],
                mapping: [
                    (left, left),
                    (right, right),
                    (source, result),
                    (root, reduced),
                ]
                .into(),
                application: arithmetic::Application {
                    source,
                    kind,
                    width,
                    arguments: [left, right],
                    result,
                },
            }
        }

        fn lemma(&mut self, schema: ArithmeticSchema<IrId>) -> ArithmeticLemma<IrId> {
            let node = arithmetic::lemma_node(
                &mut self.context,
                &mut self.arena,
                &self.application,
                &self.mapping,
                &schema,
            )
            .unwrap();
            ArithmeticLemma {
                source: self.application.source,
                schema,
                node,
            }
        }

        fn check(
            &self,
            lemmas: &[ArithmeticLemma<IrId>],
            congruence: &[IrId],
        ) -> Result<AcceptedArithmetic<IrId>, Error> {
            let mapping: Vec<_> = self.mapping.iter().map(|(&x, &y)| (x, y)).collect();
            let (_, accepted) = check_arithmetic_reduction(
                &self.context,
                &self.arena,
                Reduction {
                    original_declarations: &self.declarations,
                    original_roots: &self.original_roots,
                    supplied_mapping: &mapping,
                    reduced_roots: &self.reduced_roots,
                    lemmas: congruence,
                    coverage: Coverage::Partial,
                },
                Arrays::none(),
                lemmas,
                CheckBudget::unbounded(),
                &CheckControl::new(&CheckLimits::default()),
            )?;
            Ok(accepted)
        }

        fn authorizes(&self, accepted: &AcceptedArithmetic<IrId>, roots: &[IrId]) -> bool {
            let mapping: Vec<_> = self.mapping.iter().map(|(&x, &y)| (x, y)).collect();
            accepted.authorizes(
                &self.context,
                &self.arena,
                &Reduction {
                    original_declarations: &self.declarations,
                    original_roots: &self.original_roots,
                    supplied_mapping: &mapping,
                    reduced_roots: &self.reduced_roots,
                    lemmas: &[],
                    coverage: Coverage::Partial,
                },
                &Arrays::none(),
                roots,
            )
        }

        fn replace_result(&mut self, result: IrId) {
            let root = self.original_roots[0];
            let reduced = self
                .arena
                .intern_bv_equal(result, self.application.arguments[0])
                .unwrap();
            self.mapping.insert(self.application.source, result);
            self.mapping.insert(root, reduced);
            self.reduced_roots[0] = reduced;
        }

        fn equal(&mut self, left: IrId, right: IrId) -> IrId {
            self.arena.intern_bv_equal(left, right).unwrap()
        }

        fn ground(&mut self, op: Operator, args: &[IrId]) -> IrId {
            self.arena
                .intern_ground(op, self.context.bool_sort(), args)
                .unwrap()
        }
    }

    fn value_schema(width: u32) -> ArithmeticSchema<IrId> {
        ArithmeticSchema::Value {
            left: Word::from_u64(width, 1),
            right: Word::from_u64(width, if width == 1 { 1 } else { 3 }),
        }
    }

    #[test]
    fn arithmetic_schemas_accept_exact_derivations_at_width_boundaries() {
        for width in [1, 2, 3, 4, 31, 32, 33, 64, 65, 127, 128, 255, 256] {
            for kind in [
                BvKind::Multiply,
                BvKind::Udiv,
                BvKind::Urem,
                BvKind::Sdiv,
                BvKind::Srem,
            ] {
                let mut fixture = Fixture::new(kind, width);
                let mut schemas = vec![ArithmeticSchema::Exact, value_schema(width)];
                if kind == BvKind::Udiv {
                    schemas.extend([
                        ArithmeticSchema::QuotientSign,
                        ArithmeticSchema::QuotientZero,
                    ]);
                }
                if kind == BvKind::Urem {
                    schemas.extend([
                        ArithmeticSchema::RemainderBounds,
                        ArithmeticSchema::RemainderStep,
                    ]);
                }
                if kind == BvKind::Multiply {
                    for side in 0..2 {
                        for value in 0..2 {
                            schemas.push(ArithmeticSchema::MultiplyUnit { side, value });
                        }
                    }
                    if width > 1 {
                        schemas.push(ArithmeticSchema::MultiplyLow { width: width - 1 });
                    }
                } else {
                    schemas.extend([ArithmeticSchema::One, ArithmeticSchema::Zero]);
                    if width > 1 && matches!(kind, BvKind::Udiv | BvKind::Urem) {
                        schemas.push(ArithmeticSchema::UnsignedNarrow { width: width - 1 });
                        schemas.push(ArithmeticSchema::UnsignedSplit { shift: width - 1 });
                    }
                }
                for schema in schemas {
                    let lemma = fixture.lemma(schema);
                    let accepted = fixture.check(std::slice::from_ref(&lemma), &[]).unwrap();
                    assert!(fixture.authorizes(&accepted, &[lemma.node]));
                    assert!(!fixture.authorizes(&accepted, &[]));
                }
            }
        }
    }

    #[test]
    fn arithmetic_value_requires_both_operands_and_ordered_constants() {
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let good = fixture.lemma(value_schema(4));
        let root: Vec<_> = fixture.arena.view(good.node).unwrap().arguments().collect();
        let guards: Vec<_> = fixture.arena.view(root[0]).unwrap().arguments().collect();
        for guard in guards {
            let mut bad = good.clone();
            bad.node = fixture.ground(Operator::Implies, &[guard, root[1]]);
            assert!(matches!(
                fixture.check(&[bad], &[]),
                Err(Error::Check(CheckError::ArithmeticSchema(0)))
            ));
        }
        let mut swapped = good.clone();
        swapped.schema = ArithmeticSchema::Value {
            left: Word::from_u64(4, 3),
            right: Word::from_u64(4, 1),
        };
        assert!(fixture.check(&[swapped], &[]).is_err());
        let mut wrong_width = good.clone();
        wrong_width.schema = value_schema(3);
        assert!(fixture.check(&[wrong_width], &[]).is_err());
        let [left, _] = fixture.application.arguments;
        let conclusion = fixture.equal(fixture.application.result, left);
        let mut wrong_result = good.clone();
        wrong_result.node = fixture.ground(Operator::Implies, &[root[0], conclusion]);
        assert!(fixture.check(&[wrong_result], &[]).is_err());
        let mut foreign = good.clone();
        foreign.source = left;
        assert!(fixture.check(&[foreign], &[]).is_err());
        assert!(fixture.check(&[good.clone(), good.clone()], &[]).is_err());
        assert!(fixture.check(&[good], &[]).is_ok());
    }

    #[test]
    fn arithmetic_unit_refuses_nonunits_and_invalid_positions() {
        let mut fixture = Fixture::new(BvKind::Multiply, 4);
        let good = fixture.lemma(ArithmeticSchema::MultiplyUnit { side: 0, value: 1 });
        for (side, value) in [(0, 2), (0, 255), (2, 1), (1, 1)] {
            let mut bad = good.clone();
            bad.schema = ArithmeticSchema::MultiplyUnit { side, value };
            assert!(fixture.check(&[bad], &[]).is_err());
        }
        // x = 2 => x * y = y is false at x = 2, y = 1; its exact formula is still refused.
        let [left, right] = fixture.application.arguments;
        let sort = fixture.arena.view(left).unwrap().sort;
        let two = fixture
            .arena
            .intern_bv_constant(sort, &[false, true])
            .unwrap();
        let guard = fixture.equal(left, two);
        let conclusion = fixture.equal(fixture.application.result, right);
        let mut nonunit = good.clone();
        nonunit.schema = ArithmeticSchema::MultiplyUnit { side: 0, value: 2 };
        nonunit.node = fixture.ground(Operator::Implies, &[guard, conclusion]);
        assert!(fixture.check(&[nonunit], &[]).is_err());
        let mut bad = good.clone();
        bad.node = fixture
            .arena
            .view(good.node)
            .unwrap()
            .arguments()
            .nth(1)
            .unwrap();
        assert!(fixture.check(&[bad], &[]).is_err());
        let mut division = Fixture::new(BvKind::Udiv, 4);
        let mut bad = division.lemma(ArithmeticSchema::One);
        bad.schema = ArithmeticSchema::MultiplyUnit { side: 0, value: 1 };
        assert!(division.check(&[bad], &[]).is_err());
    }

    #[test]
    fn arithmetic_one_and_zero_dispatch_from_original_operator() {
        for kind in [BvKind::Udiv, BvKind::Urem, BvKind::Sdiv, BvKind::Srem] {
            let mut fixture = Fixture::new(kind, 4);
            let [_, right] = fixture.application.arguments;
            for schema in [ArithmeticSchema::One, ArithmeticSchema::Zero] {
                let good = fixture.lemma(schema);
                let args: Vec<_> = fixture.arena.view(good.node).unwrap().arguments().collect();
                let conclusion = fixture.equal(fixture.application.result, right);
                let mut bad = good.clone();
                bad.node = fixture.ground(Operator::Implies, &[args[0], conclusion]);
                assert!(fixture.check(&[bad], &[]).is_err());
                let mut unguarded = good.clone();
                unguarded.node = args[1];
                assert!(fixture.check(&[unguarded], &[]).is_err());
                assert!(fixture.check(&[good], &[]).is_ok());
            }
        }
    }

    #[test]
    fn arithmetic_low_prefix_refuses_high_extracts_ranges_and_division() {
        let mut fixture = Fixture::new(BvKind::Multiply, 8);
        let good = fixture.lemma(ArithmeticSchema::MultiplyLow { width: 4 });
        for width in [0, 8, 9] {
            let mut bad = good.clone();
            bad.schema = ArithmeticSchema::MultiplyLow { width };
            assert!(fixture.check(&[bad], &[]).is_err());
        }
        let args: Vec<_> = fixture.arena.view(good.node).unwrap().arguments().collect();
        let high = fixture
            .arena
            .intern_bv_extract(&mut fixture.context, fixture.application.result, 7, 4)
            .unwrap();
        let mut bad = good.clone();
        bad.node = fixture.equal(high, args[1]);
        assert!(fixture.check(&[bad], &[]).is_err());
        let mut division = Fixture::new(BvKind::Udiv, 8);
        let mut bad = division.lemma(ArithmeticSchema::Exact);
        bad.schema = ArithmeticSchema::MultiplyLow { width: 4 };
        assert!(division.check(&[bad], &[]).is_err());
        assert!(fixture.check(&[good], &[]).is_ok());
    }

    #[test]
    fn quotient_order_requires_two_divisions_by_the_same_divisor() {
        for (kind, same) in [
            (BvKind::Udiv, true),
            (BvKind::Urem, true),
            (BvKind::Udiv, false),
        ] {
            let mut fixture = Fixture::new(BvKind::Udiv, 4);
            let [x, y] = fixture.application.arguments;
            let divisor = if same { y } else { x };
            let peer = match kind {
                BvKind::Udiv => fixture.arena.intern_bv_udiv(y, divisor),
                _ => fixture.arena.intern_bv_urem(y, divisor),
            }
            .unwrap();
            let sort = fixture.arena.view(peer).unwrap().sort;
            let fresh = fixture.context.declare("peer", &[], sort).unwrap();
            let result = fixture
                .arena
                .intern_bv_variable(&fixture.context, fresh)
                .unwrap();
            let root = fixture.equal(peer, x);
            let reduced = fixture.equal(result, x);
            fixture.original_roots.push(root);
            fixture.reduced_roots.push(reduced);
            fixture.mapping.insert(peer, result);
            fixture.mapping.insert(root, reduced);
            assert!(fixture.check(&[], &[]).is_ok());
            let mut lemma = fixture.lemma(ArithmeticSchema::QuotientOrder { peer });
            assert_eq!(
                fixture.check(std::slice::from_ref(&lemma), &[]).is_ok(),
                same && kind == BvKind::Udiv
            );
            lemma.schema = ArithmeticSchema::QuotientOrder { peer: x };
            assert!(fixture.check(&[lemma], &[]).is_err());
        }
    }

    #[test]
    fn quotient_sign_requires_a_divisor_above_one() {
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let mut bad = fixture.lemma(ArithmeticSchema::QuotientSign);
        let args: Vec<_> = fixture.arena.view(bad.node).unwrap().arguments().collect();
        bad.node = args[1];
        assert!(!holds(&fixture, bad.node, [8, 1, 8]));
        assert!(!holds(&fixture, bad.node, [8, 0, 15]));
        assert!(fixture.check(&[bad], &[]).is_err());
    }

    #[test]
    fn remainder_step_requires_a_divisor_that_fits() {
        let mut fixture = Fixture::new(BvKind::Urem, 4);
        let mut bad = fixture.lemma(ArithmeticSchema::RemainderStep);
        let args: Vec<_> = fixture.arena.view(bad.node).unwrap().arguments().collect();
        bad.node = args[1];
        // At 2 mod 15 the wrapped difference is 3 and cannot replace 2.
        assert!(!holds(&fixture, bad.node, [2, 15, 2]));
        assert!(fixture.check(&[bad], &[]).is_err());
    }

    #[test]
    fn unsigned_split_requires_the_matching_divisor_and_slice() {
        for kind in [BvKind::Udiv, BvKind::Urem] {
            let mut fixture = Fixture::new(kind, 8);
            let good = fixture.lemma(ArithmeticSchema::UnsignedSplit { shift: 3 });
            let args: Vec<_> = fixture.arena.view(good.node).unwrap().arguments().collect();
            let mut bad = good.clone();
            bad.node = args[1];
            assert!(fixture.check(&[bad], &[]).is_err());
            for shift in [0, 4, 8, 9] {
                let mut bad = good.clone();
                bad.schema = ArithmeticSchema::UnsignedSplit { shift };
                assert!(fixture.check(&[bad], &[]).is_err());
            }
            let other = fixture.lemma(ArithmeticSchema::UnsignedSplit { shift: 2 });
            let rhs = fixture
                .arena
                .view(other.node)
                .unwrap()
                .arguments()
                .nth(1)
                .unwrap();
            let mut bad = good.clone();
            bad.node = fixture.ground(Operator::Implies, &[args[0], rhs]);
            assert!(fixture.check(&[bad], &[]).is_err());
            assert!(fixture.check(&[good], &[]).is_ok());
        }
    }

    #[test]
    fn arithmetic_unsigned_narrow_requires_each_guard_and_refuses_signed_operations() {
        for kind in [BvKind::Udiv, BvKind::Urem] {
            let mut fixture = Fixture::new(kind, 8);
            let good = fixture.lemma(ArithmeticSchema::UnsignedNarrow { width: 4 });
            let args: Vec<_> = fixture.arena.view(good.node).unwrap().arguments().collect();
            let guard: Vec<_> = fixture.arena.view(args[0]).unwrap().arguments().collect();
            let fit: Vec<_> = fixture.arena.view(guard[0]).unwrap().arguments().collect();
            for omitted in 0..3 {
                let guards: Vec<_> = [fit[0], fit[1], guard[1]]
                    .into_iter()
                    .enumerate()
                    .filter_map(|(i, node)| (i != omitted).then_some(node))
                    .collect();
                let antecedent = fixture.ground(Operator::And, &guards);
                let mut bad = good.clone();
                bad.node = fixture.ground(Operator::Implies, &[antecedent, args[1]]);
                assert!(fixture.check(&[bad], &[]).is_err());
            }
            for width in [0, 8, 9] {
                let mut bad = good.clone();
                bad.schema = ArithmeticSchema::UnsignedNarrow { width };
                assert!(fixture.check(&[bad], &[]).is_err());
            }
            assert!(fixture.check(&[good], &[]).is_ok());
        }
        for kind in [BvKind::Sdiv, BvKind::Srem, BvKind::Multiply] {
            let mut fixture = Fixture::new(kind, 8);
            let mut bad = fixture.lemma(ArithmeticSchema::Exact);
            bad.schema = ArithmeticSchema::UnsignedNarrow { width: 4 };
            assert!(fixture.check(&[bad], &[]).is_err());
        }
    }

    #[test]
    fn arithmetic_exact_binds_order_and_result() {
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let good = fixture.lemma(ArithmeticSchema::Exact);
        let [left, right] = fixture.application.arguments;
        let swapped = fixture.arena.intern_bv_udiv(right, left).unwrap();
        let mut bad = good.clone();
        bad.node = fixture.equal(fixture.application.result, swapped);
        assert!(fixture.check(&[bad], &[]).is_err());
        let mut bad = good.clone();
        bad.node = fixture.equal(left, fixture.application.source);
        assert!(fixture.check(&[bad], &[]).is_err());
        assert!(fixture.check(&[good], &[]).is_ok());
    }

    #[test]
    fn arithmetic_mapping_and_congruence_refuse_cross_kind_results_without_panicking() {
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let [left, _] = fixture.application.arguments;
        let guard = fixture.equal(left, left);
        let conclusion = fixture.equal(fixture.application.result, fixture.application.result);
        let congruence = fixture.ground(Operator::Implies, &[guard, conclusion]);
        assert!(matches!(
            fixture.check(&[], &[congruence]),
            Err(Error::Check(CheckError::MalformedLemma(0)))
        ));
        let original_result = fixture.mapping[&fixture.application.source];
        fixture.replace_result(left);
        assert!(matches!(
            fixture.check(&[], &[]),
            Err(Error::Check(CheckError::OriginalDeclarationReused(_)))
        ));
        let sort = fixture.arena.view(left).unwrap().sort;
        let unused = fixture
            .arena
            .intern_application(fixture.declarations[2], &[], sort, &[])
            .unwrap();
        fixture.replace_result(unused);
        assert!(matches!(
            fixture.check(&[], &[]),
            Err(Error::Check(CheckError::OriginalDeclarationReused(_)))
        ));
        fixture.replace_result(original_result);
        assert!(fixture.check(&[], &[]).is_ok());
    }

    #[test]
    fn arithmetic_authorization_refuses_sibling_query_and_changed_mapping() {
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let lemma = fixture.lemma(value_schema(4));
        let accepted = fixture.check(std::slice::from_ref(&lemma), &[]).unwrap();
        assert!(fixture.authorizes(&accepted, &[lemma.node]));
        fixture.original_roots.push(fixture.original_roots[0]);
        assert!(!fixture.authorizes(&accepted, &[lemma.node]));
        fixture.original_roots.pop();
        fixture
            .mapping
            .insert(fixture.application.source, fixture.application.arguments[0]);
        assert!(!fixture.authorizes(&accepted, &[lemma.node]));
        fixture
            .mapping
            .insert(fixture.application.source, fixture.application.result);
        let sibling = Fixture::new(BvKind::Udiv, 4);
        assert!(!sibling.authorizes(&accepted, &[lemma.node]));
        assert!(fixture.authorizes(&accepted, &[lemma.node]));
    }

    #[test]
    fn arithmetic_refinement_decides_wide_unit_contradictions() {
        for width in [33, 64, 256] {
            for kind in [
                BvKind::Multiply,
                BvKind::Udiv,
                BvKind::Urem,
                BvKind::Sdiv,
                BvKind::Srem,
            ] {
                let mut fixture = Fixture::new(kind, width);
                let [left, right] = fixture.application.arguments;
                let sort = fixture.arena.view(left).unwrap().sort;
                let one = fixture.arena.intern_bv_constant(sort, &[true]).unwrap();
                let zero = fixture.arena.intern_bv_constant(sort, &[]).unwrap();
                let right_is_one = fixture.equal(right, one);
                let expected = if matches!(kind, BvKind::Urem | BvKind::Srem) {
                    zero
                } else {
                    left
                };
                let equal = fixture.equal(fixture.application.source, expected);
                let different = fixture.ground(Operator::Not, &[equal]);
                let roots = [right_is_one, different];
                let original = Original {
                    roots: &roots,
                    functions: &[],
                    declarations: &fixture.declarations,
                };
                let mut stats = Stats::default();
                let outcome = solve(
                    &mut fixture.context,
                    &mut fixture.arena,
                    &original,
                    &CheckControl::new(&CheckLimits::default()),
                    &Limits::public(),
                    &mut stats,
                )
                .unwrap();
                assert!(matches!(outcome, Outcome::Unsat));
                assert!(stats.rounds >= 2);
            }
        }
    }

    #[test]
    fn arithmetic_hidden_boolean_operand_is_projected_and_never_asserted() {
        let mut fixture = Fixture::new(BvKind::Multiply, 64);
        let boolean = fixture.context.bool_sort();
        let flag = fixture.context.declare("flag", &[], boolean).unwrap();
        let mut declarations = fixture.declarations.clone();
        declarations.push(flag);
        let flag = fixture
            .arena
            .intern_application(flag, &[], boolean, &[])
            .unwrap();
        let [left, _] = fixture.application.arguments;
        let sort = fixture.arena.view(left).unwrap().sort;
        let one = fixture.arena.intern_bv_constant(sort, &[true]).unwrap();
        let zero = fixture.arena.intern_bv_constant(sort, &[]).unwrap();
        let selector = fixture
            .arena
            .intern_ground(Operator::Ite, sort, &[flag, one, zero])
            .unwrap();
        let product = fixture.arena.intern_bv_multiply(selector, left).unwrap();
        // Only a true flag keeps a nonzero product; a flag asserted false would refute the query.
        let keeps = fixture.equal(product, left);
        let is_zero = fixture.equal(left, zero);
        let nonzero = fixture.ground(Operator::Not, &[is_zero]);
        let roots = [keeps, nonzero];
        let original = Original {
            roots: &roots,
            functions: &[],
            declarations: &declarations,
        };
        let outcome = solve(
            &mut fixture.context,
            &mut fixture.arena,
            &original,
            &CheckControl::new(&CheckLimits::default()),
            &Limits::public(),
            &mut Stats::default(),
        )
        .unwrap();
        assert!(matches!(outcome, Outcome::Sat { .. }));
    }

    #[test]
    fn arithmetic_terminal_receipt_refuses_changed_originals() {
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let falsity = fixture.ground(Operator::BoolConst(false), &[]);
        let truth = fixture.ground(Operator::BoolConst(true), &[]);
        let roots = [falsity];
        let original = Original {
            roots: &roots,
            functions: &[],
            declarations: &fixture.declarations,
        };
        let outcome = solve_certified_with_arrays(
            &mut fixture.context,
            &mut fixture.arena,
            &original,
            &[],
            &CheckControl::new(&CheckLimits::default()),
            &Limits::public(),
            &mut Stats::default(),
        )
        .unwrap();
        let CertifiedOutcome::Unsat(receipt) = outcome else {
            panic!("the false root has a checked refutation");
        };
        assert!(receipt.validates());
        assert!(receipt.matches(&roots, &fixture.declarations, fixture.arena.epoch()));
        assert!(!receipt.matches(&[truth], &fixture.declarations, fixture.arena.epoch()));
        assert!(!receipt.matches(&roots, &fixture.declarations[..1], fixture.arena.epoch()));
        assert!(!receipt.matches(
            &roots,
            &fixture.declarations,
            fixture.arena.epoch().wrapping_add(1)
        ));
    }

    #[test]
    fn arithmetic_schemas_refuse_their_exact_formula_over_another_operator() {
        // Each lemma is the schema's exact formula, built as for the operator the schema excludes.
        for (kind, schema) in [
            (BvKind::Udiv, ArithmeticSchema::MultiplyLow { width: 4 }),
            (BvKind::Srem, ArithmeticSchema::RemainderBounds),
            (BvKind::Srem, ArithmeticSchema::RemainderStep),
            (BvKind::Sdiv, ArithmeticSchema::QuotientSign),
            (BvKind::Urem, ArithmeticSchema::QuotientZero),
            (BvKind::Udiv, ArithmeticSchema::RemainderBounds),
            (BvKind::Sdiv, ArithmeticSchema::UnsignedNarrow { width: 4 }),
            (
                BvKind::Udiv,
                ArithmeticSchema::MultiplyUnit { side: 0, value: 1 },
            ),
            (BvKind::Multiply, ArithmeticSchema::One),
            (BvKind::Multiply, ArithmeticSchema::Zero),
        ] {
            let mut fixture = Fixture::new(kind, 8);
            let lemma = fixture.lemma(schema.clone());
            assert!(
                matches!(
                    fixture.check(&[lemma], &[]),
                    Err(Error::Check(CheckError::ArithmeticSchema(0)))
                ),
                "{kind:?} {schema:?}"
            );
        }
    }

    /// The low `width` bits, for a width of 1 to 64.
    fn low_mask(width: u32) -> u64 {
        u64::MAX >> (64 - width)
    }

    /// The reference meaning of the five operators at a width of at most 64, as SMT-LIB defines them.
    fn reference(kind: BvKind, width: u32, x: u64, y: u64) -> u64 {
        let mask = low_mask(width);
        let signed = |v: u64| (v << (64 - width)) as i64 >> (64 - width);
        let negative = x >> (width - 1) & 1 == 1;
        match kind {
            BvKind::Multiply => x.wrapping_mul(y) & mask,
            BvKind::Udiv if y == 0 => mask,
            BvKind::Udiv => x / y,
            BvKind::Urem if y == 0 => x,
            BvKind::Urem => x % y,
            BvKind::Sdiv if y == 0 => {
                if negative {
                    1
                } else {
                    mask
                }
            }
            BvKind::Sdiv => signed(x).wrapping_div(signed(y)) as u64 & mask,
            BvKind::Srem if y == 0 => x,
            BvKind::Srem => signed(x).wrapping_rem(signed(y)) as u64 & mask,
            _ => unreachable!(),
        }
    }

    /// Evaluates a lemma root with `x`, `y` and `z` assigned, by the reference meaning above.
    fn holds(fixture: &Fixture, node: IrId, [x, y, z]: [u64; 3]) -> bool {
        fn value(fixture: &Fixture, node: IrId, inputs: [u64; 3]) -> u64 {
            let [left, right] = fixture.application.arguments;
            let leaves = [left, right, fixture.application.result];
            if let Some(position) = leaves.iter().position(|&leaf| leaf == node) {
                return inputs[position];
            }
            let view = fixture.arena.view(node).unwrap();
            let arguments: Vec<_> = view.arguments().collect();
            let width = fixture.arena.bv_width(node).map_or(1, |width| width.get());
            let argument = |index: usize| value(fixture, arguments[index], inputs);
            match view.kind {
                IrKind::BitVector(BvKind::Constant(_)) => fixture
                    .arena
                    .bv_constant_bits(node)
                    .unwrap()
                    .iter()
                    .enumerate()
                    .fold(0, |bits, (index, &set)| bits | (u64::from(set) << index)),
                IrKind::BitVector(BvKind::Extract(high, low)) => {
                    argument(0) >> low & low_mask(high - low + 1)
                }
                IrKind::BitVector(BvKind::ZeroExtend(_)) => argument(0),
                IrKind::BitVector(BvKind::Subtract) => {
                    argument(0).wrapping_sub(argument(1)) & low_mask(width)
                }
                IrKind::BitVector(BvKind::BitSelect(index)) => argument(0) >> index & 1,
                IrKind::BitVector(BvKind::Compare(BvComparison::Ult)) => {
                    u64::from(argument(0) < argument(1))
                }
                IrKind::BitVector(BvKind::Compare(BvComparison::Ule)) => {
                    u64::from(argument(0) <= argument(1))
                }
                IrKind::BitVector(kind) => reference(kind, width, argument(0), argument(1)),
                IrKind::Ground(Operator::Equal) => u64::from(argument(0) == argument(1)),
                IrKind::Ground(Operator::Not) => 1 - argument(0),
                IrKind::Ground(Operator::And) => argument(0) & argument(1),
                IrKind::Ground(Operator::Implies) => {
                    u64::from(argument(0) == 0 || argument(1) == 1)
                }
                IrKind::Ground(Operator::Ite) => {
                    if argument(0) == 1 {
                        argument(1)
                    } else {
                        argument(2)
                    }
                }
                other => panic!("no reference meaning for {other:?}"),
            }
        }
        value(fixture, node, [x, y, z]) == 1
    }

    #[test]
    fn every_accepted_arithmetic_instance_holds_on_the_real_result_and_malformed_ones_fail() {
        // Every word at widths 1-4; at width 64, words around the unit, sign and half-width edges.
        let mut tables: Vec<(u32, Vec<u64>)> = (1..=4u32)
            .map(|width| (width, (0..1u64 << width).collect()))
            .collect();
        tables.push((
            64,
            vec![
                0,
                1,
                2,
                3,
                7,
                1 << 32,
                (1 << 32) - 1,
                i64::MAX as u64,
                1 << 63,
                u64::MAX - 1,
                u64::MAX,
                0x1234_5678_9abc_def0,
            ],
        ));
        for (width, words) in tables {
            for kind in [
                BvKind::Multiply,
                BvKind::Udiv,
                BvKind::Urem,
                BvKind::Sdiv,
                BvKind::Srem,
            ] {
                let mut fixture = Fixture::new(kind, width);
                let mut schemas = vec![ArithmeticSchema::Exact];
                if kind == BvKind::Udiv {
                    schemas.extend([
                        ArithmeticSchema::QuotientSign,
                        ArithmeticSchema::QuotientZero,
                    ]);
                }
                if kind == BvKind::Urem {
                    schemas.extend([
                        ArithmeticSchema::RemainderBounds,
                        ArithmeticSchema::RemainderStep,
                    ]);
                }
                for &a in &words {
                    for &b in &words {
                        schemas.push(ArithmeticSchema::Value {
                            left: Word::from_u64(width, a),
                            right: Word::from_u64(width, b),
                        });
                    }
                }
                if kind == BvKind::Multiply {
                    for side in 0..2 {
                        for value in 0..2 {
                            schemas.push(ArithmeticSchema::MultiplyUnit { side, value });
                        }
                    }
                    schemas.extend((1..width).map(|k| ArithmeticSchema::MultiplyLow { width: k }));
                } else {
                    schemas.extend([ArithmeticSchema::One, ArithmeticSchema::Zero]);
                    if matches!(kind, BvKind::Udiv | BvKind::Urem) {
                        schemas.extend(
                            (1..width).map(|k| ArithmeticSchema::UnsignedNarrow { width: k }),
                        );
                        schemas.extend(
                            (1..width).map(|shift| ArithmeticSchema::UnsignedSplit { shift }),
                        );
                    }
                }
                for schema in schemas {
                    let lemma = fixture.lemma(schema.clone());
                    assert!(fixture.check(std::slice::from_ref(&lemma), &[]).is_ok());
                    for &x in &words {
                        for &y in &words {
                            let z = reference(kind, width, x, y);
                            assert!(
                                holds(&fixture, lemma.node, [x, y, z]),
                                "{kind:?} w={width} {schema:?} x={x} y={y}"
                            );
                        }
                    }
                }
            }
        }
        // The design's malformed vectors, each false at its witness.
        let constant = |fixture: &mut Fixture, value: u64| {
            let sort = fixture.arena.view(fixture.application.result).unwrap().sort;
            let bits: Vec<_> = (0..fixture.application.width)
                .map(|bit| value >> bit & 1 == 1)
                .collect();
            fixture.arena.intern_bv_constant(sort, &bits).unwrap()
        };
        let implies = |fixture: &mut Fixture, guard, conclusion| {
            fixture.ground(Operator::Implies, &[guard, conclusion])
        };
        // A1: the value lemma without its left-operand equality.
        let mut fixture = Fixture::new(BvKind::Multiply, 4);
        let [x, y] = fixture.application.arguments;
        let z = fixture.application.result;
        let three = constant(&mut fixture, 3);
        let guard = fixture.equal(y, three);
        let conclusion = fixture.equal(z, three);
        let a1 = implies(&mut fixture, guard, conclusion);
        assert!(!holds(&fixture, a1, [2, 3, 6]));
        // A2: a multiply unit of 2.
        let two = constant(&mut fixture, 2);
        let guard = fixture.equal(x, two);
        let conclusion = fixture.equal(z, y);
        let a2 = implies(&mut fixture, guard, conclusion);
        assert!(!holds(&fixture, a2, [2, 1, 2]));
        // A3: remainder by one as the dividend.
        let mut fixture = Fixture::new(BvKind::Urem, 4);
        let [x, y] = fixture.application.arguments;
        let z = fixture.application.result;
        let one = constant(&mut fixture, 1);
        let guard = fixture.equal(y, one);
        let conclusion = fixture.equal(z, x);
        let a3 = implies(&mut fixture, guard, conclusion);
        assert!(!holds(&fixture, a3, [3, 1, 0]));
        // A4: a signed division by zero as all ones.
        let mut fixture = Fixture::new(BvKind::Sdiv, 4);
        let [_, y] = fixture.application.arguments;
        let z = fixture.application.result;
        let zero = constant(&mut fixture, 0);
        let all = constant(&mut fixture, 15);
        let guard = fixture.equal(y, zero);
        let conclusion = fixture.equal(z, all);
        let a4 = implies(&mut fixture, guard, conclusion);
        assert!(!holds(&fixture, a4, [8, 0, 1]));
        // A5: high instead of low extracts.
        let mut fixture = Fixture::new(BvKind::Multiply, 8);
        let [x, y] = fixture.application.arguments;
        let z = fixture.application.result;
        let [hx, hy, hz] = [x, y, z].map(|node| {
            fixture
                .arena
                .intern_bv_extract(&mut fixture.context, node, 7, 4)
                .unwrap()
        });
        let product = fixture.arena.intern_bv_multiply(hx, hy).unwrap();
        let a5 = fixture.equal(hz, product);
        assert!(!holds(&fixture, a5, [16, 2, 32]));
        // A6: narrowing without the dividend-fit guard.
        let mut fixture = Fixture::new(BvKind::Udiv, 8);
        let [x, y] = fixture.application.arguments;
        let z = fixture.application.result;
        let [lx, ly] = [x, y].map(|node| {
            fixture
                .arena
                .intern_bv_extract(&mut fixture.context, node, 3, 0)
                .unwrap()
        });
        let wide_y = fixture
            .arena
            .intern_bv_zero_extend(&mut fixture.context, ly, 4)
            .unwrap();
        let fits = fixture.equal(y, wide_y);
        let zero = constant(&mut fixture, 0);
        let is_zero = fixture.equal(y, zero);
        let nonzero = fixture.ground(Operator::Not, &[is_zero]);
        let guard = fixture.ground(Operator::And, &[fits, nonzero]);
        let narrow = fixture.arena.intern_bv_udiv(lx, ly).unwrap();
        let wide = fixture
            .arena
            .intern_bv_zero_extend(&mut fixture.context, narrow, 4)
            .unwrap();
        let conclusion = fixture.equal(z, wide);
        let a6 = implies(&mut fixture, guard, conclusion);
        assert!(!holds(&fixture, a6, [16, 2, 8]));
        // A7: the exact operation with its operands swapped.
        let mut fixture = Fixture::new(BvKind::Udiv, 4);
        let [x, y] = fixture.application.arguments;
        let z = fixture.application.result;
        let swapped = fixture.arena.intern_bv_udiv(y, x).unwrap();
        let a7 = fixture.equal(z, swapped);
        assert!(!holds(&fixture, a7, [6, 2, 3]));
    }
}
