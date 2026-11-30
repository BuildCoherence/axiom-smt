use super::super::tests::{budget, control};
use super::super::*;
use super::*;
use crate::engine::ir::IrArena;
use crate::term::Context;

struct Source {
    context: Context,
    arena: IrArena,
    sorts: FxHashMap<u32, Sort>,
    variables: FxHashMap<String, IrId>,
}

impl Source {
    fn new() -> Self {
        let context = Context::new();
        let arena = IrArena::try_new(context.bool_sort()).unwrap();
        Self {
            context,
            arena,
            sorts: FxHashMap::default(),
            variables: FxHashMap::default(),
        }
    }

    fn sort(&mut self, width: u32) -> Sort {
        *self
            .sorts
            .entry(width)
            .or_insert_with(|| self.arena.intern_bv_sort(&mut self.context, width).unwrap())
    }

    fn word(&mut self, name: &str, width: u32) -> IrId {
        let sort = self.sort(width);
        let declaration = self.context.declare(name, &[], sort).unwrap();
        let id = self
            .arena
            .intern_bv_variable(&self.context, declaration)
            .unwrap();
        self.variables.insert(name.to_owned(), id);
        id
    }

    fn boolean_variable(&mut self, name: &str) -> IrId {
        let sort = self.context.bool_sort();
        let declaration = self.context.declare(name, &[], sort).unwrap();
        self.arena
            .intern_application(declaration, &[], sort, &[])
            .unwrap()
    }

    fn constant(&mut self, value: u32, width: u32) -> IrId {
        let sort = self.sort(width);
        let bits = (0..width)
            .map(|bit| value & (1 << bit) != 0)
            .collect::<Vec<_>>();
        self.arena.intern_bv_constant(sort, &bits).unwrap()
    }

    fn boolean(&mut self, operator: Operator, arguments: &[IrId]) -> IrId {
        self.arena
            .intern_ground(operator, self.context.bool_sort(), arguments)
            .unwrap()
    }

    fn apply(&mut self, name: &str, arguments: &[IrId]) -> IrId {
        use BvComparison as C;
        use BvOverflow as O;
        match name {
            "bvneg" => {
                let width = self.arena.bv_width(arguments[0]).unwrap().get();
                let zero = self.constant(0, width);
                self.arena.intern_bv_subtract(zero, arguments[0]).unwrap()
            }
            "bvadd" => self
                .arena
                .intern_bv_add(arguments[0], arguments[1])
                .unwrap(),
            "bvsub" => self
                .arena
                .intern_bv_subtract(arguments[0], arguments[1])
                .unwrap(),
            "bvmul" => self
                .arena
                .intern_bv_multiply(arguments[0], arguments[1])
                .unwrap(),
            "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge" => {
                let comparison = match name {
                    "bvult" => C::Ult,
                    "bvule" => C::Ule,
                    "bvugt" => C::Ugt,
                    "bvuge" => C::Uge,
                    "bvslt" => C::Slt,
                    "bvsle" => C::Sle,
                    "bvsgt" => C::Sgt,
                    "bvsge" => C::Sge,
                    _ => unreachable!(),
                };
                self.arena
                    .intern_bv_compare(comparison, arguments[0], arguments[1])
                    .unwrap()
            }
            "bvnego" | "bvuaddo" | "bvsaddo" | "bvusubo" | "bvssubo" | "bvumulo" | "bvsmulo"
            | "bvsdivo" => {
                let overflow = match name {
                    "bvnego" => O::Nego,
                    "bvuaddo" => O::Uaddo,
                    "bvsaddo" => O::Saddo,
                    "bvusubo" => O::Usubo,
                    "bvssubo" => O::Ssubo,
                    "bvumulo" => O::Umulo,
                    "bvsmulo" => O::Smulo,
                    "bvsdivo" => O::Sdivo,
                    _ => unreachable!(),
                };
                self.arena.intern_bv_overflow(overflow, arguments).unwrap()
            }
            "=" | "equal" => {
                let mut result = None;
                for pair in arguments.windows(2) {
                    let equality = if self.arena.bv_width(pair[0]).is_ok() {
                        self.arena.intern_bv_equal(pair[0], pair[1]).unwrap()
                    } else {
                        self.boolean(Operator::Equal, pair)
                    };
                    result = Some(match result {
                        Some(left) => self.boolean(Operator::And, &[left, equality]),
                        None => equality,
                    });
                }
                result.unwrap()
            }
            "distinct" => {
                if self.arena.bv_width(arguments[0]).is_ok() {
                    self.arena.intern_bv_distinct(arguments).unwrap()
                } else {
                    self.boolean(Operator::Distinct, arguments)
                }
            }
            "not" => self.boolean(Operator::Not, arguments),
            "and" => self.boolean(Operator::And, arguments),
            "or" => self.boolean(Operator::Or, arguments),
            "xor" => self.boolean(Operator::Xor, arguments),
            "=>" | "implies" => self.boolean(Operator::Implies, arguments),
            "ite" => self.boolean(Operator::Ite, arguments),
            _ => panic!("unsupported fixture operator: {name}"),
        }
    }

    fn expression(&mut self, tokens: &[&str], position: &mut usize) -> IrId {
        let token = tokens[*position];
        *position += 1;
        if token != "(" {
            return self.variables[token];
        }
        let name = tokens[*position];
        *position += 1;
        if name == "_" {
            let value = tokens[*position]
                .strip_prefix("bv")
                .unwrap()
                .parse()
                .unwrap();
            let width = tokens[*position + 1].parse().unwrap();
            assert_eq!(tokens[*position + 2], ")");
            *position += 3;
            return self.constant(value, width);
        }
        let mut arguments = Vec::new();
        while tokens[*position] != ")" {
            arguments.push(self.expression(tokens, position));
        }
        *position += 1;
        self.apply(name, &arguments)
    }

    fn problem(&mut self, roots: &[IrId]) -> BvProblem {
        self.arena.freeze_bv_problem(roots).unwrap()
    }
}

fn formula_problem(variables: &str, formula: &str) -> BvProblem {
    let mut source = Source::new();
    for variable in variables.split_whitespace() {
        let (name, width) = variable.split_once(':').unwrap();
        source.word(name, width.parse().unwrap());
    }
    let text = formula.replace('(', " ( ").replace(')', " ) ");
    let tokens = text.split_whitespace().collect::<Vec<_>>();
    let mut position = 0;
    let root = source.expression(&tokens, &mut position);
    assert_eq!(position, tokens.len());
    source.problem(&[root])
}

fn compiled(problem: &BvProblem) -> CompiledBv {
    compile_bv(problem, &budget(), &control()).unwrap()
}

fn binding(compiled: &CompiledBv) -> Result<BindingCounts, BindingError> {
    check_binding(
        &compiled.problem,
        &compiled.manifest,
        &compiled.operations,
        &compiled.payload,
    )
}

fn reseal(compiled: &mut CompiledBv) {
    compiled.sealed_manifest = compiled.manifest.clone();
    compiled.sealed_operations = compiled.operations.clone();
    compiled.sealed_payload = compiled.payload.clone();
}

fn literal(payload: &BitBlast<u32>, wire: WireLit) -> SatLiteral {
    SatLiteral {
        variable: payload.var_of[wire.wire as usize],
        positive: !wire.negated,
    }
}

fn clauses(payload: &mut BitBlast<u32>) {
    let mut clauses = Vec::new();
    for (wire, kind) in payload.wires.iter().enumerate() {
        if let BitWire::And(left, right) = kind {
            let z = literal(
                payload,
                WireLit {
                    wire: wire as u32,
                    negated: false,
                },
            );
            let a = literal(payload, *left);
            let b = literal(payload, *right);
            let flip = |lit: SatLiteral| SatLiteral {
                positive: !lit.positive,
                ..lit
            };
            clauses.extend([
                vec![flip(z), a],
                vec![flip(z), b],
                vec![z, flip(a), flip(b)],
            ]);
        }
    }
    for root in &payload.roots {
        match root {
            BitRoot::True => {}
            BitRoot::False => clauses.push(Vec::new()),
            BitRoot::Wire(wire) => clauses.push(vec![literal(payload, *wire)]),
        }
    }
    payload.clauses = clauses.into();
}

fn set_projection(compiled: &mut CompiledBv, id: IrId, edges: Vec<AigLit>) {
    compiled
        .manifest
        .nodes
        .iter_mut()
        .find(|node| node.source == id)
        .unwrap()
        .edges = edges;
}

fn edges(compiled: &CompiledBv, id: IrId) -> Vec<AigLit> {
    compiled
        .manifest
        .nodes
        .iter()
        .find(|node| node.source == id)
        .unwrap()
        .edges
        .clone()
}

fn refresh_records_and_roots(compiled: &mut CompiledBv) {
    for record in &mut compiled.operations {
        let source = compiled
            .problem
            .nodes()
            .iter()
            .find(|node| node.id == record.source)
            .unwrap();
        record.operands = source
            .arguments
            .iter()
            .map(|id| {
                compiled
                    .manifest
                    .nodes
                    .iter()
                    .find(|node| node.source == *id)
                    .unwrap()
                    .edges
                    .iter()
                    .map(|&edge| wire_ref(edge, &compiled.payload).unwrap())
                    .collect()
            })
            .collect();
        record.result = compiled
            .manifest
            .nodes
            .iter()
            .find(|node| node.source == record.source)
            .unwrap()
            .edges
            .iter()
            .map(|&edge| wire_ref(edge, &compiled.payload).unwrap())
            .collect();
    }
    for (_, id, edge) in &mut compiled.manifest.roots {
        *edge = compiled
            .manifest
            .nodes
            .iter()
            .find(|node| node.source == *id)
            .unwrap()
            .edges[0];
    }
    for (atom, edge) in &mut compiled.manifest.atoms {
        let kind = compiled
            .problem
            .atoms()
            .iter()
            .find(|(id, _)| id == atom)
            .unwrap()
            .1;
        let id = match kind {
            AtomKind::Boolean(id) => id,
            AtomKind::Equality(left, right) => {
                compiled
                    .problem
                    .nodes()
                    .iter()
                    .find(|node| {
                        node.kind == IrKind::Ground(Operator::Equal)
                            && (node.arguments.as_ref() == [left, right]
                                || node.arguments.as_ref() == [right, left])
                    })
                    .unwrap()
                    .id
            }
        };
        *edge = compiled
            .manifest
            .nodes
            .iter()
            .find(|node| node.source == id)
            .unwrap()
            .edges[0];
    }
    compiled.payload.roots = compiled
        .manifest
        .roots
        .iter()
        .map(|(_, _, edge)| wire_ref(*edge, &compiled.payload).unwrap())
        .collect();
    clauses(&mut compiled.payload);
}

fn refused(compiled: &CompiledBv, source: IrId, defect: BindingDefect) {
    let expected = BindingError {
        source: Some(source),
        defect,
    };
    assert_eq!(binding(compiled), Err(expected));
    assert_eq!(compiled.manifest, compiled.sealed_manifest);
    assert_eq!(compiled.operations, compiled.sealed_operations);
    assert!(compiled.payload == compiled.sealed_payload);
    assert!(check_bit_blast(&compiled.payload).is_ok());
    assert_eq!(
        check_compiled(compiled, &control()),
        Err(ComposeError::BindingRejected(expected))
    );
}

#[test]
fn binding_visits_every_reference_formula_node() {
    let mut totals = BindingCounts::default();
    let mut formulas = 0;
    let mut kinds = std::collections::HashSet::new();
    for row in include_str!("../../../tests/fixtures/bv/formulas.tsv")
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#') && !line.starts_with("id\t"))
    {
        let columns = row.split('\t').collect::<Vec<_>>();
        let problem = formula_problem(columns[1], columns[2]);
        let compiled = compiled(&problem);
        let counts = binding(&compiled).unwrap();
        assert_eq!(counts.nodes, problem.nodes().len());
        assert_eq!(counts.records, compiled.operations.len());
        assert_eq!(counts.roots, problem.roots().len());
        for node in problem.nodes() {
            let name = match node_rule(node.id, node.kind).unwrap() {
                Rule::Constant => match node.kind {
                    IrKind::Ground(Operator::BoolConst(_)) => "boolean constant",
                    _ => "word constant",
                },
                Rule::Variable => "variable",
                Rule::Operation(name, _) => name,
            };
            kinds.insert(name);
        }
        totals.nodes += counts.nodes;
        totals.records += counts.records;
        totals.roots += counts.roots;
        formulas += 1;
    }
    assert_eq!(formulas, 490);
    assert!(totals.nodes > totals.records);
    assert_eq!(totals.roots, 490);
    eprintln!(
        "binding visits: formulas={formulas} nodes={} records={} roots={} unsupported=0 kinds={}",
        totals.nodes,
        totals.records,
        totals.roots,
        kinds.len()
    );
}

#[test]
fn constants_and_words_are_least_significant_first() {
    let mut source = Source::new();
    let constant = source.constant(0b1010, 4);
    let root = source.apply("equal", &[constant, constant]);
    let problem = source.problem(&[root]);
    let node = problem
        .nodes()
        .iter()
        .find(|node| node.id == constant)
        .unwrap();
    assert_eq!(
        node.constant.as_deref(),
        Some([false, true, false, true].as_slice())
    );
    let compiled = compiled(&problem);
    assert_eq!(
        edges(&compiled, constant),
        [AigLit::FALSE, AigLit::TRUE, AigLit::FALSE, AigLit::TRUE]
    );
    assert!(binding(&compiled).is_ok());
}

#[derive(Clone, Copy, Debug)]
enum Fault {
    DistinctConstants,
    ExchangedConstants,
    ConstantInput,
    VariableGate,
    SharedVariables,
    ReversedBits,
    WrongOperand,
    SwappedSubtract,
    SwappedLessThan,
    ComparisonOperator,
    RecordWidth,
    BitIndex,
    WrongRoot,
    RootPolarity,
    DroppedRoot,
    AddedRoot,
    MissingProjection,
    ForeignRecord,
}

const FAULTS: [Fault; 18] = [
    Fault::DistinctConstants,
    Fault::ExchangedConstants,
    Fault::ConstantInput,
    Fault::VariableGate,
    Fault::SharedVariables,
    Fault::ReversedBits,
    Fault::WrongOperand,
    Fault::SwappedSubtract,
    Fault::SwappedLessThan,
    Fault::ComparisonOperator,
    Fault::RecordWidth,
    Fault::BitIndex,
    Fault::WrongRoot,
    Fault::RootPolarity,
    Fault::DroppedRoot,
    Fault::AddedRoot,
    Fault::MissingProjection,
    Fault::ForeignRecord,
];

fn fault_case(fault: Fault) -> (CompiledBv, IrId, BindingDefect) {
    let mut source = Source::new();
    let (mut compiled, id, defect) = match fault {
        Fault::DistinctConstants | Fault::ExchangedConstants => {
            let width = if matches!(fault, Fault::DistinctConstants) {
                1
            } else {
                2
            };
            let a = source.constant(if width == 1 { 0 } else { 1 }, width);
            let b = source.constant(if width == 1 { 1 } else { 2 }, width);
            let root = source.apply("distinct", &[a, b]);
            let mut compiled = compiled(&source.problem(&[root]));
            if width == 1 {
                set_projection(&mut compiled, a, vec![AigLit::TRUE]);
                set_projection(&mut compiled, root, vec![AigLit::FALSE]);
            } else {
                let a_edges = edges(&compiled, a);
                let b_edges = edges(&compiled, b);
                set_projection(&mut compiled, a, b_edges);
                set_projection(&mut compiled, b, a_edges);
            }
            refresh_records_and_roots(&mut compiled);
            (compiled, a, BindingDefect::Constant)
        }
        Fault::ConstantInput => {
            let a = source.constant(0, 1);
            let b = source.word("x", 1);
            let root = source.apply("equal", &[a, b]);
            let mut compiled = compiled(&source.problem(&[root]));
            let b_edges = edges(&compiled, b);
            set_projection(&mut compiled, a, b_edges);
            set_projection(&mut compiled, root, vec![AigLit::TRUE]);
            refresh_records_and_roots(&mut compiled);
            (compiled, a, BindingDefect::Constant)
        }
        Fault::VariableGate => {
            let a = source.word("x", 1);
            let b = source.word("y", 1);
            let product = source.apply("bvmul", &[a, b]);
            let root = source.arena.intern_bv_bit_select(product, 0).unwrap();
            let mut compiled = compiled(&source.problem(&[root]));
            let product_edges = edges(&compiled, product);
            set_projection(&mut compiled, a, product_edges);
            refresh_records_and_roots(&mut compiled);
            (compiled, a, BindingDefect::VariableInput)
        }
        Fault::SharedVariables => {
            let a = source.word("x", 1);
            let b = source.word("y", 1);
            let root = source.apply("distinct", &[a, b]);
            let mut compiled = compiled(&source.problem(&[root]));
            let a_edges = edges(&compiled, a);
            set_projection(&mut compiled, b, a_edges);
            set_projection(&mut compiled, root, vec![AigLit::FALSE]);
            refresh_records_and_roots(&mut compiled);
            (compiled, b, BindingDefect::SharedInput)
        }
        Fault::ReversedBits => {
            let a = source.word("x", 2);
            let zero = source.constant(0, 2);
            let root = source.apply("equal", &[a, zero]);
            let mut compiled = compiled(&source.problem(&[root]));
            let mut bits = edges(&compiled, a);
            bits.reverse();
            set_projection(&mut compiled, a, bits);
            refresh_records_and_roots(&mut compiled);
            (compiled, a, BindingDefect::InputIdentity)
        }
        Fault::WrongOperand | Fault::SwappedSubtract | Fault::SwappedLessThan => {
            let a = source.word("x", 2);
            let b = source.word("y", 2);
            let operation = if matches!(fault, Fault::SwappedLessThan) {
                "bvult"
            } else {
                "bvsub"
            };
            let output = source.apply(operation, &[a, b]);
            let root = if operation == "bvsub" {
                let one = source.constant(1, 2);
                source.apply("equal", &[output, one])
            } else {
                output
            };
            let mut compiled = compiled(&source.problem(&[root]));
            let record = compiled
                .operations
                .iter_mut()
                .find(|record| record.source == output)
                .unwrap();
            if matches!(fault, Fault::WrongOperand) {
                record.operands[0] = record.operands[1].clone();
            } else {
                record.operands.swap(0, 1);
            }
            (compiled, output, BindingDefect::Operands)
        }
        Fault::ComparisonOperator | Fault::RecordWidth => {
            let a = source.constant(0, 2);
            let b = source.constant(1, 2);
            let output = source.apply("bvult", &[a, b]);
            let mut compiled = compiled(&source.problem(&[output]));
            let record = compiled
                .operations
                .iter_mut()
                .find(|record| record.source == output)
                .unwrap();
            let defect = if matches!(fault, Fault::ComparisonOperator) {
                record.operator = "bvslt";
                BindingDefect::Operator
            } else {
                record.width = 1;
                BindingDefect::OperationWidth
            };
            (compiled, output, defect)
        }
        Fault::BitIndex => {
            let word = source.word("x", 2);
            let output = source.arena.intern_bv_bit_select(word, 0).unwrap();
            let mut compiled = compiled(&source.problem(&[output]));
            compiled.operations[0].bit_index = Some(1);
            (compiled, output, BindingDefect::Parameter)
        }
        Fault::WrongRoot
        | Fault::RootPolarity
        | Fault::DroppedRoot
        | Fault::AddedRoot
        | Fault::MissingProjection
        | Fault::ForeignRecord => {
            let no = source.boolean(Operator::BoolConst(false), &[]);
            let root = source.boolean(Operator::Not, &[no]);
            let mut compiled = compiled(&source.problem(&[root]));
            let (id, defect) = match fault {
                Fault::WrongRoot => {
                    compiled.manifest.roots[0].2 = edges(&compiled, no)[0];
                    compiled.payload.roots[0] = BitRoot::False;
                    (root, BindingDefect::RootProjection)
                }
                Fault::RootPolarity => {
                    compiled.manifest.roots[0].2 = compiled.manifest.roots[0].2.negate();
                    compiled.payload.roots[0] = BitRoot::False;
                    (root, BindingDefect::RootProjection)
                }
                Fault::DroppedRoot => {
                    compiled.manifest.roots.clear();
                    compiled.payload.roots.clear();
                    (root, BindingDefect::RootCount)
                }
                Fault::AddedRoot => {
                    compiled.manifest.roots.push((1, no, AigLit::FALSE));
                    compiled.payload.roots.push(BitRoot::False);
                    (no, BindingDefect::RootCount)
                }
                Fault::MissingProjection => {
                    compiled.manifest.nodes.retain(|node| node.source != no);
                    (no, BindingDefect::MissingProjection)
                }
                Fault::ForeignRecord => {
                    let other = source.boolean(Operator::BoolConst(true), &[]);
                    let mut record = compiled.operations[0].clone();
                    record.source = other;
                    compiled.operations.push(record);
                    (other, BindingDefect::ExtraOperation)
                }
                _ => unreachable!(),
            };
            clauses(&mut compiled.payload);
            (compiled, id, defect)
        }
    };
    reseal(&mut compiled);
    (compiled, id, defect)
}

macro_rules! fault_test {
    ($name:ident, $fault:ident) => {
        #[test]
        fn $name() {
            let (compiled, source, defect) = fault_case(Fault::$fault);
            refused(&compiled, source, defect);
        }
    };
}

#[test]
fn distinct_constant_binding_is_rejected() {
    let (compiled, source, defect) = fault_case(Fault::DistinctConstants);
    refused(&compiled, source, defect);
}
fault_test!(exchanged_constant_bits_are_rejected, ExchangedConstants);
fault_test!(constant_input_binding_is_rejected, ConstantInput);
fault_test!(variable_gate_binding_is_rejected, VariableGate);
fault_test!(shared_variable_wire_is_rejected, SharedVariables);
fault_test!(reversed_variable_bits_are_rejected, ReversedBits);
fault_test!(wrong_child_word_is_rejected, WrongOperand);
fault_test!(swapped_subtraction_operands_are_rejected, SwappedSubtract);
fault_test!(
    swapped_unsigned_comparison_operands_are_rejected,
    SwappedLessThan
);
fault_test!(signed_comparison_name_is_rejected, ComparisonOperator);
fault_test!(changed_record_width_is_rejected, RecordWidth);
fault_test!(changed_selected_bit_index_is_rejected, BitIndex);
fault_test!(another_boolean_root_is_rejected, WrongRoot);
fault_test!(flipped_root_polarity_is_rejected, RootPolarity);
fault_test!(missing_asserted_root_is_rejected, DroppedRoot);
fault_test!(extra_asserted_root_is_rejected, AddedRoot);
fault_test!(missing_node_projection_is_rejected, MissingProjection);
fault_test!(record_for_unknown_term_is_rejected, ForeignRecord);

const OPERATIONS: [&str; 28] = [
    "bvadd", "bvsub", "bvmul", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt",
    "bvsge", "bvnego", "bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvumulo", "bvsmulo", "bvsdivo",
    "bit", "equal", "distinct", "not", "and", "or", "xor", "implies", "ite",
];

fn operation_case(name: &str) -> (CompiledBv, IrId) {
    let mut source = Source::new();
    let boolean = matches!(name, "not" | "and" | "or" | "xor" | "implies" | "ite");
    let a = if boolean {
        source.boolean_variable("p")
    } else {
        source.word("x", 2)
    };
    let b = if boolean {
        source.boolean_variable("q")
    } else {
        source.word("y", 2)
    };
    let output = match name {
        "bit" => source.arena.intern_bv_bit_select(a, 1).unwrap(),
        "bvnego" | "not" => source.apply(name, &[a]),
        "ite" => {
            let c = source.boolean_variable("r");
            source.apply(name, &[a, b, c])
        }
        _ => source.apply(name, &[a, b]),
    };
    let root = if source.arena.bv_width(output).is_ok() {
        let zero = source.constant(0, 2);
        source.apply("equal", &[output, zero])
    } else {
        output
    };
    let compiled = compiled(&source.problem(&[root]));
    assert!(binding(&compiled).is_ok(), "{name}");
    assert_eq!(
        compiled
            .operations
            .iter()
            .find(|record| record.source == output)
            .unwrap()
            .operator,
        name
    );
    (compiled, output)
}

fn removed_operation(name: &str) -> (CompiledBv, IrId) {
    let (mut compiled, id) = operation_case(name);
    compiled.operations.retain(|record| record.source != id);
    reseal(&mut compiled);
    (compiled, id)
}

macro_rules! missing_operation_test {
    ($test:ident, $name:literal) => {
        #[test]
        fn $test() {
            let (compiled, source) = removed_operation($name);
            refused(&compiled, source, BindingDefect::MissingOperation);
        }
    };
}

missing_operation_test!(missing_add_record_is_rejected, "bvadd");
missing_operation_test!(missing_subtract_record_is_rejected, "bvsub");
missing_operation_test!(missing_multiply_record_is_rejected, "bvmul");
missing_operation_test!(missing_ult_record_is_rejected, "bvult");
missing_operation_test!(missing_ule_record_is_rejected, "bvule");
missing_operation_test!(missing_ugt_record_is_rejected, "bvugt");
missing_operation_test!(missing_uge_record_is_rejected, "bvuge");
missing_operation_test!(missing_slt_record_is_rejected, "bvslt");
missing_operation_test!(missing_sle_record_is_rejected, "bvsle");
missing_operation_test!(missing_sgt_record_is_rejected, "bvsgt");
missing_operation_test!(missing_sge_record_is_rejected, "bvsge");
missing_operation_test!(missing_nego_record_is_rejected, "bvnego");
missing_operation_test!(missing_uaddo_record_is_rejected, "bvuaddo");
missing_operation_test!(missing_saddo_record_is_rejected, "bvsaddo");
missing_operation_test!(missing_usubo_record_is_rejected, "bvusubo");
missing_operation_test!(missing_ssubo_record_is_rejected, "bvssubo");
missing_operation_test!(missing_umulo_record_is_rejected, "bvumulo");
missing_operation_test!(missing_smulo_record_is_rejected, "bvsmulo");
missing_operation_test!(missing_sdivo_record_is_rejected, "bvsdivo");
missing_operation_test!(missing_bit_record_is_rejected, "bit");
missing_operation_test!(missing_equal_record_is_rejected, "equal");
missing_operation_test!(missing_distinct_record_is_rejected, "distinct");
missing_operation_test!(missing_not_record_is_rejected, "not");
missing_operation_test!(missing_and_record_is_rejected, "and");
missing_operation_test!(missing_or_record_is_rejected, "or");
missing_operation_test!(missing_xor_record_is_rejected, "xor");
missing_operation_test!(missing_implies_record_is_rejected, "implies");
missing_operation_test!(missing_ite_record_is_rejected, "ite");

#[test]
fn binding_negative_pipeline_evidence() {
    for fault in FAULTS {
        let (compiled, source, defect) = fault_case(fault);
        assert_eq!(compiled.manifest, compiled.sealed_manifest);
        assert_eq!(compiled.operations, compiled.sealed_operations);
        assert!(compiled.payload == compiled.sealed_payload);
        assert!(check_bit_blast(&compiled.payload).is_ok());
        eprintln!(
            "negative {fault:?}: source={source:?} binding={defect:?} pipeline={:?}",
            check_compiled(&compiled, &control())
        );
    }
    for name in OPERATIONS {
        let (compiled, source) = removed_operation(name);
        assert!(check_bit_blast(&compiled.payload).is_ok());
        eprintln!(
            "negative missing {name}: source={source:?} binding=MissingOperation pipeline={:?}",
            check_compiled(&compiled, &control())
        );
    }
}

fn simple_binding() -> (CompiledBv, IrId) {
    let mut source = Source::new();
    let word = source.word("x", 2);
    let zero = source.constant(0, 2);
    let root = source.apply("equal", &[word, zero]);
    (compiled(&source.problem(&[root])), word)
}

fn resealed_refusal(mut compiled: CompiledBv, source: IrId, defect: BindingDefect) {
    reseal(&mut compiled);
    refused(&compiled, source, defect);
}

#[test]
fn changed_source_epoch_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.epoch += 1;
    resealed_refusal(compiled, id, BindingDefect::Epoch);
}

#[test]
fn unknown_template_version_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.template_version = 2;
    resealed_refusal(compiled, id, BindingDefect::TemplateVersion);
}

#[test]
fn changed_source_width_table_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.widths[0].1 = 1;
    resealed_refusal(compiled, id, BindingDefect::Widths);
}

#[test]
fn duplicate_projection_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled
        .manifest
        .nodes
        .push(compiled.manifest.nodes[0].clone());
    resealed_refusal(compiled, id, BindingDefect::DuplicateProjection);
}

#[test]
fn projection_for_unknown_term_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let mut source = Source::new();
    let other = source.word("other", 2);
    let mut projection = compiled.manifest.nodes[0].clone();
    projection.source = other;
    compiled.manifest.nodes.push(projection);
    resealed_refusal(compiled, other, BindingDefect::ExtraProjection);
}

#[test]
fn changed_projection_sort_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.nodes[0].width = None;
    resealed_refusal(compiled, id, BindingDefect::ProjectionWidth);
}

#[test]
fn incomplete_projection_word_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.nodes[0].edges.pop();
    resealed_refusal(compiled, id, BindingDefect::ProjectionLength);
}

#[test]
fn duplicate_wire_identity_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.payload.identities[1] = compiled.payload.identities[0];
    resealed_refusal(compiled, id, BindingDefect::IdentityTable);
}

#[test]
fn constant_wire_identity_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.payload.identities[0] = 0;
    resealed_refusal(compiled, id, BindingDefect::IdentityTable);
}

#[test]
fn incomplete_wire_identity_table_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.payload.identities.pop();
    assert_eq!(
        binding(&compiled),
        Err(BindingError {
            source: Some(id),
            defect: BindingDefect::IdentityTable
        })
    );
}

#[test]
fn projection_outside_payload_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.nodes[0].edges[0] = AigLit::of(u32::MAX, false);
    resealed_refusal(compiled, id, BindingDefect::MissingWire);
}

#[test]
fn constant_variable_bit_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.nodes[0].edges[0] = AigLit::FALSE;
    resealed_refusal(compiled, id, BindingDefect::VariableInput);
}

#[test]
fn negated_variable_bit_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.nodes[0].edges[0] = compiled.manifest.nodes[0].edges[0].negate();
    resealed_refusal(compiled, id, BindingDefect::VariableInput);
}

#[test]
fn shared_bits_within_variable_are_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.nodes[0].edges[1] = compiled.manifest.nodes[0].edges[0];
    resealed_refusal(compiled, id, BindingDefect::SharedInput);
}

#[test]
fn unnamed_primary_input_is_rejected() {
    let (mut compiled, id) = simple_binding();
    let payload = &mut *compiled.payload;
    let identity = payload.identities.iter().copied().max().unwrap() + 1;
    payload.wires.push(BitWire::Input);
    payload.identities.push(identity);
    payload.var_of.push(payload.num_vars);
    payload.num_vars += 1;
    resealed_refusal(compiled, id, BindingDefect::ExtraInput);
}

#[test]
fn duplicate_operation_record_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let record = compiled.operations[0].clone();
    let id = record.source;
    compiled.operations.push(record);
    resealed_refusal(compiled, id, BindingDefect::DuplicateOperation);
}

#[test]
fn record_for_constant_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let id = compiled
        .problem
        .nodes()
        .iter()
        .find(|node| matches!(node.kind, IrKind::BitVector(BvKind::Constant(_))))
        .unwrap()
        .id;
    let mut record = compiled.operations[0].clone();
    record.source = id;
    compiled.operations.push(record);
    resealed_refusal(compiled, id, BindingDefect::ExtraOperation);
}

#[test]
fn record_for_variable_is_rejected() {
    let (mut compiled, id) = simple_binding();
    let mut record = compiled.operations[0].clone();
    record.source = id;
    compiled.operations.push(record);
    resealed_refusal(compiled, id, BindingDefect::ExtraOperation);
}

#[test]
fn unexpected_operation_parameter_is_rejected() {
    let (mut compiled, id) = operation_case("bvadd");
    compiled
        .operations
        .iter_mut()
        .find(|record| record.source == id)
        .unwrap()
        .bit_index = Some(0);
    resealed_refusal(compiled, id, BindingDefect::Parameter);
}

#[test]
fn missing_operand_word_is_rejected() {
    let (mut compiled, id) = operation_case("bvadd");
    compiled
        .operations
        .iter_mut()
        .find(|record| record.source == id)
        .unwrap()
        .operands
        .pop();
    resealed_refusal(compiled, id, BindingDefect::Operands);
}

#[test]
fn changed_operand_polarity_is_rejected() {
    let (mut compiled, id) = operation_case("bvadd");
    let record = compiled
        .operations
        .iter_mut()
        .find(|record| record.source == id)
        .unwrap();
    let BitRoot::Wire(wire) = &mut record.operands[0][0] else {
        panic!("input operand");
    };
    wire.negated = !wire.negated;
    resealed_refusal(compiled, id, BindingDefect::Operands);
}

#[test]
fn result_outside_term_projection_is_rejected() {
    let (mut compiled, id) = operation_case("not");
    let record = compiled
        .operations
        .iter_mut()
        .find(|record| record.source == id)
        .unwrap();
    let BitRoot::Wire(wire) = &mut record.result[0] else {
        panic!("variable result");
    };
    wire.negated = !wire.negated;
    resealed_refusal(compiled, id, BindingDefect::Result);
}

#[test]
fn changed_root_ordinal_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let id = compiled.manifest.roots[0].1;
    compiled.manifest.roots[0].0 += 1;
    resealed_refusal(compiled, id, BindingDefect::RootOccurrence);
}

#[test]
fn changed_root_source_is_rejected() {
    let (mut compiled, word) = simple_binding();
    let id = compiled.manifest.roots[0].1;
    compiled.manifest.roots[0].1 = word;
    resealed_refusal(compiled, id, BindingDefect::RootOccurrence);
}

#[test]
fn payload_root_outside_manifest_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let id = compiled.manifest.roots[0].1;
    let BitRoot::Wire(wire) = &mut compiled.payload.roots[0] else {
        panic!("symbolic equality");
    };
    wire.negated = !wire.negated;
    clauses(&mut compiled.payload);
    resealed_refusal(compiled, id, BindingDefect::PayloadRoots);
}

#[test]
fn payload_root_count_is_checked() {
    for extra in [false, true] {
        let (mut compiled, first) = simple_binding();
        let root = compiled.manifest.roots[0].1;
        let id = if extra { first } else { root };
        if extra {
            compiled.payload.roots.push(BitRoot::True);
        } else {
            compiled.payload.roots.clear();
        }
        clauses(&mut compiled.payload);
        resealed_refusal(compiled, id, BindingDefect::PayloadRoots);
    }
}

#[test]
fn missing_atom_binding_is_rejected() {
    let (mut compiled, id) = simple_binding();
    compiled.manifest.atoms.clear();
    resealed_refusal(compiled, id, BindingDefect::AtomCount);
}

#[test]
fn changed_atom_projection_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let id = compiled.manifest.roots[0].1;
    compiled.manifest.atoms[0].1 = compiled.manifest.atoms[0].1.negate();
    resealed_refusal(compiled, id, BindingDefect::Atom);
}

#[test]
fn changed_atom_identity_is_rejected() {
    let (mut compiled, _) = simple_binding();
    let id = compiled.manifest.roots[0].1;
    let mut source = Source::new();
    let term = source.boolean_variable("other");
    let problem = source.problem(&[term]);
    compiled.manifest.atoms[0].0 = problem.atoms()[0].0;
    resealed_refusal(compiled, id, BindingDefect::Atom);
}

#[test]
fn source_arguments_require_dependency_order() {
    let (compiled, _) = simple_binding();
    let mut nodes = compiled.problem.nodes().to_vec();
    nodes.reverse();
    let id = nodes[0].id;
    assert_eq!(
        source_order(nodes.iter().map(|node| (node.id, node.arguments.as_ref()))),
        Err(BindingError {
            source: Some(id),
            defect: BindingDefect::DependencyOrder
        })
    );
}

#[test]
fn duplicate_source_identity_is_rejected() {
    let (compiled, id) = simple_binding();
    let mut nodes = compiled.problem.nodes().to_vec();
    nodes.push(nodes[0].clone());
    assert_eq!(
        source_order(nodes.iter().map(|node| (node.id, node.arguments.as_ref()))),
        Err(BindingError {
            source: Some(id),
            defect: BindingDefect::DuplicateSource
        })
    );
}

#[test]
fn unsupported_source_kinds_are_typed_refusals() {
    let (compiled, id) = simple_binding();
    for kind in [
        IrKind::Bound(0),
        IrKind::Forall,
        IrKind::Exists,
        IrKind::StringRegLan(crate::engine::ir::StringRegLanKind::RegLanNone),
    ] {
        assert!(
            matches!(node_rule(id, kind), Err(BindingError { source: Some(source), defect: BindingDefect::UnsupportedKind }) if source == id)
        );
    }
    let node = compiled
        .problem
        .nodes()
        .iter()
        .find(|node| matches!(node.kind, IrKind::BitVector(BvKind::Constant(_))))
        .unwrap();
    assert_eq!(
        constant_values(node.id, node.kind, None),
        Err(BindingError {
            source: Some(node.id),
            defect: BindingDefect::Constant
        })
    );
    assert_eq!(
        constant_values(id, IrKind::Bound(0), None),
        Err(BindingError {
            source: Some(id),
            defect: BindingDefect::UnsupportedKind
        })
    );
}

#[test]
fn the_shift_kinds_keep_their_source_names() {
    let (_, id) = simple_binding();
    for (kind, name) in [
        (BvKind::Shl, "bvshl"),
        (BvKind::LShr, "bvlshr"),
        (BvKind::AShr, "bvashr"),
    ] {
        assert!(
            matches!(node_rule(id, IrKind::BitVector(kind)), Ok(Rule::Operation(actual, None)) if actual == name)
        );
    }
}

#[test]
fn the_division_kinds_keep_their_source_names() {
    let (_, id) = simple_binding();
    for (kind, name) in [
        (BvKind::Udiv, "bvudiv"),
        (BvKind::Urem, "bvurem"),
        (BvKind::Sdiv, "bvsdiv"),
        (BvKind::Srem, "bvsrem"),
        (BvKind::Smod, "bvsmod"),
    ] {
        assert!(
            matches!(node_rule(id, IrKind::BitVector(kind)), Ok(Rule::Operation(actual, None)) if actual == name)
        );
    }
}

#[test]
fn boolean_constant_values_are_literal_bits() {
    let (original, id) = simple_binding();
    assert!(binding(&original).is_ok());
    for value in [false, true] {
        assert_eq!(
            constant_values(id, IrKind::Ground(Operator::BoolConst(value)), None),
            Ok(vec![if value { BitRoot::True } else { BitRoot::False }])
        );
        let mut source = Source::new();
        let term = source.boolean(Operator::BoolConst(value), &[]);
        let mut compiled = compiled(&source.problem(&[term]));
        compiled.manifest.nodes[0].edges[0] = compiled.manifest.nodes[0].edges[0].negate();
        resealed_refusal(compiled, term, BindingDefect::Constant);
    }
}

#[test]
fn equality_atom_tracks_reversed_source_arguments() {
    let mut source = Source::new();
    let a = source.word("x", 2);
    let b = source.word("y", 2);
    let left = source.apply("equal", &[a, b]);
    let right = source.apply("equal", &[b, a]);
    let compiled = compiled(&source.problem(&[right, left, right]));
    assert_eq!(compiled.manifest.roots.len(), 3);
    assert_eq!(compiled.manifest.atoms.len(), 1);
    assert!(binding(&compiled).is_ok());
}

#[test]
fn empty_problem_has_empty_bindings() {
    let mut source = Source::new();
    let compiled = compiled(&source.problem(&[]));
    assert_eq!(binding(&compiled), Ok(BindingCounts::default()));
    assert!(matches!(
        check_compiled(&compiled, &control()),
        Ok(BvOutcome::Satisfiable(_))
    ));
}

#[test]
fn original_fault_problems_are_satisfiable() {
    for fault in FAULTS {
        let (bad, _, _) = fault_case(fault);
        let original = compiled(&bad.problem);
        assert!(
            matches!(
                check_compiled(&original, &control()),
                Ok(BvOutcome::Satisfiable(_))
            ),
            "{fault:?}"
        );
    }
    for name in OPERATIONS {
        let (bad, _) = removed_operation(name);
        let original = compiled(&bad.problem);
        assert!(
            matches!(
                check_compiled(&original, &control()),
                Ok(BvOutcome::Satisfiable(_))
            ),
            "{name}"
        );
    }
    eprintln!("fresh originals: 46 satisfiable, 0 refused");
}

#[test]
fn checking_entry_preserves_seal_refusals() {
    let (mut payload, _) = simple_binding();
    payload.payload.roots.clear();
    clauses(&mut payload.payload);
    assert!(check_bit_blast(&payload.payload).is_ok());
    assert_eq!(
        check_compiled(&payload, &control()),
        Err(ComposeError::PayloadChanged)
    );
    let (mut manifest, _) = simple_binding();
    manifest.manifest.nodes[0].edges.reverse();
    assert_eq!(
        check_compiled(&manifest, &control()),
        Err(ComposeError::ManifestChanged)
    );
    let (mut operations, _) = simple_binding();
    operations.operations.clear();
    assert_eq!(
        check_compiled(&operations, &control()),
        Err(ComposeError::OperationBindingChanged)
    );
}

#[test]
fn checked_terminals_accept_both_arithmetic_styles_for_wide_comparisons() {
    use crate::engine::aig::CircuitStyle;
    let foreign = formula_problem("z:8", "(= z z)");
    for width in [8, 65, 129] {
        for (comparison, opposite, reverse) in [
            ("bvule", "bvult", true),
            ("bvuge", "bvult", false),
            ("bvsle", "bvslt", true),
            ("bvsge", "bvslt", false),
        ] {
            let arguments = if reverse { "y x" } else { "x y" };
            let problem = formula_problem(
                &format!("x:{width} y:{width}"),
                &format!("(and ({comparison} x y) ({opposite} {arguments}))"),
            );
            for style in [CircuitStyle::Compact, CircuitStyle::Expanded] {
                let budget = budget();
                let limits = ComposeLimits {
                    circuit_style: style,
                    ..ComposeLimits::for_budget(&budget)
                };
                let (outcome, _) =
                    decide_bv_certified_with_limits(&problem, &budget, &limits, &control())
                        .unwrap();
                let CertifiedBvOutcome::Unsatisfiable(receipt) = outcome else {
                    panic!("{comparison} at width {width} with {style:?} did not certify UNSAT");
                };
                assert!(receipt.matches(&problem));
                assert!(!receipt.matches(&foreign));
            }
        }
    }
}
