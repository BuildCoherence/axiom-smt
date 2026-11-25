use super::tests::{budget, control};
use super::*;
use crate::engine::ir::IrArena;
use crate::term::Context;

fn implication() -> CompiledBv {
    let mut context = Context::new();
    let sort = context.bool_sort();
    let mut arena = IrArena::try_new(sort).unwrap();
    let p = context.declare("p", &[], sort).unwrap();
    let q = context.declare("q", &[], sort).unwrap();
    let p = arena.intern_application(p, &[], sort, &[]).unwrap();
    let q = arena.intern_application(q, &[], sort, &[]).unwrap();
    let root = arena
        .intern_ground(Operator::Implies, sort, &[p, q])
        .unwrap();
    let problem = arena.freeze_bv_problem(&[root]).unwrap();
    compile_bv(&problem, &budget(), &control()).unwrap()
}

fn reseal(compiled: &mut CompiledBv) {
    compiled.sealed_payload = compiled.payload.clone();
    compiled.sealed_manifest = compiled.manifest.clone();
    compiled.sealed_operations = compiled.operations.clone();
}

#[test]
fn consistently_permuted_variable_inputs_are_rejected() {
    let mut compiled = implication();
    let inputs: Vec<_> = compiled
        .payload
        .wires
        .iter()
        .enumerate()
        .filter_map(|(wire, kind)| (*kind == BitWire::Input).then_some(wire as u32))
        .collect();
    assert_eq!(inputs.len(), 2);
    let [left, right] = [inputs[0], inputs[1]];
    let swap = |wire| {
        if wire == left {
            right
        } else if wire == right {
            left
        } else {
            wire
        }
    };
    let edge_swap = |edge: AigLit| {
        let left_id = compiled.payload.identities[left as usize];
        let right_id = compiled.payload.identities[right as usize];
        let node = if edge.node() == left_id {
            right_id
        } else if edge.node() == right_id {
            left_id
        } else {
            edge.node()
        };
        AigLit::of(node, edge.negated())
    };
    for projection in &mut compiled.manifest.nodes {
        for edge in &mut projection.edges {
            *edge = edge_swap(*edge);
        }
    }
    for (_, _, edge) in &mut compiled.manifest.roots {
        *edge = edge_swap(*edge);
    }
    for (_, edge) in &mut compiled.manifest.atoms {
        *edge = edge_swap(*edge);
    }
    let bit_swap = |root: &mut BitRoot| {
        if let BitRoot::Wire(lit) = root {
            lit.wire = swap(lit.wire);
        }
    };
    for record in &mut compiled.operations {
        for bit in record
            .operands
            .iter_mut()
            .flatten()
            .chain(&mut record.result)
        {
            bit_swap(bit);
        }
    }
    for kind in &mut compiled.payload.wires {
        if let BitWire::And(a, b) = kind {
            a.wire = swap(a.wire);
            b.wire = swap(b.wire);
        }
    }
    for root in &mut compiled.payload.roots {
        bit_swap(root);
    }
    let [left_var, right_var] = [
        compiled.payload.var_of[left as usize],
        compiled.payload.var_of[right as usize],
    ];
    for literal in compiled.payload.clauses.iter_mut().flatten() {
        if literal.variable == left_var {
            literal.variable = right_var;
        } else if literal.variable == right_var {
            literal.variable = left_var;
        }
    }
    reseal(&mut compiled);
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    assert_eq!(
        check_operation_records(&compiled, &accepted, &control()),
        Ok(compiled.operations.len())
    );
    let source = compiled.problem.nodes()[0].id;
    assert_eq!(
        check_compiled(&compiled, &control()),
        Err(ComposeError::BindingRejected(binding::BindingError {
            source: Some(source),
            defect: binding::BindingDefect::InputIdentity,
        }))
    );
}

#[test]
fn opaque_node_labels_do_not_change_source_semantics() {
    let mut compiled = implication();
    let rename = |edge: AigLit| {
        AigLit::of(
            if edge.node() == 0 {
                0
            } else {
                edge.node() + 100
            },
            edge.negated(),
        )
    };
    for projection in &mut compiled.manifest.nodes {
        for edge in &mut projection.edges {
            *edge = rename(*edge);
        }
    }
    for (_, _, edge) in &mut compiled.manifest.roots {
        *edge = rename(*edge);
    }
    for (_, edge) in &mut compiled.manifest.atoms {
        *edge = rename(*edge);
    }
    for identity in &mut compiled.payload.identities {
        *identity += 100;
    }
    reseal(&mut compiled);
    assert_eq!(
        binding::check_binding(
            &compiled.problem,
            &compiled.manifest,
            &compiled.operations,
            &compiled.payload,
        )
        .unwrap()
        .nodes,
        compiled.problem.nodes().len()
    );
    assert!(matches!(
        check_compiled(&compiled, &control()),
        Ok(BvOutcome::Satisfiable(_))
    ));
}
