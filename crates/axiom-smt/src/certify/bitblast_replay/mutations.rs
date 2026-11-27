use super::*;

fn literal(variable: u32, positive: bool) -> SatLiteral {
    SatLiteral { variable, positive }
}

fn wire(wire: u32) -> WireLit {
    WireLit {
        wire,
        negated: false,
    }
}

fn fixture(false_roots: usize) -> BitBlast<u32> {
    let mut roots = vec![BitRoot::False; false_roots];
    roots.extend([BitRoot::Wire(wire(4)), BitRoot::Wire(wire(4))]);
    let mut clauses = Vec::new();
    for (gate, left, right) in [(4, 0, 1), (5, 2, 3)] {
        clauses.extend([
            vec![literal(gate, false), literal(left, true)],
            vec![literal(gate, false), literal(right, true)],
            vec![
                literal(gate, true),
                literal(left, false),
                literal(right, false),
            ],
        ]);
    }
    clauses.extend((0..false_roots).map(|_| Vec::new()));
    clauses.extend([vec![literal(4, true)], vec![literal(4, true)]]);
    BitBlast {
        wires: vec![
            BitWire::Input,
            BitWire::Input,
            BitWire::Input,
            BitWire::Input,
            BitWire::And(wire(0), wire(1)),
            BitWire::And(wire(2), wire(3)),
        ],
        identities: vec![11, 12, 13, 14, 15, 16],
        var_of: vec![0, 1, 2, 3, 4, 5],
        roots,
        clauses: clauses.into(),
        num_vars: 6,
    }
}

fn emit(
    directory: &Path,
    class: &str,
    payload: &BitBlast<u32>,
    must_accept: bool,
    control: &CheckControl,
) -> io::Result<()> {
    codec::poll(control)?;
    let result = check_bit_blast(payload);
    assert_eq!(result.is_ok(), must_accept, "mutation {class}");
    let path = record_batch(directory, payload, std::iter::empty(), control)?;
    let verdict = match result {
        Ok(_) => "accepted".to_owned(),
        Err(error) => format!("rejected:{error:?}"),
    };
    println!("mutation\t{class}\t{}\t{verdict}", path.display());
    Ok(())
}

#[test]
#[ignore]
fn record_fixed_gate_mutations() {
    let directory = PathBuf::from(std::env::var_os("BV_REPLAY_OUTPUT").expect("BV_REPLAY_OUTPUT"));
    let control = CheckControl::new(&CheckLimits::default());
    let original = fixture(3);
    emit(&directory, "original", &original, true, &control).unwrap();
    for position in [0, original.clauses.len() - 1, 7] {
        codec::poll(&control).unwrap();
        let insertion = if position == original.clauses.len() - 1 {
            original.clauses.len()
        } else {
            position
        };
        let mut payload = original.clone();
        payload.clauses.remove(position);
        emit(&directory, "missing-clause", &payload, false, &control).unwrap();
        let mut payload = original.clone();
        payload
            .clauses
            .insert(insertion, original.clauses[0].to_vec());
        emit(
            &directory,
            "duplicate-gate-clause",
            &payload,
            false,
            &control,
        )
        .unwrap();
        let mut payload = original.clone();
        payload.clauses.insert(
            insertion,
            vec![literal(0, true), literal(0, false), literal(1, true)],
        );
        emit(&directory, "tautological-clause", &payload, false, &control).unwrap();
        for variable in [original.num_vars, u32::MAX] {
            codec::poll(&control).unwrap();
            let mut payload = original.clone();
            payload
                .clauses
                .insert(insertion, vec![literal(variable, true)]);
            let class = if variable == u32::MAX {
                "literal-u32-max"
            } else {
                "literal-num-vars"
            };
            emit(&directory, class, &payload, false, &control).unwrap();
        }
    }
    for position in [0, original.clauses.len() - 1, 7] {
        codec::poll(&control).unwrap();
        for gate in [4, 5] {
            codec::poll(&control).unwrap();
            let clause_index = if gate == 4 { 0 } else { 3 };
            let other_index = if gate == 4 { 3 } else { 0 };
            let mut arranged = original.clone();
            let clause = arranged.clauses.remove(clause_index);
            arranged.clauses.insert(position, clause);
            let mut payload = arranged.clone();
            payload
                .clauses
                .replace(position, original.clauses[other_index].to_vec());
            emit(
                &directory,
                "cross-gate-displacement",
                &payload,
                false,
                &control,
            )
            .unwrap();
            let mut payload = arranged.clone();
            payload.clauses[position][0].positive = !payload.clauses[position][0].positive;
            emit(&directory, "clause-polarity", &payload, false, &control).unwrap();
            let BitWire::And(left, right) = original.wires[gate] else {
                unreachable!()
            };
            let mut payload = arranged.clone();
            payload.wires[gate] = BitWire::And(right, left);
            emit(&directory, "fanin-swap", &payload, true, &control).unwrap();
            let mut payload = arranged.clone();
            payload.wires[gate] = BitWire::And(
                WireLit {
                    negated: !left.negated,
                    ..left
                },
                right,
            );
            emit(&directory, "fanin-polarity", &payload, false, &control).unwrap();
            let mut payload = arranged.clone();
            payload.wires[gate] = BitWire::And(wire(if left.wire == 0 { 2 } else { 0 }), right);
            emit(&directory, "fanin-retarget", &payload, false, &control).unwrap();
            let mut payload = arranged.clone();
            payload.wires[gate] = BitWire::And(wire(original.num_vars), right);
            emit(&directory, "wire-range", &payload, false, &control).unwrap();
            let mut payload = arranged;
            payload.wires[gate] = BitWire::And(wire(u32::try_from(gate).unwrap()), right);
            emit(&directory, "wire-cycle", &payload, false, &control).unwrap();
        }
    }
    for count in 0..=2 {
        codec::poll(&control).unwrap();
        let payload = fixture(count);
        emit(
            &directory,
            "false-root-multiplicity",
            &payload,
            true,
            &control,
        )
        .unwrap();
        let mut extra = payload.clone();
        extra.clauses.insert(0, Vec::new());
        emit(&directory, "extra-empty-clause", &extra, false, &control).unwrap();
        if count > 0 {
            let mut missing = payload;
            missing.clauses.remove(6);
            emit(
                &directory,
                "missing-empty-clause",
                &missing,
                false,
                &control,
            )
            .unwrap();
        }
    }
    let mut payload = original.clone();
    payload.clauses.reverse();
    emit(&directory, "clause-order", &payload, true, &control).unwrap();
    let mut payload = original.clone();
    payload.var_of[1] = payload.var_of[0];
    emit(&directory, "variable-bijection", &payload, false, &control).unwrap();
    let mut payload = original.clone();
    payload.identities[1] = payload.identities[0];
    emit(
        &directory,
        "opaque-identity-duplicate",
        &payload,
        true,
        &control,
    )
    .unwrap();
    for position in [0, original.clauses.len() - 1] {
        codec::poll(&control).unwrap();
        let mut payload = original.clone();
        let repeated = payload.clauses[position][0];
        let mut row = payload.clauses[position].to_vec();
        row.extend([repeated, repeated]);
        payload.clauses.replace(position, row);
        emit(
            &directory,
            "raw-literal-duplicates",
            &payload,
            true,
            &control,
        )
        .unwrap();
    }
}

#[test]
fn codec_preserves_payload_and_parameterized_records() {
    let control = CheckControl::new(&CheckLimits::default());
    let payload = fixture(2);
    let mut bytes = Vec::new();
    codec::write_payload(&mut bytes, &payload, &control).unwrap();
    let read = codec::read_payload(&mut bytes.as_slice(), &control).unwrap();
    assert!(read == payload);
    for parameter in [
        BvParameter::None,
        BvParameter::Bit(u32::MAX),
        BvParameter::Count(19),
        BvParameter::Extract { high: 31, low: 7 },
    ] {
        codec::poll(&control).unwrap();
        let record = BvOpRecord {
            op: BvParameterizedOperation {
                kind: BvOpKind::Bv(BvOp::Extract),
                parameter,
            },
            width: 32,
            operands: vec![vec![BitRoot::True, BitRoot::False, BitRoot::Wire(wire(4))]],
            result: BvResult::Word(vec![BitRoot::Wire(WireLit {
                wire: u32::MAX,
                negated: true,
            })]),
            ident: u32::MAX,
        };
        let mut bytes = Vec::new();
        codec::write_record(&mut bytes, &record, &control).unwrap();
        let read = codec::read_record(&mut bytes.as_slice(), &control).unwrap();
        assert!(read == record);
    }
}
