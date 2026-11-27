use std::time::Instant;

fn ancestry_memory_vmhwm_kb() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").expect("read /proc/self/status");
    status
        .lines()
        .find(|line| line.starts_with("VmHWM:"))
        .and_then(|line| line.split_whitespace().nth(1))
        .and_then(|kb| kb.parse().ok())
        .unwrap_or(0)
}

#[test]
#[ignore = "one measured process; launch with ANCESTRY_MEMORY_ROOT + ANCESTRY_MEMORY_FILE + ANCESTRY_MEMORY_MODE"]
fn ancestry_memory_measure() {
    let mode = std::env::var("ANCESTRY_MEMORY_MODE").unwrap_or_else(|_| "retained".into());
    let file = std::env::var("ANCESTRY_MEMORY_FILE").expect("ANCESTRY_MEMORY_FILE not set");
    // The extracted non-incremental QF_UF directory of the dataset.
    let root = std::env::var("ANCESTRY_MEMORY_ROOT").expect("ANCESTRY_MEMORY_ROOT not set");
    let path = format!("{root}/{file}");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {path}: {error:?}"));
    let wall_secs: u64 = std::env::var("ANCESTRY_MEMORY_WALL_SECS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(900);
    let solve_wall = std::time::Duration::from_secs(wall_secs);
    let t_setup = Instant::now();
    let (_session, snapshot, control) = prepared_script(&text);
    let dag = Dag::build(&snapshot, &control).expect("DAG build");
    if mode == "fresh" {
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).expect("encode");
        encoder.bind_certificate_nodes();
        let mut assumptions = encoder.solver.certificate.activation_prefix();
        assumptions.extend(encoder.assumption_lits());
        let t0 = Instant::now();
        let stop_at = t0 + solve_wall;
        let answer = encoder
            .solver
            .solve(&assumptions, &mut || Instant::now() >= stop_at);
        let solve_secs = t0.elapsed().as_secs_f64();
        let stats = encoder.solver.stats().clone();
        drop(encoder);
        eprintln!(
            "ANCESTRY_MEMORY fresh file={file} answer={:?} setup_s={:.4} solve_s={:.4} conflicts={} theory={} reductions={} vmhwm_kb={}",
            answer,
            t_setup.elapsed().as_secs_f64(),
            solve_secs,
            stats.conflicts,
            stats.theory_conflicts,
            stats.reductions,
            ancestry_memory_vmhwm_kb(),
        );
    } else {
        let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        let encode_t0 = Instant::now();
        encoder.encode(&control).expect("encode");
        encoder.bind_certificate_nodes();
        let encode_secs = encode_t0.elapsed().as_secs_f64();
        let mut assumptions = encoder.solver.certificate.activation_prefix();
        assumptions.extend(encoder.assumption_lits());
        let t0 = Instant::now();
        let stop_at = t0 + solve_wall;
        let answer = encoder
            .solver
            .solve(&assumptions, &mut || Instant::now() >= stop_at);
        let solve_secs = t0.elapsed().as_secs_f64();
        let stats = encoder.solver.stats().clone();
        let records = encoder
            .solver
            .certificate
            .structural_capture
            .introductions_mut_for_test()
            .len();
        let cap = &encoder.solver.certificate.structural_capture;
        let dead = cap.dead_records();
        let live = cap.live_store_records();
        let arts = cap.artifacts();
        let store = cap.ancestry_store_for_test();
        // Walk each root closure and count the distinct union independently.
        let mut sizes: Vec<usize> = Vec::with_capacity(arts.len());
        let mut union: crate::engine::hash::FxHashSet<u32> = Default::default();
        let mut total: u64 = 0;
        for art in arts.iter() {
            let mut count = 0usize;
            for id in art.ancestry.node_ids() {
                union.insert(id.raw());
                count += 1;
            }
            total += count as u64;
            sizes.push(count);
        }
        let mut sorted = sizes.clone();
        sorted.sort_unstable();
        let pct = |v: &mut [usize], p: usize| v.get(v.len() * p / 100).copied().unwrap_or(0);
        eprintln!(
            "ANCESTRY_MEMORY retained file={file} answer={:?} setup_s={:.4} encode_s={:.4} solve_s={:.4} conflicts={} theory={} reductions={} n_artifacts={} records={} dead={} live={} vmhwm_kb={}",
            answer,
            t_setup.elapsed().as_secs_f64(),
            encode_secs,
            solve_secs,
            stats.conflicts,
            stats.theory_conflicts,
            stats.reductions,
            arts.len(),
            records,
            dead,
            live,
            ancestry_memory_vmhwm_kb(),
        );
        eprintln!(
            "ANCESTRY_MEMORY store nodes={} capacity={} distinct_union={} total_reachable={} ratio={:.3} reachable_min={:?} p50={} p90={} p99={} max={:?}",
            store.node_count(),
            store.capacity(),
            union.len(),
            total,
            total as f64 / union.len().max(1) as f64,
            sorted.first().copied(),
            pct(&mut sorted, 50),
            pct(&mut sorted, 90),
            pct(&mut sorted, 99),
            sorted.last().copied(),
        );
        drop(encoder);
    }
}
