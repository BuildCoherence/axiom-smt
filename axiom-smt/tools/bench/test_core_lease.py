#!/usr/bin/env python3
"""Tests for daemonless core leases: exclusivity, sibling pairing, crash release, density, fair share and holds."""

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

import core_lease as lease


TOOL = Path(__file__).with_name("core_lease.py")
GB = 10**9


def topology(cores=8, per_ccd=4):
    return {core: {"cpus": [core, core + cores], "ccd": core // per_ccd} for core in range(cores)}


def state(kind, worker, lease_id=None, **extra):
    return dict({"state": kind, "kind": kind, "worker": worker, "lease": lease_id or f"{worker}-{kind}"}, **extra)


def waiter(worker, since, kind="timed", threads=2):
    return {"id": f"{worker}-{since}", "kind": kind, "worker": worker, "since": since, "threads": threads,
            "expected_peak": 0}


def descendants(pid):
    children = {}
    for stat in Path("/proc").glob("[0-9]*/stat"):
        try:
            fields = stat.read_text().rsplit(")", 1)[1].split()
        except OSError:
            continue
        children.setdefault(int(fields[1]), []).append(int(stat.parent.name))
    found, pending = [], [pid]
    while pending:
        current = pending.pop()
        found.append(current)
        pending.extend(children.get(current, []))
    return found


def write_sysfs(root, cores):
    """A cpu topology tree for {core: (cpus, ccd)}."""
    for cpus, ccd in cores.values():
        for cpu in cpus:
            path = root / f"cpu{cpu}"
            (path / "topology").mkdir(parents=True)
            (path / "topology" / "thread_siblings_list").write_text(",".join(map(str, cpus)) + "\n")
            (path / "topology" / "physical_package_id").write_text("0\n")
            (path / "cache" / "index3").mkdir(parents=True)
            (path / "cache" / "index3" / "level").write_text("3\n")
            (path / "cache" / "index3" / "id").write_text(f"{ccd}\n")


class DecisionTests(unittest.TestCase):
    def test_timed_requests_leave_freed_cores_to_an_untimed_waiter_after_its_precedence_delay(self):
        cores = topology()
        states = {core: {"state": "free"} for core in cores}
        config = dict(lease.DEFAULT_POOL)
        now = 10_000.0
        request, build = waiter("a", now), waiter("b", now - lease.UNTIMED_PRECEDENCE_SECONDS, "untimed", threads=8)
        self.assertEqual(lease.timed_grant(request, states, [build, request], cores, config, now), [0])
        build["since"] -= 1
        self.assertIsNone(lease.timed_grant(request, states, [build, request], cores, config, now))
        self.assertEqual(lease.timed_grant(request, states, [request], cores, config, now), [0])

    def test_density_cap_limits_timed_runs_per_ccd(self):
        cores = topology()
        states = {core: {"state": "free"} for core in cores}
        states[0] = state("timed", "a", "l0")
        states[1] = state("timed", "b", "l1")
        request = waiter("c", 1)
        config = dict(lease.DEFAULT_POOL, density=2, timed_ccds=[0])
        self.assertIsNone(lease.timed_grant(request, states, [request], cores, config))
        config["density"] = 3
        self.assertIn(lease.timed_grant(request, states, [request], cores, config)[0], (2, 3))
        config["timed_ccds"] = None
        self.assertEqual(lease.timed_grant(request, states, [request], cores, config), [4])

    def test_fair_share_serves_the_least_served_worker_first_and_never_idles_a_slot(self):
        cores = topology()
        states = {core: {"state": "free"} for core in cores}
        for core in (0, 1, 2):
            states[core] = state("timed", "a", f"a{core}")
        config = dict(lease.DEFAULT_POOL, density=4, timed_ccds=[0])
        first, later = waiter("a", 1), waiter("b", 2)
        self.assertIsNone(lease.timed_grant(first, states, [first, later], cores, config))
        self.assertEqual(lease.timed_grant(later, states, [first, later], cores, config), [3])
        self.assertEqual(lease.timed_grant(first, states, [first], cores, config), [3])
        states = {core: {"state": "free"} for core in cores}
        for core, worker in ((0, "a"), (1, "b"), (2, "b"), (3, "b"), (4, "c"), (5, "c"), (6, "c")):
            states[core] = state("timed", worker, f"{worker}{core}")
        config["timed_ccds"] = None
        queue = [waiter("b", 1), waiter("c", 2)]
        self.assertEqual([lease.timed_grant(w, states, queue, cores, config) for w in queue], [[7], None])

    def test_share_stops_a_worker_while_others_wait_even_with_several_free_slots(self):
        cores = topology()
        states = {core: {"state": "free"} for core in cores}
        states[0] = state("timed", "a", "a0")
        states[1] = state("timed", "a", "a1")
        config = dict(lease.DEFAULT_POOL, density=2, timed_ccds=[0, 1])
        queue = [waiter("a", 1), waiter("a", 2), waiter("b", 3), waiter("c", 4)]
        granted = {w["id"]: lease.timed_grant(w, states, queue, cores, config) for w in queue}
        self.assertIsNone(granted["a-1"])
        self.assertIsNone(granted["a-2"])
        self.assertIsNotNone(granted["b-3"])
        self.assertIsNotNone(granted["c-4"])

    def test_a_run_pinned_to_a_full_ccd_waits_without_blocking_others(self):
        cores = topology()
        states = {core: {"state": "free"} for core in cores}
        states[4] = state("timed", "a", "a4")
        states[5] = state("timed", "a", "a5")
        config = dict(lease.DEFAULT_POOL, density=2)
        pinned = dict(waiter("b", 1), ccd=1)
        later = waiter("c", 2)
        self.assertIsNone(lease.timed_grant(pinned, states, [pinned, later], cores, config))
        self.assertEqual(lease.timed_grant(later, states, [pinned, later], cores, config), [0])
        pair = [dict(waiter("d", 3), ccd=0), dict(waiter("d", 4), ccd=0)]
        self.assertEqual([lease.timed_grant(w, states, pair, cores, config) for w in pair], [[0], [1]])
        with tempfile.TemporaryDirectory() as directory:
            pool = lease.Pool(directory, cores)
            lease.set_pool(pool, None, [0], None, None)
            with self.assertRaises(lease.LeaseError):
                lease.run(pool, "timed", "e", 2, 0, ["true"], 1, None, False, Path(directory) / "l", ccd=1)

    def test_untimed_takes_whole_free_cores_in_arrival_order(self):
        cores = topology()
        states = {core: {"state": "free"} for core in cores}
        states[0] = state("timed", "a")
        states[1] = state("hold", "gate")
        config = dict(lease.DEFAULT_POOL, untimed_ccds=[0])
        request = waiter("b", 1, "untimed", threads=4)
        self.assertEqual(lease.untimed_grant(request, states, [request], cores, config), [2, 3])
        earlier = waiter("c", 0, "untimed", threads=6)
        self.assertIsNone(lease.untimed_grant(request, states, [earlier, request], cores, config))
        config["untimed_ccds"] = None
        self.assertEqual(lease.untimed_grant(request, states, [request], cores, config), [4, 5])

    def test_admission_counts_the_floor_the_peak_and_what_running_leases_may_still_use(self):
        request = waiter("a", 1)
        request["expected_peak"] = 2 * GB
        states = {0: {"state": "free"}}
        self.assertTrue(lease.admitted(request, states, 42 * GB))
        self.assertFalse(lease.admitted(request, states, 42 * GB - 1))
        states[1] = state("timed", "b", "l1", expected_peak=10 * GB, current=4 * GB)
        self.assertFalse(lease.admitted(request, states, 47 * GB))
        self.assertTrue(lease.admitted(request, states, 48 * GB))
        states[2] = state("untimed", "c", "l2", expected_peak=3 * GB)
        states[3] = state("untimed", "c", "l2", expected_peak=3 * GB)
        self.assertTrue(lease.admitted(request, states, 51 * GB))
        self.assertFalse(lease.admitted(request, states, 51 * GB - 1))

    def test_admission_reserves_the_growth_of_the_largest_running_leases_only(self):
        states = {lease_id: state("timed", "a", lease_id, expected_peak=(lease_id + 1) * GB, current=GB // 2, since=0.0,
                                  limit=100)
                  for lease_id in range(lease.PEAKING_LEASES + 2)}
        largest = sorted(((lease_id + 1) * GB - GB // 2 for lease_id in states), reverse=True)[:lease.PEAKING_LEASES]
        self.assertEqual(lease.pending(states), sum(largest))
        request = waiter("b", 1)
        floor = lease.ADMISSION_FLOOR_BYTES
        self.assertTrue(lease.admitted(request, states, floor + sum(largest)))
        self.assertFalse(lease.admitted(request, states, floor + sum(largest) - 1))
        # An uncounted lease frees only its current use at its end (0.5 + 0.5 GB); a counted one also its allowance
        # (0.5 + 2.5 GB for the smallest counted).
        self.assertEqual(lease.shadow(states, 0, 3 * GB // 2, 0.0), (100.0, 5 * GB // 2))

    def test_untimed_waiters_are_admitted_on_real_free_memory_outside_timed_allowances_and_reservations(self):
        now, delay = 10_000.0, 1800
        states = {0: state("timed", "a", "l1", expected_peak=60 * GB, current=GB, since=now - 60, limit=1210),
                  1: {"state": "free"}}
        reserved, build = waiter("big", now - delay - 1), waiter("build", now, "untimed", threads=8)
        reserved["expected_peak"], build["expected_peak"] = 30 * GB, 2 * GB
        floor = lease.ADMISSION_FLOOR_BYTES
        available = floor + 20 * GB  # 59 GB of timed growth leaves the timed headroom negative
        self.assertEqual(lease.admissible([reserved, build], states, available, now, delay), ([build], reserved))
        self.assertEqual(lease.admissible([reserved, build], states, floor + GB, now, delay), ([], reserved))

    def test_after_the_delay_the_oldest_refused_waiter_reserves_its_peak(self):
        states = {0: {"state": "free"}}
        now, delay = 10_000.0, 1800
        big, small = waiter("big", now - delay), waiter("small", now)
        big["expected_peak"], small["expected_peak"] = 70 * GB, 4 * GB
        self.assertEqual(lease.admissible([big, small], states, 100 * GB, now, delay), ([small], None))
        big["since"] = now - delay - 1
        younger = waiter("younger", now)
        younger["expected_peak"] = 80 * GB
        self.assertEqual(lease.admissible([big, younger, small], states, 100 * GB, now, delay), ([], big))
        self.assertEqual(lease.admissible([small], states, 100 * GB, now, delay), ([small], None))
        self.assertEqual(lease.admissible([big, small], states, 114 * GB, now, delay), ([big, small], None))

    def test_an_overdue_oldest_waiter_that_fits_keeps_its_memory_from_younger_waiters(self):
        states = {0: {"state": "free"}}
        now, delay = 10_000.0, 1800
        overdue, younger, small = waiter("overdue", now - delay - 1), waiter("younger", now - 5), waiter("small", now)
        overdue["expected_peak"], younger["expected_peak"], small["expected_peak"] = 30 * GB, 30 * GB, 4 * GB
        # 75 GB less the 40 GB floor holds one 30 GB run and the 4 GB one, not both 30 GB runs.
        self.assertEqual(lease.admissible([overdue, younger, small], states, 75 * GB, now, delay),
                         ([overdue, small], None))
        overdue["since"] = now - delay + 1
        self.assertEqual(lease.admissible([overdue, younger, small], states, 75 * GB, now, delay),
                         ([overdue, younger, small], None))

    def test_an_older_waiter_that_fits_is_admitted_without_a_younger_reservation(self):
        states = {0: {"state": "free"}}
        now, delay = 10_000.0, 1800
        first, second, third = waiter("first", now - delay - 3), waiter("second", now - delay - 2), waiter("third", now)
        first["expected_peak"], second["expected_peak"], third["expected_peak"] = 30 * GB, 70 * GB, 4 * GB
        self.assertEqual(lease.admissible([first, second, third], states, 100 * GB, now, delay),
                         ([first], second))

    def drain(self, now):
        """R (30 GB, refused for 31 min) waits for a lease whose limit ends 20 min from now; at that end R fits with
        5 GB to spare."""
        reserved = waiter("reserved", now - 1860)
        reserved["expected_peak"] = 30 * GB
        running = state("timed", "a", "l1", expected_peak=10 * GB, current=2 * GB, since=now - 600, limit=1800)
        return reserved, {0: running, 1: {"state": "free"}}

    def bounded(self, worker, now, limit, peak):
        request = waiter(worker, now)
        request["limit"], request["expected_peak"] = limit, peak
        return request

    def test_a_reservation_backfills_runs_that_end_by_its_shadow_time_or_fit_its_extra_memory(self):
        now = 10_000.0
        reserved, states = self.drain(now)
        short = self.bounded("short", now, 65, 6 * GB)
        long = self.bounded("long", now, 1210, 6 * GB)
        small = self.bounded("small", now, 5000, 4 * GB)
        build = self.bounded("build", now, None, 1 * GB)
        self.assertEqual(lease.shadow(states, 25 * GB, 30 * GB, now), (now + 1200, 5 * GB))
        self.assertEqual(lease.shadow(states, 20 * GB, 30 * GB, now), (now + 1200, 0))
        waiters = [reserved, short, long, small, build]
        self.assertEqual(lease.admissible(waiters, states, 73 * GB, now, 1800), ([short, small], reserved))
        del states[0]
        self.assertEqual(lease.admissible(waiters, states, 75 * GB, now + 1200, 1800)[0][0], reserved)

    def test_unbounded_running_leases_leave_the_shadow_time_unreachable(self):
        now = 10_000.0
        _, states = self.drain(now)
        del states[0]["limit"]
        self.assertEqual(lease.shadow(states, 25 * GB, 30 * GB, now), (lease.math.inf, -lease.math.inf))

    def test_an_unreachable_shadow_time_backfills_no_younger_waiter(self):
        now = 10_000.0
        reserved, states = self.drain(now)
        del states[0]["limit"]
        short = self.bounded("short", now, 65, 6 * GB)
        older = self.bounded("older", now - 1900, 1210, 6 * GB)
        self.assertEqual(lease.admissible([older, reserved, short], states, 73 * GB, now, 1800), ([older], reserved))

    def test_a_lease_past_its_limit_counts_as_unbounded(self):
        now = 10_000.0
        _, states = self.drain(now)
        self.assertEqual(lease.shadow(states, 25 * GB, 30 * GB, now + 1200), (now + 1200, 5 * GB))
        self.assertEqual(lease.shadow(states, 25 * GB, 30 * GB, now + 1201), (lease.math.inf, -lease.math.inf))

    def test_limits_come_from_every_timeout_invocation_in_the_command_and_its_shell_scripts(self):
        run = "/opt/devenv/run"
        grace = lease.LIMIT_GRACE_SECONDS
        for command, seconds in [
            ([run, "timeout", "-s", "KILL", "1200", "/bin/solver", "--competition=single-query", "f.smt2"], 1200),
            ([run, "bash", "-c", "ulimit -c 0; python3 receipt.py q start alone || exit 98; timeout -s KILL 60 "
              "/bin/head-certify --competition=single-query f.smt2 > out"], 60),
            ([run, "bash", "-c", 'CG=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); perf stat -x ";" -e '
              'instructions:u -o p.csv -- /run/current-system/sw/bin/time -f "%e %U %S %M" -o t.txt timeout -s KILL '
              "60 /bin/candidate --competition=single-query f.smt2"], 60),
            ([run, "bash", "-c", "ulimit -v 16000000; timeout -s 9 30 python3 - <<'PY'\ns = s.replace('x, "
              "timeout=300)', '''y''')\nPY"], 30),
            ([run, "bash", "-c", "cd w && timeout -s KILL 1200 cargo fmt && CARGO_TARGET_DIR=t timeout -s KILL 1800 "
              "cargo test --lib x --offline > log 2>&1"], 3000),
            (["timeout", "--signal=KILL", "-k", "5", "2m", "solver"], 125),
            (["/usr/bin/timeout", "-k5s", "1.5h", "solver"], 5405),
            ([run, "timeout", "-s", "KILL", "600", "/bin/dolmen", "--time=1h", "--size=40G", "f.smt2"], 600),
        ]:
            self.assertEqual(lease.command_limit(command), seconds + grace, command)
        for command in [["python3", "-I", "aa_measure.py", "job.json"],
                        [run, "python3", "phase_b.py", "--gate", "/logs/smoke/timeout", "20", "--",
                         "/bin/head-default"],
                        [run, "bash", "-c", "cd w && cargo build --offline --release"]]:
            self.assertIsNone(lease.command_limit(command), command)

    def test_perf_csv_counters_accept_both_task_clock_spellings_and_skip_uncounted(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "perf.csv"
            path.write_text("# started\n\n933788,,cycles:u,1,100.00,,\n<not counted>,,instructions:u,0,0.00,,\n"
                            "0.41,msec,task-clock:u,1,100.00,,\n")
            self.assertEqual(lease.parse_counters(path),
                             {"cycles": 933788, "instructions": None, "task_clock_ms": 0.41})
            path.write_text("2.5,msec,task-clock,1,100.00,,\n")
            self.assertEqual(lease.parse_counters(path)["task_clock_ms"], 2.5)
            self.assertEqual(lease.parse_counters(Path(directory) / "missing.csv"),
                             {"cycles": None, "instructions": None, "task_clock_ms": None})

    def test_cpu_lists_and_sibling_names(self):
        self.assertEqual(lease.parse_cpu_list("0-2,32,34-35\n"), [0, 1, 2, 32, 34, 35])
        with tempfile.TemporaryDirectory() as directory:
            pool = lease.Pool(directory, topology())
            self.assertEqual(lease.core_ids(pool, "1,9,10"), [1, 2])
            with self.assertRaises(lease.LeaseError):
                lease.core_ids(pool, "16")


class PoolTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.root = Path(self.directory.name)
        self.meminfo = self.root / "meminfo"
        self.meminfo.write_text("MemTotal: 1 kB\nMemAvailable: 100000000 kB\n")
        self.pool = lease.Pool(self.root / "leases", topology(), self.meminfo)

    def tearDown(self):
        self.directory.cleanup()

    def request(self, worker, kind="timed", threads=2, peak=0):
        return {"id": lease.new_lease_id(), "kind": kind, "worker": worker, "threads": threads,
                "expected_peak": peak, "since": time.time()}

    def test_topology_pairs_siblings_and_names_ccds_by_l3(self):
        sysfs = self.root / "sysfs"
        write_sysfs(sysfs, {0: ([0, 4], 0), 1: ([1, 5], 0), 2: ([2, 6], 7), 3: ([3, 7], 7)})
        self.assertEqual(lease.read_topology(sysfs), {
            0: {"cpus": [0, 4], "ccd": 0}, 1: {"cpus": [1, 5], "ccd": 0},
            2: {"cpus": [2, 6], "ccd": 7}, 3: {"cpus": [3, 7], "ccd": 7}})

    def test_per_thread_topology_makes_each_hardware_thread_a_unit(self):
        sysfs = self.root / "sysfs"
        write_sysfs(sysfs, {0: ([0, 2], 0), 1: ([1, 3], 5)})
        self.assertEqual(lease.read_topology(sysfs, per_thread=True), {
            0: {"cpus": [0], "ccd": 0}, 1: {"cpus": [1], "ccd": 5},
            2: {"cpus": [2], "ccd": 0}, 3: {"cpus": [3], "ccd": 5}})

    def test_timed_leases_are_exclusive_whole_cores_and_end_with_their_descriptors(self):
        first = self.pool.acquire(self.request("a"), poll=0.01)
        second = self.pool.acquire(self.request("b"), poll=0.01)
        self.assertEqual(len(first), 1)
        self.assertEqual(len(second), 1)
        self.assertNotEqual(set(first), set(second))
        with self.pool.decision():
            states = self.pool.snapshot()
        for held in (first, second):
            (core,) = held
            self.assertEqual(states[core]["state"], "timed")
            self.assertEqual(states[core]["cpus"], [core, core + 8])
        for held in (first, second):
            for descriptor in held.values():
                os.close(descriptor)
        with self.pool.decision():
            self.assertTrue(all(state["state"] == "free" for state in self.pool.snapshot().values()))

    def test_untimed_never_shares_a_core_with_a_timed_lease(self):
        timed = self.pool.acquire(self.request("a"), poll=0.01)
        untimed = self.pool.acquire(self.request("b", "untimed", threads=6), poll=0.01)
        self.assertEqual(len(untimed), 3)
        self.assertFalse(set(timed) & set(untimed))
        for descriptor in [*timed.values(), *untimed.values()]:
            os.close(descriptor)

    def test_admission_blocks_until_memory_is_available(self):
        self.meminfo.write_text("MemAvailable: 40000000 kB\n")
        request = self.request("a", peak=GB)
        with self.pool.waiting(request), self.pool.decision():
            self.assertIsNone(self.pool.grant(request))
        self.meminfo.write_text("MemAvailable: 41000000 kB\n")
        with self.pool.waiting(request), self.pool.decision():
            held = self.pool.grant(request)
        self.assertEqual(len(held), 1)
        for descriptor in held.values():
            os.close(descriptor)

    def test_a_refused_waiter_never_idles_a_core_for_a_waiter_that_fits(self):
        for kind in ("timed", "untimed"):
            # Granted first, the refused waiter would take every free core.
            big = self.request("big", kind, threads=16, peak=70 * GB)
            small = self.request("small", kind, peak=4 * GB)
            small["since"] = big["since"] + 1
            with self.pool.waiting(big), self.pool.waiting(small), self.pool.decision():
                self.assertIsNone(self.pool.grant(big))
                held = self.pool.grant(small)
            self.assertEqual(len(held), 1, kind)
            for descriptor in held.values():
                os.close(descriptor)

    def test_the_reserved_waiter_starts_once_memory_frees_and_is_marked(self):
        lease.set_pool(self.pool, None, None, None, None, reserve_after=30)
        big = self.request("big", peak=70 * GB)
        small = self.request("small", peak=4 * GB)
        big["since"] -= 29 * 60
        with self.pool.waiting(big), self.pool.waiting(small):
            self.assertIsNone(lease.status(self.pool)["reserved"])
            with self.pool.decision():
                backfilled = self.pool.grant(small)
        self.assertEqual(len(backfilled), 1)
        for descriptor in backfilled.values():
            os.close(descriptor)
        big["since"] -= 60 + 1
        with self.pool.waiting(big), self.pool.waiting(small):
            with self.pool.decision():
                self.assertIsNone(self.pool.grant(small))
                self.assertIsNone(self.pool.grant(big))
            self.assertEqual(lease.status(self.pool)["reserved"]["id"], big["id"])
            marked = big["reserved_since"]
            self.meminfo.write_text("MemAvailable: 114000000 kB\n")
            with self.pool.decision():
                held = self.pool.grant(big)
        self.assertEqual(len(held), 1)
        self.assertEqual(big["reserved_since"], marked)
        self.assertNotIn("reserved_since", small)
        for descriptor in held.values():
            os.close(descriptor)

    def test_status_names_the_shadow_time_from_the_running_leases_limits(self):
        lease.set_pool(self.pool, None, None, None, None, reserve_after=30)
        running = self.request("running", peak=10 * GB)
        running["limit"] = 1800
        held = self.pool.acquire(running, poll=0.01)
        (core,) = held
        self.meminfo.write_text("MemAvailable: 73000000 kB\n")
        reserved = self.request("reserved", peak=30 * GB)
        reserved["since"] -= 31 * 60
        with self.pool.waiting(reserved):
            report = lease.status(self.pool)
        since = report["cores"][core]["since"]
        self.assertEqual(report["cores"][core]["limit"], 1800)
        self.assertEqual((report["reserved"]["id"], report["shadow"]), (reserved["id"], since + 1800))
        for descriptor in held.values():
            os.close(descriptor)

    def test_waiter_files_of_dead_processes_are_removed(self):
        stale = self.pool.root / "waiters" / "dead.json"
        stale.write_text(json.dumps(waiter("x", 1)))
        live = self.request("a")
        with self.pool.waiting(live):
            self.assertEqual([w["id"] for w in self.pool.waiters()], [live["id"]])
        self.assertFalse(stale.exists())
        self.assertEqual(self.pool.waiters(), [])


class CommandTests(unittest.TestCase):
    """The command line on cpus this test process may already use, without systemd scopes."""

    def setUp(self):
        allowed = sorted(os.sched_getaffinity(0))
        if len(allowed) < 4:
            self.skipTest("needs four allowed cpus")
        half = len(allowed) // 2
        cores = {core: ([allowed[core], allowed[core + half]], core * 2 // half) for core in range(half)}
        self.cores = {cpus[0]: cpus for cpus, _ in cores.values()}
        self.directory = tempfile.TemporaryDirectory()
        self.root = Path(self.directory.name)
        write_sysfs(self.root / "sysfs", cores)
        (self.root / "meminfo").write_text("MemAvailable: 100000000 kB\n")
        self.base = [sys.executable, "-I", str(TOOL), "--root", str(self.root / "leases"),
                     "--sysfs", str(self.root / "sysfs"), "--meminfo", str(self.root / "meminfo")]
        self.children = []

    def tearDown(self):
        for child in self.children:
            for pid in descendants(child.pid) if child.poll() is None else []:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            child.wait()
        subprocess.run([*self.base, "release", "--worker", "w"], capture_output=True)
        for process in Path("/proc").glob("[0-9]*"):
            try:
                if b"_holder" not in (process / "cmdline").read_bytes():
                    continue
                if any(os.readlink(fd).startswith(str(self.root)) for fd in (process / "fd").iterdir()):
                    os.kill(int(process.name), signal.SIGKILL)
            except OSError:
                continue
        self.directory.cleanup()

    def cli(self, *arguments, check=True):
        return subprocess.run([*self.base, *arguments], capture_output=True, text=True, check=check)

    def start(self, *arguments):
        child = subprocess.Popen([*self.base, *arguments], start_new_session=True,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.children.append(child)
        return child

    def states(self):
        return {core["core"]: core for core in json.loads(self.cli("status", "--json").stdout)["cores"]}

    def wait_for(self, predicate, seconds=10):
        deadline = time.monotonic() + seconds
        while not predicate():
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.05)

    def test_run_pins_both_siblings_and_records_counters_and_status_in_the_ledger(self):
        perf = self.root / "perf"
        perf.write_text(
            "#!/bin/sh\nshift 4\nout=$2\nshift 3\n"
            "printf '# started\\n100,,cycles:u,1,100.00,,\\n7,,instructions:u,1,100.00,,\\n"
            "2.5,msec,task-clock,1,100.00,,\\n' > \"$out\"\nexec \"$@\"\n")
        perf.chmod(0o755)
        script = "import os, sys; print(sorted(os.sched_getaffinity(0))); sys.exit(3)"
        result = self.cli("run", "--timed", "--worker", "w", "--no-scope", "--perf", str(perf), "--",
                          sys.executable, "-c", script, check=False)
        self.assertEqual(result.returncode, 3, result.stderr)
        (record,) = [json.loads(line) for line in (self.root / "leases" / "ledger.jsonl").read_text().splitlines()]
        self.assertEqual(json.loads(result.stdout), record["cpus"])
        self.assertEqual(record["cpus"], sorted(self.cores[record["cores"][0]]))
        self.assertEqual((record["rc"], record["cycles"], record["instructions"], record["task_clock_ms"]),
                         (3, 100, 7, 2.5))
        self.assertEqual(record["kind"], "timed")
        self.assertGreaterEqual(record["wall_s"], 0)
        self.assertFalse((self.root / "leases" / "runs" / record["lease"]).exists())

    def test_a_run_that_was_reserved_records_since_when_in_the_ledger(self):
        self.cli("pool", "--reserve-after", "0")
        (self.root / "meminfo").write_text("MemAvailable: 40000000 kB\n")
        child = self.start("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--expect-peak", "1",
                           "--", sys.executable, "-c", "pass")
        self.wait_for(lambda: json.loads(self.cli("status", "--json").stdout)["reserved"] is not None)
        (self.root / "meminfo").write_text("MemAvailable: 100000000 kB\n")
        self.assertEqual(child.wait(timeout=10), 0)
        (record,) = [json.loads(line) for line in (self.root / "leases" / "ledger.jsonl").read_text().splitlines()]
        self.assertLessEqual(record["queued"], record["reserved_since"])
        self.assertLessEqual(record["reserved_since"], record["start"])

    def test_a_declared_peak_above_the_run_memory_cap_reserves_only_the_cap(self):
        self.cli("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--expect-peak", "44",
                 "--memory-max", "30000000000", "--", sys.executable, "-c", "pass")
        (record,) = [json.loads(line) for line in (self.root / "leases" / "ledger.jsonl").read_text().splitlines()]
        self.assertEqual(record["expected_peak"], 30 * 10**9)

    def test_the_ledger_records_the_limit_given_or_read_from_the_command(self):
        self.cli("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--limit", "30", "--",
                 sys.executable, "-c", "pass")
        self.cli("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--",
                 "timeout", "-s", "KILL", "5", sys.executable, "-c", "pass")
        self.cli("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--", sys.executable, "-c", "pass")
        records = [json.loads(line) for line in (self.root / "leases" / "ledger.jsonl").read_text().splitlines()]
        self.assertEqual([record["limit"] for record in records], [30, 5 + lease.LIMIT_GRACE_SECONDS, None])

    def command_pid(self, child, name):
        """The run's command once it exists among the descendants of the run's wrapper."""
        found = []
        self.wait_for(lambda: found.extend(
            pid for pid in descendants(child.pid)
            if Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0")[0] == name.encode()) or found)
        return found[0]

    def test_crashed_run_frees_its_core_and_the_lease_lives_as_long_as_the_command(self):
        whole = self.start("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--", "sleep", "60")
        self.command_pid(whole, "sleep")
        for pid in descendants(whole.pid):
            os.kill(pid, signal.SIGKILL)
        self.wait_for(lambda: all(core["state"] == "free" for core in self.states().values()))
        run = self.start("run", "--timed", "--worker", "w", "--no-scope", "--perf", "", "--", "sleep", "1.5")
        command = self.command_pid(run, "sleep")
        for pid in descendants(run.pid):
            if pid != command:
                os.kill(pid, signal.SIGKILL)
        run.wait()
        self.assertTrue(any(core["state"] == "timed" for core in self.states().values()))
        self.wait_for(lambda: all(core["state"] == "free" for core in self.states().values()))

    def test_hold_excludes_cores_until_its_owner_releases_them(self):
        held = sorted(self.cores)[0]
        self.cli("hold", "--worker", "w", "--cores", str(self.cores[held][1]), "--no-scope")
        self.assertEqual(self.states()[held]["state"], "hold")
        self.assertNotEqual(self.cli("hold", "--worker", "x", "--cores", str(held), "--no-scope",
                                     check=False).returncode, 0)
        result = self.cli("run", "--timed", "--worker", "x", "--no-scope", "--perf", "", "--", "true")
        (record,) = [json.loads(line) for line in (self.root / "leases" / "ledger.jsonl").read_text().splitlines()]
        self.assertNotIn(held, record["cores"], result.stdout)
        self.assertNotEqual(self.cli("release", "--worker", "x", "--cores", str(held), check=False).returncode, 0)
        self.assertEqual(self.states()[held]["state"], "hold")
        self.assertIn(str(held), self.cli("release", "--worker", "w").stdout)
        self.assertEqual(self.states()[held]["state"], "free")

    def test_untimed_runs_are_capped(self):
        self.cli("pool", "--untimed-threads", "2")
        result = self.cli("run", "--untimed", "--cores", "3", "--worker", "w", "--no-scope", "--", "true", check=False)
        self.assertEqual(result.returncode, 2)
        self.assertIn("1 to 2 threads", result.stderr)




class RootConfigurationTests(unittest.TestCase):
    def command(self, arguments, environment):
        env = {key: value for key, value in os.environ.items()
               if key not in ("CORE_LEASE_ROOT", "AXIOM_SMT_STATE")}
        env.update(environment)
        return subprocess.run([sys.executable, str(TOOL), *arguments], env=env,
                              capture_output=True, text=True)

    def test_unconfigured_root_fails_and_help_works(self):
        for environment in ({}, {"CORE_LEASE_ROOT": "", "AXIOM_SMT_STATE": ""}):
            result = self.command(["status"], environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(len(result.stderr.splitlines()), 1)
            for name in ("--root", "CORE_LEASE_ROOT", "AXIOM_SMT_STATE"):
                self.assertIn(name, result.stderr)
        self.assertEqual(self.command(["--help"], {}).returncode, 0)

    def test_root_precedence(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            sysfs = base / "sysfs"
            write_sysfs(sysfs, {core: (info["cpus"], info["ccd"])
                               for core, info in topology(2).items()})
            meminfo = base / "meminfo"
            meminfo.write_text("MemAvailable: 1000000 kB\n")
            common = ["--sysfs", str(sysfs), "--meminfo", str(meminfo)]
            state = base / "state"
            environment = {"AXIOM_SMT_STATE": str(state)}
            result = self.command([*common, "pool", "--density", "1"], environment)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue((state / "core-leases/pool.json").is_file())
            pool = base / "pool"
            environment["CORE_LEASE_ROOT"] = str(pool)
            result = self.command([*common, "pool", "--density", "2"], environment)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue((pool / "pool.json").is_file())
            explicit = base / "explicit"
            result = self.command(["--root", str(explicit), *common, "pool", "--density", "3"], environment)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue((explicit / "pool.json").is_file())
            self.assertEqual(json.loads((pool / "pool.json").read_text())["density"], 2)


if __name__ == "__main__":
    unittest.main()
