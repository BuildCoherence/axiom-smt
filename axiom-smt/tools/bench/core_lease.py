#!/usr/bin/env python3
"""Lease whole physical cores for timed and untimed runs on one shared machine, without a daemon.

A lease is an exclusive flock on one lock file per physical core. The run's own process tree inherits the lock, so
the kernel frees the core when the last process of the run exits or crashes. A short global lock serializes
allocation decisions; each waiting request holds a locked waiter file, which orders waiters fairly and disappears with
its process. Metadata files beside the locks only describe a lease; the lock decides whether a core is taken.
"""

import argparse
from collections import Counter
from contextlib import contextmanager
import fcntl
import json
import math
import os
from pathlib import Path
import re
import secrets
import shlex
import shutil
import signal
import subprocess
import sys
import time


SYSFS_CPU = Path("/sys/devices/system/cpu")
MEMINFO = Path("/proc/meminfo")
CGROUP_ROOT = Path("/sys/fs/cgroup")
ADMISSION_FLOOR_BYTES = int(os.environ.get("CORE_LEASE_FLOOR_GB", "40")) * 10**9
DEFAULT_EXPECTED_PEAK_BYTES = 2 * 10**9
# Running leases whose remaining growth admission reserves (allowances).
PEAKING_LEASES = 4
# Seconds an admitted untimed waiter waits before timed requests stop taking freed cores (timed_grant).
UNTIMED_PRECEDENCE_SECONDS = 60
TIMED_MEMORY_MAX_BYTES = 30 * 10**9
UNTIMED_MEMORY_MAX_BYTES = 32 * 2**30
# reserve_after: minutes the oldest refused waiter waits before its peak is reserved (EASY-backfill starvation bound).
DEFAULT_POOL = {"density": 4, "timed_ccds": None, "untimed_ccds": None, "untimed_threads": 8, "reserve_after": 30,
                "per_thread": False}
COUNTERS = {"cycles:u": "cycles", "instructions:u": "instructions", "task-clock": "task_clock_ms"}
POLL_SECONDS = 0.5
# Added to a limit read from the command's timeout invocations: wrapper start-up and teardown.
LIMIT_GRACE_SECONDS = 10
DURATION = re.compile(r"(\d+(?:\.\d*)?)([smhd]?)")
DURATION_UNITS = {"": 1, "s": 1, "m": 60, "h": 3600, "d": 86400}
RELEASE_WAIT_SECONDS = 10


class LeaseError(Exception):
    pass


def parse_cpu_list(text):
    cpus = []
    for part in text.strip().split(","):
        if not part:
            continue
        first, _, last = part.partition("-")
        cpus.extend(range(int(first), int(last or first) + 1))
    return cpus


def format_cpu_list(cpus):
    return ",".join(str(cpu) for cpu in sorted(cpus))


def read_topology(sysfs=SYSFS_CPU, per_thread=False):
    """Physical cores as {core: {"cpus", "ccd"}}: a core is named by its lowest cpu, its CCD is its L3 cache id.

    With per_thread every hardware thread is its own unit, so a timed run takes one thread, not both siblings."""
    cores = {}
    for path in sorted(Path(sysfs).glob("cpu[0-9]*"), key=lambda path: int(path.name[3:])):
        siblings = path / "topology" / "thread_siblings_list"
        if not siblings.exists():
            continue
        cpus = [int(path.name[3:])] if per_thread else parse_cpu_list(siblings.read_text())
        if cpus[0] not in cores:
            cores[cpus[0]] = {"cpus": cpus, "ccd": l3_id(path)}
    if not cores:
        raise LeaseError(f"no cpu topology under {sysfs}")
    return cores


def l3_id(path):
    for index in sorted((path / "cache").glob("index[0-9]*")):
        if (index / "level").read_text().strip() == "3":
            return int((index / "id").read_text())
    return int((path / "topology" / "physical_package_id").read_text())


def mem_available(meminfo=MEMINFO):
    for line in Path(meminfo).read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) * 1024
    raise LeaseError(f"no MemAvailable in {meminfo}")


def try_lock(path):
    descriptor = os.open(path, os.O_RDWR | os.O_CREAT | os.O_CLOEXEC, 0o644)
    try:
        fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        os.close(descriptor)
        return None
    return descriptor


def write_json(path, value):
    temporary = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    temporary.write_text(json.dumps(value, sort_keys=True) + "\n")
    os.replace(temporary, path)


def read_json(path):
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return None


def scope_current(pid):
    """memory.current of the cgroup a lease's first process lives in, or None once it is gone."""
    try:
        member = Path(f"/proc/{pid}/cgroup").read_text().splitlines()[0].split("::", 1)[1]
        return int((CGROUP_ROOT / member.lstrip("/") / "memory.current").read_text())
    except (OSError, IndexError, ValueError):
        return None


def duration(text):
    match = DURATION.fullmatch(text)
    return float(match[1]) * DURATION_UNITS[match[2]] if match else None


def timeout_seconds(tokens):
    """The summed DURATION plus kill-after of every `timeout` invocation in tokens and in the shell scripts they
    carry, or None when there is none."""
    total, found = 0.0, False
    for index, token in enumerate(tokens):
        if any(character.isspace() for character in token) and "timeout" in token:
            try:
                inner = timeout_seconds(shlex.split(token))
            except ValueError:
                inner = timeout_seconds(token.split())
            if inner is not None:
                total, found = total + inner, True
            continue
        if token != "timeout" and not token.endswith("/bin/timeout"):
            continue
        rest, kill = tokens[index + 1:], 0.0
        while rest:
            option = rest[0]
            if option in ("-s", "--signal") and len(rest) > 1:
                rest = rest[2:]
            elif option in ("-k", "--kill-after") and len(rest) > 1:
                kill, rest = duration(rest[1]) or 0.0, rest[2:]
            elif option.startswith("--kill-after=") or (option.startswith("-k") and len(option) > 2):
                kill, rest = duration(option.split("=", 1)[1] if "=" in option else option[2:]) or 0.0, rest[1:]
            elif option.startswith(("--signal=", "-s")) or option in ("--preserve-status", "--foreground", "-v",
                                                                        "--verbose"):
                rest = rest[1:]
            else:
                break
        limit = duration(rest[0]) if rest else None
        if limit is not None:
            total, found = total + limit + kill, True
    return total if found else None


def command_limit(command):
    """Seconds a command can run by its own timeout invocations, with LIMIT_GRACE_SECONDS, or None if unbounded."""
    seconds = timeout_seconds(command)
    return None if seconds is None else seconds + LIMIT_GRACE_SECONDS


def allowances(states):
    """What running leases may still grow into, by lease: each lease's expected peak above its current use, counted
    for the PEAKING_LEASES largest only. Declared peaks are worst cases that are rarely reached together (2026-10-28:
    40 running leases declared 165 GB and used 22 GB; summing every allowance refused all admission while 130 GB was
    free). A run that outgrows the estimate is the OOM killer's first victim (measure), never a shared service."""
    reserves = {}
    for state in states.values():
        if state["state"] in ("timed", "untimed"):
            reserves[state["lease"]] = max(0, state.get("expected_peak", 0) - (state.get("current") or 0))
    counted = sorted(reserves, key=reserves.get, reverse=True)[:PEAKING_LEASES]
    return {lease: reserves[lease] if lease in counted else 0 for lease in reserves}


def pending(states):
    return sum(allowances(states).values())


def shadow(states, headroom, peak, now):
    """EASY's shadow time and extra memory: the first expected end of a bounded running lease at which the freed
    memory, each ending lease freeing its current use and its counted allowance, lifts headroom to peak; and the
    headroom left beyond peak then. A lease past its own limit counts as unbounded. Unreachable through bounded leases:
    (inf, -inf).
    """
    counted = allowances(states)
    leases = {state["lease"]: state for state in states.values()
              if state["state"] in ("timed", "untimed") and state.get("limit") is not None
              and state["since"] + state["limit"] >= now}
    ends = sorted((state["since"] + state["limit"], (state.get("current") or 0) + counted[lease])
                  for lease, state in leases.items())
    for end, freed in ends:
        headroom += freed
        if headroom >= peak:
            return end, headroom - peak
    return math.inf, -math.inf


def admitted(request, states, available, reserved=0):
    """MemAvailable, less what running leases may still grow into and any reserved peak, covers the floor plus this
    run's peak."""
    return available - pending(states) - reserved >= ADMISSION_FLOOR_BYTES + request["expected_peak"]


def admissible(waiters, states, available, now, reserve_after):
    """The waiters that may take cores now and the reserved timed waiter or None. Untimed runs (builds, tests) are small
    next to timed runs' declared peaks and are every worker's critical path, so they are admitted against real free
    memory above the floor only, outside timed allowances and the timed reservation (2026-10-28: eleven builds waited
    on a nearly idle machine while five 30 GB-declared timed runs held the headroom below zero)."""
    untimed = [waiter for waiter in waiters if waiter["kind"] == "untimed"
               and available - ADMISSION_FLOOR_BYTES >= waiter["expected_peak"]]
    timed, reserved = timed_admissible([waiter for waiter in waiters if waiter["kind"] != "untimed"], states,
                                       available, now, reserve_after)
    return [waiter for waiter in waiters if waiter in untimed or waiter in timed], reserved


def timed_admissible(waiters, states, available, now, reserve_after):
    """The waiters that may take cores now, backfilling past those admission refuses, and the reserved waiter or None.

    A refused waiter never holds a free core back from a waiter that fits. Once the oldest refused waiter R has waited
    more than reserve_after seconds, EASY backfill protects its start: a younger waiter that fits now starts only if
    its limit ends by R's shadow time or its peak fits in the extra memory left beside R then; an unbounded one, and
    every younger one while the shadow time is unreachable, waits.
    An older waiter that fits is admitted without the reservation. When the oldest waiter has waited more than
    reserve_after and fits, younger waiters are admitted only if they fit beside its peak.
    """
    def age(waiter):
        return waiter["since"], waiter["id"]

    # An overdue oldest waiter that fits holds its peak: otherwise a younger one with fewer leases takes the freed memory
    # first and the reservation slides (2026-10-28: a 30 GB waiter refused for 1 h 43 min this way).
    first = min(waiters, key=age, default=None)
    held = first["expected_peak"] if first and now - first["since"] > reserve_after \
        and admitted(first, states, available) else 0
    refused = [waiter for waiter in waiters if not admitted(waiter, states, available, 0 if waiter is first else held)]
    oldest = min(refused, key=age, default=None)
    reserved = oldest if oldest and now - oldest["since"] > reserve_after else None
    if reserved is None:
        return [waiter for waiter in waiters if waiter not in refused], None
    headroom = available - pending(states) - ADMISSION_FLOOR_BYTES - held
    end, extra = shadow(states, headroom, reserved["expected_peak"], now)

    def backfills(waiter):
        if age(waiter) < age(reserved):
            return True
        limit = waiter.get("limit")
        return limit is not None and end != math.inf and (now + limit <= end or waiter["expected_peak"] <= extra)

    return [waiter for waiter in waiters if waiter not in refused and backfills(waiter)], reserved


def allowed(ccds, ccd):
    return ccds is None or ccd in ccds


def timed_grant(request, states, waiters, topology, config, now=None):
    """One core for a timed request, or None.

    Free slots per CCD are its free cores up to the density cap. Waiting requests are served by water-filling: the
    waiting worker with the fewest timed leases goes first, ties by arrival. So while other workers wait, a worker
    gains a core only when it holds no more than any of them, which keeps every waiting worker within one lease of
    an equal share, and a free slot never stays idle while a request waits for it.
    """
    now = time.time() if now is None else now
    # An untimed run needs whole cores free at once, which never happens while timed runs take each freed thread
    # (2026-10-28: a build waited behind 46 timed requests): once one has waited UNTIMED_PRECEDENCE_SECONDS, freed
    # cores drain to it.
    if any(w["kind"] == "untimed" and now - w["since"] > UNTIMED_PRECEDENCE_SECONDS for w in waiters):
        return None
    density, ccds = config["density"], config["timed_ccds"]
    timed = Counter(topology[core]["ccd"] for core, state in states.items() if state["state"] == "timed")
    free = {}
    for core in sorted(topology):
        ccd = topology[core]["ccd"]
        if states[core]["state"] == "free" and allowed(ccds, ccd):
            free.setdefault(ccd, []).append(core)
    slots = {ccd: cores[:max(0, density - timed[ccd])] for ccd, cores in free.items()}
    remaining = {ccd: len(cores) for ccd, cores in slots.items()}
    total = sum(remaining.values())
    if total == 0:
        return None
    counts = Counter(state["worker"] for state in states.values() if state["state"] == "timed")
    queue = sorted((waiter for waiter in waiters if waiter["kind"] == "timed"), key=lambda w: (w["since"], w["id"]))
    for _ in range(total):
        # A waiter pinned to a CCD competes only while that CCD has a slot left.
        candidates = [waiter for waiter in queue
                      if remaining.get(waiter.get("ccd"), 0) > 0 or waiter.get("ccd") is None]
        if not candidates:
            break
        chosen = min(candidates, key=lambda w: (counts[w["worker"]], w["since"], w["id"]))
        ccd = chosen.get("ccd")
        if ccd is None:
            ccd = max(remaining, key=lambda ccd: (remaining[ccd], -ccd))
        core = slots[ccd][len(slots[ccd]) - remaining[ccd]]
        remaining[ccd] -= 1
        queue.remove(chosen)
        counts[chosen["worker"]] += 1
        if chosen["id"] == request["id"]:
            return [core]
    return None


def untimed_grant(request, states, waiters, topology, config):
    """Whole cores for an untimed request in arrival order, or None; a later request never passes an earlier one."""
    queue = sorted((waiter for waiter in waiters if waiter["kind"] == "untimed"), key=lambda w: (w["since"], w["id"]))
    free = [core for core in sorted(topology)
            if states[core]["state"] == "free" and allowed(config["untimed_ccds"], topology[core]["ccd"])]
    for waiter in queue:
        need = math.ceil(waiter["threads"] / len(topology[free[0]]["cpus"])) if free else 1
        if need > len(free):
            return None
        by_ccd = Counter(topology[core]["ccd"] for core in free)
        ordered = sorted(free, key=lambda core: (-by_ccd[topology[core]["ccd"]], topology[core]["ccd"], core))
        granted = ordered[:need]
        if waiter["id"] == request["id"]:
            return granted
        free = [core for core in free if core not in granted]
    return None


def new_lease_id():
    return f"{time.strftime('%Y%m%dT%H%M%S')}-{os.getpid()}-{secrets.token_hex(3)}"


class Pool:
    def __init__(self, root, topology=None, meminfo=MEMINFO, sysfs=SYSFS_CPU):
        self.root = Path(root)
        self.topology = topology or read_topology(sysfs, per_thread=self.config()["per_thread"])
        self.meminfo = meminfo
        (self.root / "waiters").mkdir(parents=True, exist_ok=True)

    def lock_path(self, core):
        return self.root / f"core-{core:03d}.lock"

    def meta_path(self, core):
        return self.root / f"core-{core:03d}.json"

    def config(self):
        config = dict(DEFAULT_POOL)
        config.update(read_json(self.root / "pool.json") or {})
        return config

    @contextmanager
    def decision(self):
        descriptor = os.open(self.root / "global.lock", os.O_RDWR | os.O_CREAT | os.O_CLOEXEC, 0o644)
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX)
            yield
        finally:
            os.close(descriptor)

    def snapshot(self):
        """Every core's state; call inside decision() so no allocator races the probes."""
        states = {}
        for core in self.topology:
            descriptor = try_lock(self.lock_path(core))
            if descriptor is not None:
                os.close(descriptor)
                states[core] = {"state": "free"}
                continue
            meta = read_json(self.meta_path(core)) or {"kind": "unknown"}
            state = dict(meta, state=meta.get("kind", "unknown"))
            if "child" in meta:
                state["current"] = scope_current(meta["child"])
            states[core] = state
        return states

    def waiters(self):
        live = []
        for path in sorted((self.root / "waiters").glob("*.json")):
            descriptor = try_lock(path)
            if descriptor is not None:
                path.unlink(missing_ok=True)
                os.close(descriptor)
                continue
            waiter = read_json(path)
            if waiter is not None:
                live.append(waiter)
        return live

    @contextmanager
    def waiting(self, request):
        directory = self.root / "waiters"
        temporary = directory / f".{request['id']}.tmp"
        descriptor = os.open(temporary, os.O_RDWR | os.O_CREAT | os.O_CLOEXEC, 0o644)
        fcntl.flock(descriptor, fcntl.LOCK_EX)
        os.write(descriptor, (json.dumps(request, sort_keys=True) + "\n").encode())
        path = directory / f"{request['id']}.json"
        os.replace(temporary, path)
        try:
            yield
        finally:
            path.unlink(missing_ok=True)
            os.close(descriptor)

    def grant(self, request):
        """Locks and describes the cores granted to request now; returns {core: descriptor} or None."""
        states, config, now = self.snapshot(), self.config(), time.time()
        waiters, reserved = admissible(self.waiters(), states, mem_available(self.meminfo), now,
                                       config["reserve_after"] * 60)
        if reserved and reserved["id"] == request["id"]:
            request.setdefault("reserved_since", now)
        decide = timed_grant if request["kind"] == "timed" else untimed_grant
        cores = decide(request, states, waiters, self.topology, config)
        if not cores:
            return None
        held = {}
        for core in cores:
            descriptor = try_lock(self.lock_path(core))
            if descriptor is None:
                for other in held.values():
                    os.close(other)
                return None
            held[core] = descriptor
        for core in cores:
            self.describe(core, request)
        return held

    def describe(self, core, request, **extra):
        meta = {key: request[key] for key in ("kind", "worker", "expected_peak", "limit", "cmd") if key in request}
        meta.update(lease=request["id"], pid=os.getpid(), core=core, cpus=self.topology[core]["cpus"],
                    ccd=self.topology[core]["ccd"], since=time.time(), **extra)
        write_json(self.meta_path(core), meta)

    def acquire(self, request, poll=POLL_SECONDS):
        with self.waiting(request):
            while True:
                with self.decision():
                    held = self.grant(request)
                if held:
                    return held
                time.sleep(poll * (0.75 + 0.5 * secrets.randbelow(1000) / 1000))


def parse_counters(path):
    counters = dict.fromkeys(COUNTERS.values())
    try:
        lines = Path(path).read_text().splitlines()
    except FileNotFoundError:
        return counters
    for line in lines:
        fields = line.split(",")
        if line.startswith("#") or len(fields) < 3:
            continue
        # perf names the software clock task-clock or task-clock:u depending on its version and the request.
        event = "task-clock" if fields[2] in ("task-clock", "task-clock:u") else fields[2]
        if event not in COUNTERS:
            continue
        try:
            counters[COUNTERS[event]] = float(fields[0]) if event == "task-clock" else int(fields[0])
        except ValueError:
            pass
    return counters


def append_ledger(path, record):
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_CLOEXEC, 0o644)
    try:
        os.write(descriptor, (json.dumps(record, sort_keys=True) + "\n").encode())
    finally:
        os.close(descriptor)


def launch_argv(lease, cpus, memory_max, perf, run_dir, command, scope):
    argv = ["taskset", "-c", format_cpu_list(cpus), sys.executable, "-I", str(Path(__file__).resolve()),
            "_measure", str(run_dir), perf or "", "--", *command]
    if scope:
        argv = ["systemd-run", "--user", "--scope", "--quiet", "--collect", f"--unit=core-lease-{lease}",
                "-p", f"MemoryMax={memory_max}", "-p", "MemorySwapMax=0", *argv]
    return argv


def forward_signals(target):
    def forward(signum, _frame):
        try:
            target(signum)
        except ProcessLookupError:
            pass
    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, forward)


def run(pool, kind, worker, threads, expected_peak, command, memory_max, perf, scope, ledger, ccd=None,
        poll=POLL_SECONDS, limit=None):
    config = pool.config()
    if kind == "untimed" and not 1 <= threads <= config["untimed_threads"]:
        raise LeaseError(f"untimed runs take 1 to {config['untimed_threads']} threads")
    if ccd is not None and (ccd not in {info["ccd"] for info in pool.topology.values()}
                            or not allowed(config["timed_ccds"], ccd)):
        raise LeaseError(f"CCD {ccd} takes no timed runs")
    expected_peak = min(expected_peak, memory_max)  # the run's scope stops it at memory_max; never reserve more
    request = {"id": new_lease_id(), "kind": kind, "worker": worker, "threads": threads, "ccd": ccd,
               "expected_peak": expected_peak, "limit": command_limit(command) if limit is None else limit,
               "since": time.time(), "cmd": command[:8]}
    held = pool.acquire(request, poll)
    started = time.time()
    run_dir = pool.root / "runs" / request["id"]
    run_dir.mkdir(parents=True)
    cpus = sorted(cpu for core in held for cpu in pool.topology[core]["cpus"])
    try:
        child = subprocess.Popen(launch_argv(request["id"], cpus, memory_max, perf, run_dir, command, scope),
                                 env=dict(os.environ, AXIOM_RUN_SCOPED="1"), pass_fds=list(held.values()))
        for core in held:
            pool.describe(core, request, child=child.pid)
        forward_signals(lambda signum: os.kill(child.pid, signum))
        child.wait()
    finally:
        for descriptor in held.values():
            os.close(descriptor)
    ended = time.time()
    measured = read_json(run_dir / "measure.json") or {}
    rc = measured.get("rc", child.returncode)
    record = {"lease": request["id"], "worker": worker, "kind": kind, "cores": sorted(held), "cpus": cpus,
              "ccds": sorted({pool.topology[core]["ccd"] for core in held}), "cmd": command,
              "queued": request["since"], "start": started, "end": ended, "waited_s": round(started - request["since"], 3),
              "wall_s": round(ended - started, 6), "rc": rc, "memory_peak": measured.get("peak"),
              "expected_peak": expected_peak, "memory_max": memory_max, "limit": request["limit"],
              "reserved_since": request.get("reserved_since"),
              "scope": f"core-lease-{request['id']}.scope" if scope else None,
              **parse_counters(run_dir / "perf.csv")}
    append_ledger(ledger, record)
    shutil.rmtree(run_dir, ignore_errors=True)
    return child.returncode if child.returncode >= 0 else 128 - child.returncode


def measure(run_dir, perf, command):
    """Runs inside the lease scope: counts the command and records the scope's peak memory before it disappears."""
    run_dir = Path(run_dir)
    try:  # admission overcommits (allowances): a run that outgrows it is killed before any shared service
        Path("/proc/self/oom_score_adj").write_text("1000")
    except OSError:
        pass
    argv = [perf, "stat", "-x,", "-e", ",".join(COUNTERS), "-o", str(run_dir / "perf.csv"), "--", *command] \
        if perf else command
    # The lease descriptors arrive without close-on-exec; passing them on keeps the lease with the command itself.
    child = subprocess.Popen(argv, start_new_session=True, close_fds=False)
    forward_signals(lambda signum: os.killpg(child.pid, signum))
    rc = child.wait()
    peak = None
    try:
        member = Path("/proc/self/cgroup").read_text().splitlines()[0].split("::", 1)[1]
        peak = int((CGROUP_ROOT / member.lstrip("/") / "memory.peak").read_text())
    except (OSError, IndexError, ValueError):
        pass
    write_json(run_dir / "measure.json", {"rc": rc, "peak": peak})
    return rc if rc >= 0 else 128 - rc


def core_ids(pool, text):
    """Physical cores named by a cpu list; a sibling cpu names its core."""
    owner = {cpu: core for core, info in pool.topology.items() for cpu in info["cpus"]}
    cores = []
    for cpu in parse_cpu_list(text):
        if cpu not in owner:
            raise LeaseError(f"no cpu {cpu}")
        if owner[cpu] not in cores:
            cores.append(owner[cpu])
    return cores


def hold(pool, worker, cores, scope):
    """Holds cores for a worker through one detached holder process per core."""
    with pool.decision():
        states = pool.snapshot()
        busy = {core: states[core] for core in cores if states[core]["state"] != "free"}
        if busy:
            raise LeaseError("taken: " + ", ".join(
                f"core {core} ({state['state']} {state.get('worker', '?')})" for core, state in busy.items()))
        for core in cores:
            lease = new_lease_id()
            descriptor = try_lock(pool.lock_path(core))
            argv = [sys.executable, "-I", str(Path(__file__).resolve()), "_holder", lease]
            if scope:
                argv = ["systemd-run", "--user", "--scope", "--quiet", "--collect",
                        f"--unit=core-hold-{core}-{lease}", *argv]
            try:
                holder = subprocess.Popen(argv, pass_fds=[descriptor], start_new_session=True,
                                          stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                          stderr=subprocess.DEVNULL)
                pool.describe(core, {"id": lease, "kind": "hold", "worker": worker}, holder=holder.pid)
            finally:
                os.close(descriptor)


def release(pool, worker, cores=None):
    """Ends a worker's holds (all, or those on the named cores) by signalling their holder processes."""
    with pool.decision():
        states = pool.snapshot()
        targets = {core: state for core, state in states.items()
                   if state["state"] == "hold" and state.get("worker") == worker and (cores is None or core in cores)}
        if cores is not None and set(cores) - set(targets):
            raise LeaseError(f"not held by {worker}: {sorted(set(cores) - set(targets))}")
        for core, state in targets.items():
            try:
                command = Path(f"/proc/{state['holder']}/cmdline").read_bytes().split(b"\0")
            except OSError:
                continue
            if b"_holder" not in command or state["lease"].encode() not in command:
                raise LeaseError(f"core {core}: pid {state['holder']} is not its holder")
            os.kill(state["holder"], signal.SIGTERM)
    deadline = time.monotonic() + RELEASE_WAIT_SECONDS
    for core in targets:
        while (descriptor := try_lock(pool.lock_path(core))) is None:
            if time.monotonic() > deadline:
                raise LeaseError(f"core {core} still held")
            time.sleep(0.05)
        os.close(descriptor)
    return sorted(targets)


def status(pool):
    with pool.decision():
        states = pool.snapshot()
        waiters = pool.waiters()
    config, available, now = pool.config(), mem_available(pool.meminfo), time.time()
    _, reserved = admissible(waiters, states, available, now, config["reserve_after"] * 60)
    end = shadow(states, available - pending(states) - ADMISSION_FLOOR_BYTES, reserved["expected_peak"],
                 now)[0] if reserved else math.inf
    return {"config": config, "mem_available": available, "reserved": reserved,
            "shadow": None if end == math.inf else end,
            "cores": [dict(states[core], core=core, cpus=pool.topology[core]["cpus"], ccd=pool.topology[core]["ccd"])
                      for core in sorted(states)],
            "waiters": waiters}


def print_status(report):
    config = report["config"]
    print(f"density {config['density']} timed CCDs {config['timed_ccds'] or 'all'} untimed CCDs "
          f"{config['untimed_ccds'] or 'all'} untimed threads {config['untimed_threads']} "
          f"MemAvailable {report['mem_available'] / 1e9:.1f} GB")
    for core in report["cores"]:
        since = time.strftime("%H:%M:%S", time.localtime(core["since"])) if "since" in core else ""
        print(f"core {core['core']:>3} cpus {format_cpu_list(core['cpus']):<8} ccd {core['ccd']} "
              f"{core['state']:<8} {core.get('worker', ''):<12} {since} {core.get('lease', '')}")
    for waiter in report["waiters"]:
        print(f"waiting {waiter['kind']} {waiter['worker']} threads {waiter['threads']} since "
              f"{time.strftime('%H:%M:%S', time.localtime(waiter['since']))}")
    reserved = report["reserved"]
    if reserved:
        since = reserved["since"] + report["config"]["reserve_after"] * 60
        end = report["shadow"]
        print(f"reserved {reserved['kind']} {reserved['worker']} peak {reserved['expected_peak'] / 1e9:.1f} GB since "
              f"{time.strftime('%H:%M:%S', time.localtime(since))}, expected start "
              f"{time.strftime('%H:%M:%S', time.localtime(end)) if end else 'unknown (unbounded leases)'}")


def set_pool(pool, density, timed_ccds, untimed_ccds, untimed_threads, reserve_after=None, per_thread=None):
    with pool.decision():
        config = pool.config()
        for key, value in (("density", density), ("timed_ccds", timed_ccds), ("untimed_ccds", untimed_ccds),
                           ("untimed_threads", untimed_threads), ("reserve_after", reserve_after),
                           ("per_thread", per_thread)):
            if value is not None:
                config[key] = None if value == "all" else value
        write_json(pool.root / "pool.json", config)
    return config


def ccd_list(text):
    return "all" if text == "all" else parse_cpu_list(text)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, help="shared pool root; else CORE_LEASE_ROOT or AXIOM_SMT_STATE/core-leases")
    parser.add_argument("--sysfs", type=Path, default=SYSFS_CPU, help="cpu topology tree")
    parser.add_argument("--meminfo", type=Path, default=MEMINFO)
    commands = parser.add_subparsers(dest="command", required=True)
    run_parser = commands.add_parser("run", help="run one command on leased cores")
    kind = run_parser.add_mutually_exclusive_group(required=True)
    kind.add_argument("--timed", action="store_true", help="one whole physical core, both siblings")
    kind.add_argument("--untimed", action="store_true", help="whole cores for --cores threads, capped")
    run_parser.add_argument("--worker", required=True)
    run_parser.add_argument("--cores", type=int, default=2, help="threads of an untimed run")
    run_parser.add_argument("--ccd", type=int, help="place a timed run on this CCD (paired arms)")
    run_parser.add_argument("--expect-peak", type=float, default=DEFAULT_EXPECTED_PEAK_BYTES / 1e9, metavar="GB")
    run_parser.add_argument("--memory-max", type=int, help="scope MemoryMax in bytes")
    run_parser.add_argument("--limit", type=float, metavar="SECONDS",
                            help="longest the run can take (default: from the command's timeout invocations)")
    run_parser.add_argument("--perf", default=os.environ.get("CORE_LEASE_PERF") or shutil.which("perf"),
                            help="perf binary for cycles:u, instructions:u and task-clock")
    run_parser.add_argument("--ledger", type=Path, help="JSONL ledger (default ROOT/ledger.jsonl)")
    run_parser.add_argument("--no-scope", action="store_true", help="run without a systemd user scope")
    run_parser.add_argument("argv", nargs=argparse.REMAINDER)
    hold_parser = commands.add_parser("hold", help="hold physical cores for a worker until released")
    hold_parser.add_argument("--worker", required=True)
    hold_parser.add_argument("--cores", required=True, help="cpu list; a sibling names its core")
    hold_parser.add_argument("--no-scope", action="store_true", help="holders without a systemd user scope")
    release_parser = commands.add_parser("release", help="end a worker's holds")
    release_parser.add_argument("--worker", required=True)
    release_parser.add_argument("--cores", help="only these cores (cpu list)")
    status_parser = commands.add_parser("status")
    status_parser.add_argument("--json", action="store_true")
    pool_parser = commands.add_parser("pool", help="set the density cap, the CCDs each kind may use and the reservation delay")
    pool_parser.add_argument("--density", type=int)
    pool_parser.add_argument("--timed-ccds", type=ccd_list, help="CCD list or all")
    pool_parser.add_argument("--untimed-ccds", type=ccd_list, help="CCD list or all")
    pool_parser.add_argument("--untimed-threads", type=int)
    pool_parser.add_argument("--per-thread", type=int, choices=(0, 1),
                             help="1: each hardware thread is a unit (a timed run takes one thread); 0: whole cores")
    pool_parser.add_argument("--reserve-after", type=int, metavar="MIN",
                             help="minutes the oldest waiter refused for memory waits before its peak is reserved")
    measure_parser = commands.add_parser("_measure")
    measure_parser.add_argument("run_dir")
    measure_parser.add_argument("perf")
    measure_parser.add_argument("argv", nargs=argparse.REMAINDER)
    holder_parser = commands.add_parser("_holder")
    holder_parser.add_argument("lease")
    args = parser.parse_args(argv)

    if args.command == "_holder":
        while True:
            signal.pause()
    command = getattr(args, "argv", None)
    if command and command[0] == "--":
        command = command[1:]
    if args.command == "_measure":
        return measure(args.run_dir, args.perf, command)
    try:
        root = args.root or os.environ.get("CORE_LEASE_ROOT")
        if not root:
            state = os.environ.get("AXIOM_SMT_STATE")
            if not state:
                raise LeaseError("set --root, CORE_LEASE_ROOT, or AXIOM_SMT_STATE for the shared pool")
            root = Path(state) / "core-leases"
        pool = Pool(root, meminfo=args.meminfo, sysfs=args.sysfs)
        if args.command == "run":
            if not command:
                raise LeaseError("no command after --")
            kind = "timed" if args.timed else "untimed"
            memory_max = args.memory_max or (TIMED_MEMORY_MAX_BYTES if args.timed else UNTIMED_MEMORY_MAX_BYTES)
            threads = 2 if args.timed else args.cores
            return run(pool, kind, args.worker, threads, int(args.expect_peak * 1e9), command, memory_max,
                       args.perf, not args.no_scope, args.ledger or pool.root / "ledger.jsonl",
                       args.ccd if args.timed else None, limit=args.limit)
        if args.command == "hold":
            hold(pool, args.worker, core_ids(pool, args.cores), not args.no_scope)
        elif args.command == "release":
            released = release(pool, args.worker, core_ids(pool, args.cores) if args.cores else None)
            print("released cores " + format_cpu_list(released))
        elif args.command == "status":
            report = status(pool)
            if args.json:
                print(json.dumps(report, indent=1, sort_keys=True))
            else:
                print_status(report)
        elif args.command == "pool":
            print(json.dumps(set_pool(pool, args.density, args.timed_ccds, args.untimed_ccds,
                                      args.untimed_threads, args.reserve_after, args.per_thread),
                             sort_keys=True))
    except LeaseError as error:
        print(f"core_lease: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
