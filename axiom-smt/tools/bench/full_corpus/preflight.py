#!/usr/bin/env python3
"""Verify and prepare a frozen full-corpus run before its first reservation."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
sys.path.insert(0, str(BENCH))
sys.path.insert(0, str(HERE))
import run
import full_protocol

TEMPLATE_PATH = HERE / "full-protocol-template.json"
TEMPLATE_SHA256 = "efddcc3a9726d44c9325a4fd83373bc74ce993d50cfe26c30f203a9b70eb0d9a"
SHIM_SHA256 = "f1c50accdd9d903f66710183a2339e56cb44fc8205a22f7611f4dd83fd94997e"
SOLVERS = frozenset(full_protocol.SOLVERS)
RESPONSE_POLICY = {name: {"status_exit_codes": [0],
                          "unsupported_exit_codes": [0, 1], "error_exit_codes": [0, 1]}
                   for name in SOLVERS}


def digest(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def verify_pin(pin):
    require(isinstance(pin, dict) and type(pin.get("bytes")) is int and pin["bytes"] >= 0
            and isinstance(pin.get("sha256"), str) and len(pin["sha256"]) == 64,
            "malformed file pin")
    path = Path(pin.get("resolved_path") or pin["path"])
    require(path.is_absolute() and path.is_file() and not path.is_symlink()
            and path.stat().st_size == pin["bytes"] and digest(path) == pin["sha256"],
            f"pinned file drift: {path}")
    if "resolved_path" in pin:
        require(Path(pin["path"]).resolve() == path.resolve(), f"pin resolution differs: {pin['path']}")
    return path.resolve()


def pinned(pins, path):
    resolved = Path(path).resolve()
    matches = [pin for pin in pins if Path(pin.get("resolved_path") or pin["path"]).resolve() == resolved]
    require(len(matches) == 1, f"missing or duplicate file pin: {path}")
    return matches[0]


def _source(template, manifest):
    require(manifest.get("source_pins") == template["source"], "source pins differ from template")
    for pin in template["source"].values():
        verify_pin(pin)


def _archive_and_payloads(template, root):
    cases = {case["identity"]: case for case in template["cases"]}
    require(len(cases) == len(template["cases"]), "duplicate original identity")
    payloads = root / "payloads"
    if payloads.exists():
        require(not payloads.is_symlink() and payloads.is_dir(), "unsafe payload directory")
        require(all(not path.is_symlink() and path.stat().st_uid == os.getuid()
                    for path in payloads.rglob("*")), "linked or unowned payload path")
        stage = None
    else:
        stage = root / ".payloads-preflight"
        require(not stage.exists(), "stale payload staging directory")
        stage.mkdir(mode=0o700)
    archive = Path(template["source"]["archive"]["path"])
    process = None
    try:
        if archive.suffix == ".zst":
            process = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE)
            source = tarfile.open(fileobj=process.stdout, mode="r|")
        else:
            source = tarfile.open(archive, mode="r:*")
        seen = set()
        with source:
            for member in source:
                identity = member.name
                require(identity in cases and identity not in seen and member.isfile()
                        and full_protocol.selection.safe_identity(identity),
                        f"unsafe, unexpected or duplicate archive member: {identity}")
                case = cases[identity]
                raw = source.extractfile(member).read()
                require(len(raw) == member.size == case["bytes"] and
                        hashlib.sha256(raw).hexdigest() == case["sha256"],
                        f"archive payload differs: {identity}")
                status = full_protocol.selection.STATUS.findall(raw)
                require(len(status) == 1 and status[0].decode() == case["status_label"],
                        f"archive status differs: {identity}")
                target = (stage or payloads) / identity
                if stage is not None:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(raw)
                else:
                    require(target.is_file() and not target.is_symlink() and
                            target.stat().st_size == len(raw) and digest(target) == case["sha256"],
                            f"materialized original differs: {target}")
                seen.add(identity)
        require(seen == set(cases), "archive population differs")
        if process is not None:
            stderr = process.stderr.read()
            require(process.wait() == 0, f"archive decompression failed: {stderr.decode(errors='replace')}")
        if stage is not None:
            stage.rename(payloads)
    finally:
        if process is not None:
            if process.poll() is None:
                process.kill()
                process.wait()
            process.stdout.close()
            process.stderr.close()
        if stage is not None and stage.exists():
            shutil.rmtree(stage)


def _qualified_comparators(template, pins, rows):
    comparator = template["comparators"]
    for name in ("cvc5", "z3"):
        closure = comparator["m08_binary_closure"][name]
        for key in ("binary", "wrapper"):
            if key in closure:
                pin = pinned(pins, closure[key]["path"])
                require(pin["sha256"] == closure[key]["sha256"] and
                        pin["bytes"] == closure[key]["bytes"], f"qualified {name} {key} differs")
        for dependency in (*closure.get("binary_dynamic_dependencies", []),
                           *closure.get("launcher_dynamic_dependencies", [])):
            pin = pinned(pins, dependency["path"])
            require(pin["sha256"] == dependency["sha256"] and
                    pin["bytes"] == dependency["bytes"], f"qualified {name} dependency differs")
        for command in closure.get("launcher_commands", {}).values():
            pin = pinned(pins, command["resolved_path"])
            require(pin["sha256"] == command["sha256"] and
                    pin["bytes"] == command["bytes"], f"qualified {name} launcher differs")
    for name in ("yices2", "opensmt"):
        qualified = comparator["qualified_binaries"][name]
        reader = comparator["qualified_closure"][name]["reader"]
        require(pinned(pins, reader)["sha256"] ==
                comparator["qualified_closure"][name]["reader_sha256"],
                f"qualified {name} closure reader differs")
        require(qualified["dynamic_dependencies"] == [] and
                comparator["qualified_closure"][name]["dynamic_dependencies"] == [],
                f"qualified {name} dependency closure differs")
        binaries = {row["request"]["argv"][4] for row in rows if row["solver"] == name}
        require(len(binaries) == 1, f"{name} binary path differs across requests")
        pin = pinned(pins, next(iter(binaries)))
        require(pin["sha256"] == qualified["executable_sha256"] and
                pin["bytes"] == qualified["executable_bytes"], f"qualified {name} binary differs")


def _runtime(manifest, pins):
    runtime = manifest.get("runtime_pins")
    require(isinstance(runtime, dict), "runtime pins absent")
    for name, active in (("python", sys.executable), ("runexec", shutil.which("runexec")),
                         ("taskset", shutil.which("taskset"))):
        require(active is not None and name in runtime, f"{name} runtime unavailable")
        pin = runtime[name]
        listed = pinned(pins, active)
        require(pin["sha256"] == listed["sha256"] and pin["bytes"] == listed["bytes"],
                f"{name} runtime pin differs")
        require(Path(active).resolve() == Path(pin.get("resolved_path") or pin["path"]).resolve(),
                f"{name} runtime path differs")
        if name == "python":
            require(active == pin["path"], "runtime Python launch spelling differs")
    observed = subprocess.run([shutil.which("runexec"), "--version"], stdin=subprocess.DEVNULL,
                              capture_output=True, text=True, timeout=2, check=True).stdout.strip()
    require(observed == runtime.get("runexec_version"), "BenchExec version differs")
    return observed


def _candidate_and_tools(manifest, pins, fixture):
    if not fixture:
        for path in (BENCH / "run.py", BENCH / "exec_solver.py", HERE / "preflight.py",
                     BENCH / "checkpoint" / "reference_job.py",
                     BENCH / "checkpoint" / "selection.py",
                     HERE / "execution.py", HERE / "corpus_score.py"):
            pinned(pins, path)
        candidate = manifest.get("candidate_pins")
        require(isinstance(candidate, dict) and set(candidate) == {
            "axiom_default_source", "axiom_default_binary", "axiom_proof_source",
            "axiom_proof_binary", "proof_validator", "model_validator"},
            "candidate or validator closure incomplete")
        for pin in candidate.values():
            listed = pinned(pins, pin["path"])
            require(pin["sha256"] == listed["sha256"] and pin["bytes"] == listed["bytes"],
                    "candidate or validator pin differs")
    else:
        require(manifest.get("scorer_path") is not None, "fixture scorer absent")
        pinned(pins, manifest["scorer_path"])
    shim = manifest.get("affinity_shim")
    require(isinstance(shim, dict), "affinity shim pin absent")
    shim_listed = pinned(pins, shim["path"])
    require(shim["sha256"] == shim_listed["sha256"] and shim["bytes"] == shim_listed["bytes"],
            "affinity shim pin differs")
    if not fixture:
        require(shim["sha256"] == SHIM_SHA256, "frozen affinity shim differs")


def _host(lanes, limits, runtime_version):
    require(len(lanes) in (1, 2) and all(isinstance(lane, list) and len(lane) == 4
                                          and all(type(cpu) is int and cpu >= 0 for cpu in lane)
                                          for lane in lanes), "invalid lane selection")
    cores = [core for lane in lanes for core in lane]
    require(len(set(cores)) == len(cores), "lanes overlap logical CPUs")
    effective = os.sched_getaffinity(0)
    siblings = run.check_physical_cores(cores, effective)
    require(all(not set(group).intersection(cores[index + 1:])
                for index, group in enumerate(siblings)), "lanes share physical cores")
    runner_env = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR",
                                                   "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS") if key in os.environ}
    observations = [run.cgroup_preflight(lane, runner_env) for lane in lanes]
    require(all({"cpu", "memory"} <= set(item.get("controllers", [])) and
                item.get("delegation") == "BenchExec user systemd scope" and
                item.get("cgroup_path") and item.get("parent_limits")
                for item in observations), "delegated CPU/memory controls unverified")
    allowance = limits["memory_bytes"] * len(lanes)
    require(allowance <= 60_000_000_000, "aggregate memory allowance exceeds 60 GB")
    require(all(item["host_memory_bytes"] >= allowance for item in observations),
            "host physical memory below aggregate allowance")
    for observation in observations:
        for parent in observation["parent_limits"]:
            memory = parent["memory_max"]
            quota, period = parent["cpu_max"].split()
            require(memory == "max" or int(memory) >= allowance,
                    f"parent memory.max below aggregate allowance: {parent['path']}")
            require(quota == "max" or int(quota) >= len(cores) * int(period),
                    f"parent cpu.max below aggregate lane count: {parent['path']}")
    with Path("/proc/meminfo").open() as source:
        available_kib = next(int(line.split()[1]) for line in source
                             if line.startswith("MemAvailable:"))
    require(available_kib * 1024 >= allowance, "host available memory below aggregate allowance")
    return {"lanes": observations, "effective_affinity": sorted(effective),
            "thread_siblings": [sorted(group) for group in siblings],
            "host_load": list(os.getloadavg()), "available_memory_bytes": available_kib * 1024,
            "runexec_version": runtime_version, "shared_host_affinity_is_proxy": True}


def _requests(template, manifest, root, lanes, pins, fixture):
    frozen = template["schedule"]["rows"]
    rows = manifest.get("requests")
    require(isinstance(rows, list) and len(rows) == len(frozen), "instantiated schedule length differs")
    require(len({row["run_id"] for row in rows}) == len(rows), "duplicate run ID")
    case_by_id = {case["case_id"]: case for case in template["cases"]}
    expected_env = template["request_template"]["env"]
    limits = template["base_limits"]
    for frozen_row, row in zip(frozen, rows):
        require({key: row.get(key) for key in frozen_row} == frozen_row and
                set(row) == set(frozen_row) | {"request"},
                f"instantiated row differs: {frozen_row['run_id']}")
        run_id = row["run_id"]
        require(run.RUN_ID.fullmatch(run_id) is not None and run_id not in (".", ".."), "unsafe run ID")
        request = row["request"]
        lane = lanes[int(row["shard"].split("-")[-1]) % len(lanes)]
        cwd = root / "runs" / run_id
        original = root / "payloads" / case_by_id[row["case_id"]]["identity"]
        expected = {"run_id": run_id, "cwd": str(cwd), "output_dir": str(root / "results"),
                    "physical_cores": lane, "cpu_seconds": limits["cpu_seconds"],
                    "wall_seconds": limits["wall_seconds"], "memory_bytes": limits["memory_bytes"],
                    "supervisor_deadline_seconds": limits["outer_seconds"],
                    "cleanup_seconds": limits["cleanup_seconds"]}
        for key, value in expected.items():
            require(request.get(key) == value, f"{run_id} request {key} differs")
        require(set(request) <= set(expected) | {"argv", "env", "tool_version"} and
                isinstance(request.get("env"), dict), f"{run_id} request fields differ")
        env = {key: (str(cwd) if value == "{cwd}" else value)
               for key, value in expected_env.items()}
        require(request["env"] == env, f"{run_id} environment differs")
        argv = request.get("argv")
        require(isinstance(argv, list) and len(argv) >= 6 and
                argv[:4] == [manifest["runtime_pins"]["python"]["path"],
                             manifest["affinity_shim"]["path"],
                             str(root / "results" / run_id / "comparator-affinity.json"),
                             ",".join(map(str, lane))], f"{run_id} affinity wrapper differs")
        for path in (argv[0], argv[1], argv[4]):
            pinned(pins, path)
        if row["solver"] == "axiom" and not fixture:
            require(Path(argv[4]).resolve() ==
                    Path(manifest["candidate_pins"]["axiom_default_binary"]["path"]).resolve(),
                    "Axiom default binary differs from candidate pin")
        solver_argv = template["request_template"]["argv"][row["solver"]]
        expanded = [str(original) if part == "{original_file}" else
                    argv[4] if part in ("{binary}", "{axiom_default_binary}") else part
                    for part in solver_argv]
        require(argv[4:] == expanded, f"{run_id} solver argv or flags differ")
        require(original.is_file() and not original.is_symlink(),
                f"{run_id} original differs")
    if not fixture:
        require(len(rows) == template["schedule"]["base_request_count"], "selected manifest incomplete")
    return case_by_id


def preflight(manifest_path):
    manifest_path = Path(manifest_path).resolve()
    manifest_sha256 = digest(manifest_path)
    manifest = json.loads(manifest_path.read_text())
    fixture = manifest.get("synthetic_fixture") is True
    template_path = Path(manifest["template_path"]).resolve() if fixture else TEMPLATE_PATH
    require(fixture or manifest.get("synthetic_fixture") is None, "invalid fixture marker")
    template_sha256 = digest(template_path)
    require(manifest.get("template_sha256") == template_sha256 and
            (fixture or template_sha256 == TEMPLATE_SHA256), "frozen template hash differs")
    template = json.loads(template_path.read_text())
    if not fixture:
        require(template == full_protocol.template(), "frozen template reconstruction differs")
    else:
        require(template.get("kind") == "synthetic fixture" and
                all(not case["case_id"].startswith("full-") for case in template["cases"]),
                "fixture cannot represent selected originals")
    if not fixture:
        template = full_protocol.resolve_paths(template)
    root = Path(manifest["root"])
    require(root.is_absolute() and root.resolve() == root and
            str(root) == template["request_template"]["root"], "unsafe or changed root")
    protected = os.environ.get("AXIOM_SMT_PROTECTED_ROOT")
    if protected:
        require(not root.is_relative_to(Path(protected).resolve()), "protected run root")
    if fixture:
        require(Path("/tmp") in root.parents, "synthetic fixture root must be under /tmp")
    require(not root.is_symlink(), "linked run root")
    _source(template, manifest)
    pins = manifest.get("file_pins")
    require(isinstance(pins, list) and pins, "file pins absent")
    for pin in pins:
        verify_pin(pin)
    _candidate_and_tools(manifest, pins, fixture)
    version = _runtime(manifest, pins)
    lanes = manifest.get("selected_lanes")
    require(isinstance(lanes, list) and all(isinstance(lane, list) for lane in lanes),
            "selected lanes malformed")
    require(manifest.get("response_conventions") == RESPONSE_POLICY and
            set(RESPONSE_POLICY) == set(template["request_template"]["solver_order"]),
            "solver response policy differs")
    root.mkdir(parents=True, exist_ok=True)
    require(root.is_dir() and not root.is_symlink() and root.stat().st_uid == os.getuid(),
            "unowned run root")
    _archive_and_payloads(template, root)
    _qualified_comparators(template, pins, manifest["requests"])
    case_by_id = _requests(template, manifest, root, lanes, pins, fixture)
    host = _host(lanes, template["base_limits"], version)
    run_root = root / "runs"
    require(not run_root.is_symlink(), "linked run directory")
    run_root.mkdir(exist_ok=True)
    prepared = {"template": template, "manifest": manifest, "manifest_path": manifest_path,
                "root": root, "lanes": lanes, "host": host, "case_by_id": case_by_id,
                "template_path": template_path, "template_sha256": template_sha256,
                "manifest_sha256": manifest_sha256}
    if (root / "results").exists():
        import execution
        prior = execution.audit(prepared)
        spent = (set(prior["partition"]["valid_finished"]) |
                 set(prior["partition"]["reserved_unfinished"]))
    else:
        spent = set()
    for row in manifest["requests"]:
        cwd = run_root / row["run_id"]
        require(not cwd.is_symlink(), f"linked cwd: {cwd}")
        cwd.mkdir(exist_ok=True)
        if row["run_id"] not in spent:
            require(not any(cwd.iterdir()), f"occupied cwd: {cwd}")
        run.validate_request(row["request"])
    require(digest(manifest_path) == manifest_sha256 and digest(template_path) == template_sha256,
            "preflight packet changed")
    return prepared
