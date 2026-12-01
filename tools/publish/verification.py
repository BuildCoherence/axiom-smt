#!/usr/bin/env python3
"""Select full verification or validate reuse of a complete hosted proof."""

import argparse
from datetime import datetime, timedelta, timezone
import fnmatch
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

import scan
import source_tree


SOURCE_IMPL = getattr(source_tree, "SOURCE", source_tree)
SNAPSHOT_SCHEMA = "axiom-smt-verification-status/1"
DECISION_SCHEMA = "axiom-smt-verification-decision/1"
MAX_PROOF_AGE = timedelta(days=10)
MAX_SNAPSHOT_AGE = timedelta(minutes=15)
MAX_METADATA_ROWS = 1000
MAX_RUN_ATTEMPTS = 20
WORKFLOW = ".github/workflows/ci.yml"
FULL_MARKER = "Full verification completed"
REUSE_MARKER = "Reused verification completed"
SHA = re.compile(r"[0-9a-f]{40}\Z")
SOURCE = re.compile(r"st1:[0-9a-f]{64}\Z")
PROOF_KEY = re.compile(r"pi1:[0-9a-f]{64}\Z")
REPOSITORY = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")
RELAY = re.compile(r"relay/(?:full-)?[0-9]+\Z")
REPAIR_RELAY = re.compile(r"relay/full-[0-9]+\Z")
PRODUCTS = ("plain", "proofs", "certify", "proofs-certify")
HEAVY_FAMILIES = frozenset(("clippy", "archive", "test", "account"))
FAST_FAMILIES = frozenset(("decision", "checks", "python"))
FULL_JOB_NAMES = frozenset(("decision", "checks", "python", "account", "ci")) | frozenset(
    [f"clippy ({feature})" for feature in (*PRODUCTS, "all")]
    + [f"archive ({feature})" for feature in PRODUCTS]
    + [f"test ({feature}, {index})" for feature in PRODUCTS for index in range(1, 5)])
PROOF_SINGLE_FILES = (
    ".config/nextest.toml", WORKFLOW, "flake.nix", "tools/bench/bv_product.rs",
    "tools/bench/test_bv_product.py", "tools/bench/nextest_gate.py",
    "tools/publish/ci_checks.py", "tools/publish/ci_test_source.py", "tools/publish/measure.py",
    "tools/publish/verification.py", "tools/publish/tool_tests.py", "tools/publish/python-tiers.json",
    "tools/publish/python-skips.json",
)
PROOF_DIRECTORIES = ("axiom-smt/tests/", "crates/axiom-smt/tests/", "crates/native-consumer/tests/", "tools/gate/", "nix/")
RUN_STATUSES = frozenset(("queued", "in_progress", "waiting", "pending", "requested", "completed"))


class VerificationError(ValueError):
    pass


def utc_now() -> datetime:
    return datetime.now(timezone.utc)


def timestamp(value: Any) -> datetime:
    if not isinstance(value, str):
        raise VerificationError("verification timestamp must be a timezone-aware string")
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError as error:
        raise VerificationError("invalid verification timestamp") from error
    if parsed.tzinfo is None or parsed.utcoffset() is None:
        raise VerificationError("verification timestamp lacks a timezone")
    return parsed.astimezone(timezone.utc)


def iso(value: datetime) -> str:
    return value.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


def positive(value: Any) -> bool:
    return type(value) is int and value > 0


def sha(value: Any) -> bool:
    return isinstance(value, str) and SHA.fullmatch(value) is not None


def valid_repository(value: Any) -> bool:
    return isinstance(value, str) and REPOSITORY.fullmatch(value) is not None


def json_object(pairs: list[tuple[str, Any]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError("duplicate verification JSON field")
        result[key] = value
    return result


def parse_json(value: bytes | str) -> Any:
    try:
        return json.loads(value, object_pairs_hook=json_object)
    except (ValueError, TypeError, UnicodeError) as error:
        raise VerificationError("invalid verification JSON") from error


def _tree(repo: Path, revision: str) -> dict[str, tuple[str, bytes]]:
    git = SOURCE_IMPL.Git(repo)
    entries = {}
    for raw in git.run("ls-tree", "-rzt", "--full-tree", revision).split(b"\0"):
        if not raw:
            continue
        header, path_raw = raw.split(b"\t", 1)
        mode, kind, oid = header.decode("ascii").split()
        path = git.path(path_raw)
        entries[path] = (mode, kind, oid)
    registry = "tools/publish/python-tiers.json"
    result = {path: (mode, b"") for path, (mode, _, _) in entries.items()}
    if registry in entries and entries[registry][1] == "blob":
        result[registry] = (entries[registry][0], git.blob(entries[registry][2]))
    singles, prefixes, patterns = _selectors(result)
    for path, (mode, kind, oid) in entries.items():
        if kind == "blob" and _selected(path, singles, prefixes, patterns):
            result[path] = (mode, git.blob(oid))
    return result


def _selectors(files: dict[str, tuple[str, bytes]]) -> tuple[set[str], set[str], set[str]]:
    registry_path = "tools/publish/python-tiers.json"
    extras = set()
    patterns = set()
    prefixes = set(PROOF_DIRECTORIES)
    if registry_path in files:
        try:
            registry = parse_json(files[registry_path][1])
            if registry["schema"] != 1 or not isinstance(registry["modules"], dict):
                raise VerificationError("unknown Python tier registry")
            if any(not isinstance(name, str) or not name.startswith("tools/") or ".." in Path(name).parts
                   or not name.endswith(".py") or tier not in ("fast", "full")
                   for name, tier in registry["modules"].items()):
                raise VerificationError("invalid Python module tier")
            extras.update(name for name, tier in registry["modules"].items() if tier == "full")
            if not isinstance(registry.get("full_inputs", []), list):
                raise VerificationError("invalid full Python input list")
            for path in registry.get("full_inputs", []):
                if (not isinstance(path, str) or not path or path.startswith("/") or ".." in Path(path).parts
                        or "\n" in path or "\r" in path):
                    raise VerificationError("unsafe full Python proof input")
                if path.endswith("/"):
                    prefixes.add(path)
                elif any(character in path for character in "*?["):
                    patterns.add(path)
                else:
                    extras.add(path)
        except (KeyError, TypeError) as error:
            raise VerificationError("invalid Python proof-input registry") from error
    singles = set(PROOF_SINGLE_FILES) | extras
    return singles, prefixes, patterns


def _selected(path: str, singles: set[str], prefixes: set[str], patterns: set[str]) -> bool:
    return path in singles or any(path.startswith(prefix) for prefix in prefixes) or any(
        fnmatch.fnmatchcase(path, pattern) for pattern in patterns)


def proof_digest(files: dict[str, tuple[str, bytes]], solver_source: str) -> str:
    if not isinstance(solver_source, str) or not SOURCE.fullmatch(solver_source):
        raise VerificationError("invalid solver source identity")
    singles, prefixes, patterns = _selectors(files)
    lines = ["source " + solver_source]
    for path, (mode, data) in files.items():
        ancestor = any(item.startswith(path + "/") for item in singles | prefixes)
        glob_boundary = any(path.startswith(re.split(r"[*?\[]", pattern, maxsplit=1)[0])
                            or re.split(r"[*?\[]", pattern, maxsplit=1)[0].startswith(path + "/") for pattern in patterns)
        if mode == "120000" and (_selected(path, singles, prefixes, patterns) or ancestor or glob_boundary):
            raise VerificationError("proof inputs require regular files and directories")
        if mode == "040000" and path in singles:
            raise VerificationError("proof inputs require regular files")
        if not _selected(path, singles, prefixes, patterns) or mode == "040000":
            continue
        if (path.endswith(".md") and path.startswith(("tools/gate/", "nix/")) and path not in singles
                and not any(fnmatch.fnmatchcase(path, pattern) for pattern in patterns)):
            continue
        if "\n" in path or "\r" in path or mode not in ("100644", "100755"):
            raise VerificationError("proof inputs require regular single-line paths")
        lines.append(f"{mode} {hashlib.sha256(data).hexdigest()} {path}")
    lines.extend("absent " + path for path in singles if path not in files)
    lines.extend("pattern " + pattern for pattern in patterns)
    payload = "\n".join(sorted(lines, key=lambda item: item.encode("utf-8"))) + "\n"
    return "pi1:" + hashlib.sha256(payload.encode()).hexdigest()


def proof_inputs(repo: Path, revision: str) -> str:
    """Hash full-verification inputs without changing the historical solver key."""
    try:
        if sha(revision):
            return _committed_proof(str(repo.resolve()), revision)
        return proof_digest(_tree(repo, revision), source_tree.from_commit(repo, revision))
    except (scan.InputError, SOURCE_IMPL.InputError, OSError, UnicodeError) as error:
        raise VerificationError("cannot read committed verification inputs") from error


def proof_inputs_from_directory(root: Path) -> str:
    """Hash the same proof inputs from actual local working files."""
    root = root.resolve()
    registry = "tools/publish/python-tiers.json"
    files = {}

    def read(path: Path) -> None:
        if any(parent.is_symlink() for parent in path.parents if parent != root and parent.is_relative_to(root)):
            raise VerificationError("proof inputs require regular parent directories")
        if not path.exists() and not path.is_symlink():
            return
        info = path.lstat()
        name = path.relative_to(root).as_posix()
        if stat.S_ISLNK(info.st_mode):
            files[name] = ("120000", os.readlink(path).encode())
        elif stat.S_ISDIR(info.st_mode):
            files[name] = ("040000", b"")
        elif stat.S_ISREG(info.st_mode):
            files[name] = ("100755" if info.st_mode & stat.S_IXUSR else "100644", path.read_bytes())
        else:
            raise VerificationError("proof inputs require regular files")

    read(root / registry)
    singles, prefixes, patterns = _selectors(files)
    for name in singles:
        read(root / name)
    directories = set(prefixes)
    for pattern in patterns:
        literal = re.split(r"[*?\[]", pattern, maxsplit=1)[0]
        directories.add(literal if literal.endswith("/") else str(Path(literal).parent))
    for directory in directories:
        base = root / directory
        if base.is_symlink():
            raise VerificationError("proof inputs require regular directories")
        if not base.exists():
            continue
        for parent, names, paths in os.walk(base, followlinks=False):
            names[:] = [name for name in names if name not in ("target", "__pycache__", ".git")]
            for name in (*names, *paths):
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if _selected(relative, singles, prefixes, patterns) or path.is_symlink():
                    read(path)
    return proof_digest(files, source_tree.from_directory(root))


@functools.lru_cache(maxsize=32)
def _committed_proof(repo: str, revision: str) -> str:
    return proof_digest(_tree(Path(repo), revision), source_tree.from_commit(Path(repo), revision))


def ancestor(repo: Path, older: str, newer: str) -> bool:
    if not sha(older) or not sha(newer):
        return False
    try:
        SOURCE_IMPL.Git(repo).run("merge-base", "--is-ancestor", older, newer)
        return True
    except (scan.InputError, SOURCE_IMPL.InputError):
        return False


def _page(reader: Any, endpoint: str, field: str) -> list[dict]:
    rows = []
    page = 1
    while True:
        separator = "&" if "?" in endpoint else "?"
        data = parse_json(reader.api(endpoint + separator + urlencode({"per_page": 100, "page": page})))
        values = data.get(field) if isinstance(data, dict) else None
        total = data.get("total_count") if isinstance(data, dict) else None
        if not isinstance(values, list) or any(not isinstance(value, dict) for value in values):
            raise VerificationError("invalid Actions metadata page")
        if type(total) is not int or total < 0 or len(values) > 100:
            raise VerificationError("invalid Actions metadata count")
        rows.extend(values)
        if len(rows) > MAX_METADATA_ROWS:
            raise VerificationError("Actions metadata exceeds the bounded query")
        if len(values) < 100:
            if len(rows) != total:
                raise VerificationError("incomplete Actions metadata pagination")
            return rows
        if len(rows) >= total:
            if len(rows) != total:
                raise VerificationError("inconsistent Actions metadata pagination")
            return rows
        page += 1


def _run_shape(run: dict, expected_repo: str, now: datetime) -> None:
    if (not isinstance(run, dict) or not positive(run.get("id")) or not positive(run.get("run_attempt"))
            or not sha(run.get("head_sha")) or not isinstance(run.get("head_branch"), str)
            or run.get("status") not in RUN_STATUSES or not isinstance(run.get("event"), str)
            or not isinstance(run.get("path"), str)):
        raise VerificationError("invalid Actions run metadata")
    for name in ("repository", "head_repository"):
        value = run.get(name)
        if not isinstance(value, dict) or not valid_repository(value.get("full_name")):
            raise VerificationError("missing Actions run repository identity")
    if run["repository"]["full_name"].casefold() != expected_repo.casefold():
        raise VerificationError("Actions run belongs to a different repository")
    created, updated = timestamp(run.get("created_at")), timestamp(run.get("updated_at"))
    if created > updated or updated > now:
        raise VerificationError("future or reversed Actions run timestamps")
    conclusion = run.get("conclusion")
    if (run["status"] == "completed") != isinstance(conclusion, str):
        raise VerificationError("inconsistent Actions run completion")


def _trusted(run: dict, expected_repo: str) -> bool:
    if (run["head_repository"]["full_name"].casefold() != expected_repo.casefold()
            or run["path"].split("@", 1)[0] != WORKFLOW):
        return False
    if run["event"] == "push":
        return RELAY.fullmatch(run["head_branch"]) is not None
    return run["event"] in ("schedule", "workflow_dispatch") and run["head_branch"] == "main"


def _requests_full(run: dict) -> bool:
    return run["event"] in ("schedule", "workflow_dispatch") or (
        run["event"] == "push" and REPAIR_RELAY.fullmatch(run["head_branch"]) is not None)


def validate_snapshot(snapshot: dict, repository: str | None = None, main_sha: str | None = None,
                      now: datetime | None = None) -> None:
    """Require a fresh, coherent metadata snapshot for the expected repository."""
    now = now or utc_now()
    if (repository is not None and not valid_repository(repository)) or (main_sha is not None and not sha(main_sha)):
        raise VerificationError("invalid expected snapshot identity")
    if (not isinstance(snapshot, dict) or set(snapshot) != {"schema", "repository", "main_sha", "fetched_at", "runs"}
            or snapshot["schema"] != SNAPSHOT_SCHEMA or not valid_repository(snapshot["repository"])
            or not sha(snapshot["main_sha"]) or not isinstance(snapshot["runs"], list)):
        raise VerificationError("invalid verification status snapshot")
    if repository is not None and snapshot["repository"].casefold() != repository.casefold():
        raise VerificationError("verification snapshot repository differs")
    if main_sha is not None and snapshot["main_sha"] != main_sha:
        raise VerificationError("verification snapshot main differs")
    fetched = timestamp(snapshot["fetched_at"])
    if fetched > now or now - fetched > MAX_SNAPSHOT_AGE:
        raise VerificationError("verification snapshot is future-dated or older than 15 minutes")
    seen = set()
    identities = {}
    for entry in snapshot["runs"]:
        if not isinstance(entry, dict) or set(entry) != {"run", "jobs"} or not isinstance(entry["jobs"], list):
            raise VerificationError("invalid verification run entry")
        run = entry["run"]
        _run_shape(run, snapshot["repository"], now)
        identity = (run["id"], run["run_attempt"])
        if identity in seen:
            raise VerificationError("duplicate workflow run attempt")
        seen.add(identity)
        immutable = (run["head_sha"], run["head_branch"], run["event"], run["path"], timestamp(run["created_at"]),
                     run["repository"]["full_name"].casefold(), run["head_repository"]["full_name"].casefold())
        if run["id"] in identities and identities[run["id"]] != immutable:
            raise VerificationError("workflow attempt changed immutable run identity")
        identities[run["id"]] = immutable
        if any(not isinstance(job, dict) for job in entry["jobs"]):
            raise VerificationError("invalid Actions job metadata")


def _completed_job(job: dict, run: dict) -> bool:
    if (not positive(job.get("run_id")) or job["run_id"] != run["id"]
            or not positive(job.get("run_attempt", run["run_attempt"]))
            or job.get("run_attempt", run["run_attempt"]) != run["run_attempt"]
            or job.get("head_sha") != run["head_sha"] or job.get("status") != "completed"):
        return False
    try:
        started, completed = timestamp(job.get("started_at")), timestamp(job.get("completed_at"))
        return timestamp(run["created_at"]) <= started <= completed <= timestamp(run["updated_at"])
    except VerificationError:
        return False


def _marker(job: dict, name: str) -> bool:
    steps = job.get("steps")
    if not isinstance(steps, list):
        return False
    matches = [step for step in steps if isinstance(step, dict) and step.get("name") == name]
    if (len(matches) != 1 or matches[0].get("status") != "completed" or matches[0].get("conclusion") != "success"
            or not positive(matches[0].get("number"))):
        return False
    try:
        return (timestamp(job["started_at"]) <= timestamp(matches[0].get("started_at"))
                <= timestamp(matches[0].get("completed_at")) <= timestamp(job["completed_at"]))
    except VerificationError:
        return False


def _complete_jobs(entry: dict) -> tuple[dict[str, dict], datetime] | None:
    run, jobs = entry["run"], entry["jobs"]
    if run["status"] != "completed" or run["conclusion"] != "success":
        return None
    indexed = {}
    ids = set()
    completed = []
    for job in jobs:
        name, identifier = job.get("name"), job.get("id")
        if (not isinstance(name, str) or name in indexed or not positive(identifier) or identifier in ids
                or not _completed_job(job, run) or job.get("conclusion") != "success"):
            return None
        try:
            started, finished = timestamp(job.get("started_at")), timestamp(job.get("completed_at"))
        except VerificationError:
            return None
        if started > finished or finished > timestamp(run["updated_at"]) or started < timestamp(run["created_at"]):
            return None
        indexed[name] = job
        ids.add(identifier)
        completed.append(finished)
    if set(indexed) != FULL_JOB_NAMES:
        return None
    if not _marker(indexed["ci"], FULL_MARKER):
        return None
    return indexed, max(completed)


def _likely_full(jobs: list[dict]) -> bool:
    expected = {f"archive ({feature})" for feature in PRODUCTS} | {
        f"test ({feature}, {index})" for feature in PRODUCTS for index in range(1, 5)}
    return expected <= {job.get("name") for job in jobs if job.get("conclusion") == "success"}


def collect(reader: Any, repository: str, main_sha: str, now: datetime | None = None,
            run_id: int | None = None) -> dict:
    """Read complete run attempts through a metadata-only Actions reader."""
    if not valid_repository(repository) or not sha(main_sha) or (run_id is not None and not positive(run_id)):
        raise VerificationError("invalid status repository or main")
    runs = _page(reader, "actions/workflows/ci.yml/runs", "workflow_runs")
    if run_id is not None and not any(run.get("id") == run_id for run in runs):
        selected = parse_json(reader.api(f"actions/runs/{run_id}"))
        if not isinstance(selected, dict) or selected.get("id") != run_id:
            raise VerificationError("selected Actions run identity differs")
        runs.append(selected)
    scheduled = parse_json(reader.api("actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1"))
    if (not isinstance(scheduled, dict) or not isinstance(scheduled.get("workflow_runs"), list)
            or type(scheduled.get("total_count")) is not int or scheduled["total_count"] < len(scheduled["workflow_runs"])):
        raise VerificationError("invalid latest scheduled workflow metadata")
    if len(scheduled["workflow_runs"]) > 1:
        raise VerificationError("ambiguous latest scheduled workflow metadata")
    for run in runs:
        _run_shape(run, repository, now or utc_now())
    ordered = sorted(runs, key=lambda run: run["id"], reverse=True)
    if scheduled["workflow_runs"]:
        latest = scheduled["workflow_runs"][0]
        if not any(run.get("id") == latest.get("id") for run in ordered):
            ordered.append(latest)
            ordered.sort(key=lambda run: run["id"], reverse=True)
    entries = []
    seen = set()
    found_full = False
    scheduled_id = scheduled["workflow_runs"][0].get("id") if scheduled["workflow_runs"] else None
    for run in ordered:
        clock = now or utc_now()
        _run_shape(run, repository, clock)
        if not _trusted(run, repository):
            continue
        if (found_full and run["id"] not in (scheduled_id, run_id)
                and not _requests_full(run)):
            continue
        count = run["run_attempt"]
        if count > MAX_RUN_ATTEMPTS:
            raise VerificationError("workflow attempt history exceeds the bounded query")
        for attempt in range(count, 0, -1):
            current = run if attempt == count else parse_json(reader.api(f"actions/runs/{run['id']}/attempts/{attempt}"))
            _run_shape(current, repository, now or utc_now())
            if current["id"] != run["id"] or current["run_attempt"] != attempt:
                raise VerificationError("workflow attempt identity differs")
            identity = (current["id"], attempt)
            if identity in seen:
                continue
            seen.add(identity)
            jobs = []
            if current["status"] == "completed" and current["conclusion"] == "success":
                jobs = _page(reader, f"actions/runs/{current['id']}/attempts/{attempt}/jobs", "jobs")
            entries.append({"run": current, "jobs": jobs})
            found_full |= _likely_full(jobs)
    snapshot = {"schema": SNAPSHOT_SCHEMA, "repository": repository, "main_sha": main_sha,
                "fetched_at": iso(now or utc_now()), "runs": entries}
    validate_snapshot(snapshot, repository, main_sha, now)
    return snapshot


def full_proofs(snapshot: dict, repo: Path, tip: str, now: datetime | None = None) -> list[dict]:
    clock = now or utc_now()
    result = []
    for entry in snapshot["runs"]:
        run = entry["run"]
        if not _trusted(run, snapshot["repository"]) or not ancestor(repo, run["head_sha"], tip):
            continue
        complete = _complete_jobs(entry)
        if complete is None:
            continue
        _, finished = complete
        if finished > clock:
            raise VerificationError("full proof completes in the future")
        result.append({"sha": run["head_sha"], "run_id": run["id"], "run_attempt": run["run_attempt"],
                       "verified_at": iso(finished), "source_tree": source_tree.from_commit(repo, run["head_sha"]),
                       "proof_inputs": proof_inputs(repo, run["head_sha"]), "event": run["event"], "branch": run["head_branch"]})
    return sorted(result, key=lambda proof: (timestamp(proof["verified_at"]), proof["run_id"], proof["run_attempt"]), reverse=True)


def _blocking_failure(snapshot: dict, proofs: list[dict]) -> datetime | None:
    failed = [timestamp(entry["run"]["updated_at"]) for entry in snapshot["runs"]
              if _trusted(entry["run"], snapshot["repository"])
              and _requests_full(entry["run"])
              and entry["run"]["status"] == "completed" and entry["run"]["conclusion"] != "success"]
    if not failed:
        return None
    latest = max(failed)
    return latest if not any(timestamp(proof["verified_at"]) > latest for proof in proofs) else None


def decide(repo: Path, tip: str, snapshot: dict, event: str = "push", repair: bool = False,
           branch: str = "", now: datetime | None = None) -> dict:
    """Select full work or a fresh complete proof of identical inputs."""
    clock = now or utc_now()
    validate_snapshot(snapshot, now=clock)
    if (not sha(tip) or event not in ("prepare", "push", "schedule", "workflow_dispatch") or type(repair) is not bool
            or not isinstance(branch, str)):
        raise VerificationError("invalid verification decision context")
    if not ancestor(repo, snapshot["main_sha"], tip):
        raise VerificationError("snapshot main is not an ancestor of the candidate")
    solver, inputs = source_tree.from_commit(repo, tip), proof_inputs(repo, tip)
    proofs = full_proofs(snapshot, repo, tip, clock)
    failed = _blocking_failure(snapshot, proofs)
    expired = bool(proofs) and clock - timestamp(proofs[0]["verified_at"]) > MAX_PROOF_AGE
    forced_ref = bool(REPAIR_RELAY.fullmatch(branch))
    if event == "prepare" and not repair and (failed is not None or expired):
        raise VerificationError("full verification is red or the full proof is older than 10 days; fresh full local checks and --repair are required")
    decision = {"schema": DECISION_SCHEMA, "tip": tip, "source_tree": solver, "proof_inputs": inputs,
                "mode": "full", "reason": "no matching complete full proof", "repair": repair,
                "blocking_failed_at": iso(failed) if failed else None, "proof": None}
    if repair:
        decision["reason"] = "explicit repair relay"
    elif forced_ref:
        decision["reason"] = "explicit full relay ref"
    elif event in ("schedule", "workflow_dispatch"):
        decision["reason"] = "scheduled or on-demand full verification"
    elif failed is not None:
        decision["reason"] = "full verification is red"
    elif expired:
        decision["reason"] = "full proof is older than 10 days"
    else:
        for proof in proofs:
            if (proof["source_tree"] == solver and proof["proof_inputs"] == inputs
                    and clock - timestamp(proof["verified_at"]) <= MAX_PROOF_AGE):
                decision.update(mode="reuse", reason="identical fully verified inputs", proof=proof)
                break
    validate_decision(repo, tip, decision, clock, branch)
    return decision


def validate_decision(repo: Path, tip: str, decision: dict, now: datetime | None = None, branch: str = "") -> None:
    """Check a decision's typed identity and immutable Git provenance."""
    fields = {"schema", "tip", "source_tree", "proof_inputs", "mode", "reason", "repair", "blocking_failed_at", "proof"}
    if (not isinstance(decision, dict) or set(decision) != fields or decision["schema"] != DECISION_SCHEMA
            or not sha(tip) or not isinstance(branch, str) or decision["tip"] != tip or decision["mode"] not in ("full", "reuse")
            or type(decision["repair"]) is not bool or not isinstance(decision["reason"], str) or not decision["reason"]
            or decision["source_tree"] != source_tree.from_commit(repo, tip)
            or decision["proof_inputs"] != proof_inputs(repo, tip)):
        raise VerificationError("verification decision does not bind the candidate inputs")
    clock = now or utc_now()
    if decision["blocking_failed_at"] is not None and timestamp(decision["blocking_failed_at"]) > clock:
        raise VerificationError("verification failure is future-dated")
    if REPAIR_RELAY.fullmatch(branch) and decision["mode"] != "full":
        raise VerificationError("full relay ref lost its full decision")
    if decision["mode"] == "full":
        if decision["proof"] is not None:
            raise VerificationError("full decision must not claim a reused proof")
        return
    proof = decision["proof"]
    proof_fields = {"sha", "run_id", "run_attempt", "verified_at", "source_tree", "proof_inputs", "event", "branch"}
    if (decision["repair"] or decision["blocking_failed_at"] is not None or not isinstance(proof, dict)
            or set(proof) != proof_fields or not sha(proof.get("sha")) or not positive(proof.get("run_id"))
            or not positive(proof.get("run_attempt")) or proof.get("event") not in ("push", "schedule", "workflow_dispatch")
            or not isinstance(proof.get("branch"), str) or not ancestor(repo, proof["sha"], tip)
            or proof.get("source_tree") != source_tree.from_commit(repo, proof["sha"])
            or proof.get("proof_inputs") != proof_inputs(repo, proof["sha"])
            or proof["source_tree"] != decision["source_tree"] or proof["proof_inputs"] != decision["proof_inputs"]):
        raise VerificationError("invalid reused full-proof provenance")
    completed = timestamp(proof["verified_at"])
    if completed > clock or clock - completed > MAX_PROOF_AGE:
        raise VerificationError("reused full proof is future-dated or expired")
    if (proof["event"] == "push" and not RELAY.fullmatch(proof["branch"])) or (
            proof["event"] != "push" and proof["branch"] != "main"):
        raise VerificationError("reused proof has an untrusted workflow ref")


def validate_ci_needs(repo: Path, tip: str, needs: dict, decision: dict, *, branch: str) -> None:
    """Reject unexpected skips and bind the CI aggregate to its decision."""
    validate_decision(repo, tip, decision, branch=branch)
    if not isinstance(needs, dict) or set(needs) != FAST_FAMILIES | HEAVY_FAMILIES:
        raise VerificationError("CI needs an exact verification job graph")
    for name, value in needs.items():
        expected = "skipped" if decision["mode"] == "reuse" and name in HEAVY_FAMILIES else "success"
        if not isinstance(value, dict) or value.get("result") != expected:
            raise VerificationError("CI job did not satisfy the verification decision: " + name)
    outputs = needs["decision"].get("outputs")
    if not isinstance(outputs, dict) or parse_json(outputs.get("decision", "null")) != decision:
        raise VerificationError("aggregate decision differs from decision job output")


def require_full(snapshot: dict, repo: Path, tip: str, not_before: datetime | str | None = None,
                 run_id: int | None = None, run_attempt: int | None = None, branch: str | None = None,
                 now: datetime | None = None) -> dict:
    """Require a completed full proof of the exact requested commit."""
    clock = now or utc_now()
    validate_snapshot(snapshot, now=clock)
    if not sha(tip) or (run_id is not None and not positive(run_id)) or (run_attempt is not None and not positive(run_attempt)):
        raise VerificationError("invalid exact-full verification request")
    threshold = timestamp(not_before) if isinstance(not_before, str) else not_before
    proofs = full_proofs(snapshot, repo, tip, clock)
    failed = _blocking_failure(snapshot, proofs)
    for proof in proofs:
        completed = timestamp(proof["verified_at"])
        if (proof["sha"] == tip and clock - completed <= MAX_PROOF_AGE
                and (threshold is None or completed >= threshold)
                and (failed is None or completed > failed)
                and (run_id is None or proof["run_id"] == run_id)
                and (run_attempt is None or proof["run_attempt"] == run_attempt)
                and (branch is None or proof["branch"] == branch)):
            return proof
    raise VerificationError("a complete fresh full verification of the exact commit is required")


def require_ci_run(snapshot: dict, repo: Path, tip: str, run_id: int, run_attempt: int | None = None,
                   branch: str | None = None, now: datetime | None = None) -> dict:
    """Validate the selected push run's full or explicitly reused job result."""
    clock = now or utc_now()
    validate_snapshot(snapshot, now=clock)
    if not sha(tip) or not positive(run_id) or (run_attempt is not None and not positive(run_attempt)):
        raise VerificationError("invalid selected CI run")
    entries = [entry for entry in snapshot["runs"] if entry["run"]["id"] == run_id
               and (run_attempt is None or entry["run"]["run_attempt"] == run_attempt)]
    if not entries:
        raise VerificationError("selected CI run is absent from fresh metadata")
    entry = max(entries, key=lambda value: value["run"]["run_attempt"])
    run = entry["run"]
    if (not _trusted(run, snapshot["repository"]) or run["event"] != "push" or run["head_sha"] != tip
            or run["status"] != "completed" or run["conclusion"] != "success"
            or (branch is not None and run["head_branch"] != branch)):
        raise VerificationError("selected CI run does not bind the successful relay push")
    if _complete_jobs(entry) is not None:
        proof = require_full(snapshot, repo, tip, run_id=run_id, run_attempt=run["run_attempt"],
                             branch=run["head_branch"], now=clock)
        return {"mode": "full", "proof": proof, "run_id": run_id, "run_attempt": run["run_attempt"]}
    jobs = {}
    ids = set()
    for job in entry["jobs"]:
        name, identifier = job.get("name"), job.get("id")
        if (not isinstance(name, str) or name in jobs or not positive(identifier) or identifier in ids
                or not positive(job.get("run_id")) or job.get("run_id") != run_id or job.get("head_sha") != tip
                or not positive(job.get("run_attempt", run["run_attempt"]))
                or job.get("run_attempt", run["run_attempt"]) != run["run_attempt"] or job.get("status") != "completed"):
            raise VerificationError("selected CI run has inconsistent jobs")
        jobs[name] = job
        ids.add(identifier)
    expected = {"decision", "checks", "python", "ci"}
    if any(jobs.get(name, {}).get("conclusion") != "success" or not _completed_job(jobs[name], run) for name in expected):
        raise VerificationError("reused CI run lacks successful fast jobs")
    for family in HEAVY_FAMILIES:
        expanded = {name for name in FULL_JOB_NAMES if name == family or name.startswith(family + " (")}
        present = {name for name in jobs if name == family or name.startswith(family + " (")}
        allowed = ({family}, expanded)
        if family == "clippy":
            allowed += ({"clippy (${{ matrix.feature }})"},)
        if present not in allowed or any(jobs[name].get("conclusion") != "skipped" for name in present):
            raise VerificationError("reused CI run has unexpected heavy skips")
        expected.update(present)
    if set(jobs) != expected:
        raise VerificationError("reused CI run has an unexpected job graph")
    if not _marker(jobs["ci"], REUSE_MARKER):
        raise VerificationError("reused CI run lacks its explicit completion marker")
    decision = decide(repo, tip, snapshot, event="push", branch=run["head_branch"], now=clock)
    if decision["mode"] != "reuse":
        raise VerificationError("selected reused CI run no longer has an eligible full proof")
    return {"mode": "reuse", "proof": decision["proof"], "run_id": run_id, "run_attempt": run["run_attempt"]}


class HttpActions:
    def __init__(self, repository_name: str, token: str):
        if not valid_repository(repository_name) or not isinstance(token, str) or not token:
            raise VerificationError("decision job needs its repository and read-only Actions token")
        self.repository = repository_name
        self.token = token

    def api(self, endpoint: str) -> bytes:
        allowed = r"actions/(?:workflows/ci\.yml/runs|runs/[1-9][0-9]*(?:/attempts/[1-9][0-9]*(?:/jobs)?)?)(?:\?[A-Za-z0-9_=&%:+-]+)?"
        if not re.fullmatch(allowed, endpoint):
            raise VerificationError("verification reader accepts run/job metadata only")
        request = Request("https://api.github.com/repos/" + self.repository + "/" + endpoint,
                          headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                                   "X-GitHub-Api-Version": "2022-11-28"})
        try:
            with urlopen(request, timeout=30) as response:
                return response.read()
        except (HTTPError, URLError, TimeoutError) as error:
            raise VerificationError("Actions metadata reader failed; check decision-job actions: read access") from error


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("decision",))
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    name, tip = os.environ.get("GITHUB_REPOSITORY", ""), os.environ.get("GITHUB_SHA", "")
    event = os.environ.get("GITHUB_EVENT_NAME", "push")
    branch = os.environ.get("GITHUB_REF_NAME", "")
    main_sha = tip if event in ("schedule", "workflow_dispatch") else SOURCE_IMPL.Git(args.repo).run(
        "rev-parse", "--verify", "refs/remotes/origin/main").decode().strip()
    if event in ("schedule", "workflow_dispatch") or REPAIR_RELAY.fullmatch(branch):
        snapshot = {"schema": SNAPSHOT_SCHEMA, "repository": name, "main_sha": main_sha,
                    "fetched_at": iso(utc_now()), "runs": []}
    else:
        snapshot = collect(HttpActions(name, os.environ.get("GH_TOKEN", "")), name, main_sha)
    validate_snapshot(snapshot, name, main_sha)
    result = decide(args.repo, tip, snapshot, event, branch=branch)
    compact = json.dumps(result, separators=(",", ":"))
    reused = result["proof"]["sha"] if result["proof"] else ""
    if os.environ.get("GITHUB_OUTPUT"):
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            output.write("mode=" + result["mode"] + "\ndecision=" + compact + "\nreused_sha=" + reused + "\n")
    message = "reused from " + reused if reused else "full verification: " + result["reason"]
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as summary:
            summary.write(message + "\n")
    print(message)
    print(compact)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (VerificationError, scan.InputError, SOURCE_IMPL.InputError, OSError) as error:
        print("verification: " + str(error), file=sys.stderr)
        raise SystemExit(1)
