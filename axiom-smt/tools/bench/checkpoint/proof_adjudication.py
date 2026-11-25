#!/usr/bin/env python3
"""Validate and audit a one-shot CPC proof adjudication packet."""

import argparse
import hashlib
import json
import mmap
import os
from pathlib import Path
import locations
import shutil
import stat
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
PACKET = HERE / "proof-adjudication-execution.json"
SYNTHETIC_PACKET = HERE / "proof-adjudication-synthetic.json"
EXPECTED_SOURCE_SHA256 = "c95a85b0e06e87148ce2b9fd48f4313e505f4b791f517127682ac85d3ab00d05"
EXPECTED_SOURCE_BYTES = 69_955
EXPECTED_SIGNATURE_SHA256 = "0c77d25801bac0874bfdb09ccf2861047e8819ef5bdbb8fbed06bb14cab6e391"
EXPECTED_DEPENDENCY_SHA256 = "dc5fb0b727b946c07327719c35c1136019df3036751c034c09d0d8b54cb3bc00"
EXPECTED_ORIGINAL_PATH = locations.resolve_paths("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1/payloads/non-incremental/QF_UF/NEQ/NEQ048_size8.smt2")
EXPECTED_PRODUCER = {"path": "/nix/store/ylj3ihkkiqicwiqifpkknk3az31d1rsy-cvc5-1.3.2/bin/cvc5",
                     "bytes": 513088, "sha256": "e360c48bcf9911f869caa43be076f976e1f7eed15e1f97b333571c005acf88cf"}
EXPECTED_CHECKER = {"path": locations.executable("ethos", "AXIOM_BENCH_ETHOS"),
                    "bytes": 3271912, "sha256": "97e95d36dcb596e6439d935af68e9005a508620f667af546d92d6d3700f26538"}
SYNTHETIC_PRODUCER = {"path": locations.executable("cvc5-static", "AXIOM_BENCH_CVC5_STATIC"),
                      "bytes": 31321528, "sha256": "eb2f46a6bc5fb8a3c81b3387fecb0e68ef5ed1a0c0c5908557254ceb8091b232"}
SYNTHETIC_ORIGINAL = {"path": "proof_fixtures/synthetic-qf-uf-unsat.smt2",
                      "bytes": 131, "sha256": "56c7751ab0235a2467ffdca3112ef9f235443eb4c2d66272b5682fccf65eab97"}
EXPECTED_SIGNATURE_ROOT = locations.path("${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion/cvc5-1.3.2/proofs/eo/cpc")
EXPECTED_ENTRYPOINTS = [str(EXPECTED_SIGNATURE_ROOT / "Cpc.eo"),
                        str(EXPECTED_SIGNATURE_ROOT / "expert/CpcExpert.eo")]
PRODUCER_REVISION = "86cecd83b685f59e884094693b9a4c5c90a62e03"
CHECKER_REVISION = "8dc85c4db8d6cc612f02dc3bb627331732605eff"
JOB_ROOT = locations.path("${AXIOM_SMT_STATE}/jobs/checkpoint-028-cpc-ethos-v1")
SYNTHETIC_JOB_ROOT = locations.path("${AXIOM_SMT_STATE}/jobs/checkpoint-028-cpc-ethos-synthetic-v1")
EXPECTED_PACKET_KEYS = frozenset({"checker", "checker_argv", "checker_source_revision", "cwd",
    "dependencies", "driver_sha256", "env", "extraction", "identity", "job_root", "kind",
    "launch_authorization", "limits", "original", "producer", "producer_argv",
    "producer_source_revision", "proof_path", "retained", "signature"})
EXPECTED_RETAINED = {"audit": "audit.json", "checker_stderr": "checker.stderr",
    "checker_stdout": "checker.stdout", "producer_stderr": "producer.stderr",
    "producer_stdout": "producer.stdout", "proof": "checked-proof.cpc", "reservation": "attempts.jsonl"}
POLICIES = {
    "checkpoint-028-cpc-ethos-v1": {
        "kind": "checkpoint-028-cpc-ethos-one-shot", "original": {"path": EXPECTED_ORIGINAL_PATH,
            "bytes": EXPECTED_SOURCE_BYTES, "sha256": EXPECTED_SOURCE_SHA256},
        "producer": EXPECTED_PRODUCER, "checker": EXPECTED_CHECKER,
        "dependency_count": 10, "dependency_sha256": EXPECTED_DEPENDENCY_SHA256,
        "job_root": JOB_ROOT,
    },
    "checkpoint-028-cpc-ethos-synthetic-v1": {
        "kind": "synthetic-cpc-ethos-one-shot", "original": SYNTHETIC_ORIGINAL,
        "producer": SYNTHETIC_PRODUCER, "checker": EXPECTED_CHECKER,
        "dependency_count": 0, "dependency_sha256": hashlib.sha256(b"").hexdigest(),
        "job_root": SYNTHETIC_JOB_ROOT,
    },
}
MAX_COMMAND_BYTES = 16 * 1024 * 1024
MAX_DEPTH = 512
MAX_COMMAND_NODES = 250_000
ALLOWED_BODY = frozenset({"define", "declare-sort", "declare-fun", "declare-const", "assume", "step"})
TRUST_RULES = frozenset({"trust", "trust_theory_rewrite", "sorry"})


def digest(path):
    hash_value = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            hash_value.update(block)
    return hash_value.hexdigest()


def no_link_components(path):
    path = Path(path)
    if not path.is_absolute() or ".." in path.parts:
        raise ValueError(f"unsafe path: {path}")
    current = Path("/")
    for component in path.parts[1:]:
        current /= component
        if stat.S_ISLNK(current.lstat().st_mode):
            raise ValueError(f"linked path component: {current}")


def verify_pin(pin):
    path = Path(locations.checked_executable(pin["path"]))
    no_link_components(path)
    if (not path.is_file() or
            path.stat().st_size != pin["bytes"] or digest(path) != pin["sha256"]):
        raise ValueError(f"pinned file drift: {path}")


class SExpressions:
    def __init__(self, raw, deadline=None):
        self.raw = raw
        self.at = 0
        self.nodes = 0
        self.deadline = deadline

    def check_deadline(self):
        if self.deadline is not None and time.monotonic() >= self.deadline:
            raise TimeoutError("proof extraction deadline")

    def space(self):
        raw = self.raw
        while self.at < len(raw):
            if self.at & 4095 == 0:
                self.check_deadline()
            char = raw[self.at]
            if char in b" \t\r\n":
                self.at += 1
            elif char == ord(";"):
                end = raw.find(b"\n", self.at)
                self.at = len(raw) if end < 0 else end + 1
            else:
                return

    def expr(self, depth=0):
        if depth == 0:
            self.nodes = 0
        self.nodes += 1
        if self.nodes > MAX_COMMAND_NODES:
            raise ValueError("expression node cap")
        if self.nodes & 4095 == 1:
            self.check_deadline()
        self.space()
        raw = self.raw
        if self.at >= len(raw):
            raise ValueError("truncated expression")
        start = self.at
        char = raw[self.at]
        if char == ord("("):
            if depth >= MAX_DEPTH:
                raise ValueError("expression depth cap")
            self.at += 1
            children = []
            while True:
                self.space()
                if self.at >= len(raw):
                    raise ValueError("unclosed expression")
                if raw[self.at] == ord(")"):
                    self.at += 1
                    return children, start, self.at
                children.append(self.expr(depth + 1)[0])
                if self.at - start > MAX_COMMAND_BYTES:
                    raise ValueError("expression byte cap")
        if char == ord(")"):
            raise ValueError("unexpected close")
        if char in (ord('"'), ord("|")):
            delimiter = char
            self.at += 1
            while self.at < len(raw):
                if self.at & 4095 == 0:
                    self.check_deadline()
                char = raw[self.at]
                self.at += 1
                if self.at - start > MAX_COMMAND_BYTES:
                    raise ValueError("expression byte cap")
                if char == delimiter:
                    if delimiter == ord('"') and self.at < len(raw) and raw[self.at] == delimiter:
                        self.at += 1
                        continue
                    if self.at - start > MAX_COMMAND_BYTES:
                        raise ValueError("expression byte cap")
                    return raw[start:self.at].decode("utf-8"), start, self.at
                if char == ord("\\") and delimiter == ord("|") and self.at < len(raw):
                    self.at += 1
            raise ValueError("unclosed quoted token")
        while self.at < len(raw) and raw[self.at] not in b" \t\r\n();":
            if self.at & 4095 == 0:
                self.check_deadline()
            self.at += 1
            if self.at - start > MAX_COMMAND_BYTES:
                raise ValueError("expression byte cap")
        if self.at == start:
            raise ValueError("empty token")
        return raw[start:self.at].decode("utf-8"), start, self.at


def one_expression(raw):
    parser = SExpressions(raw)
    value = parser.expr()[0]
    parser.space()
    if parser.at != len(raw):
        raise ValueError("trailing expression data")
    return value


def signature_closure(packet):
    pins = packet["signature"]["files"]
    root = Path(packet["signature"]["root"])
    if root != EXPECTED_SIGNATURE_ROOT or packet["signature"]["entrypoints"] != EXPECTED_ENTRYPOINTS:
        raise ValueError("signature root or entrypoint drift")
    no_link_components(root)
    if len(pins) != 51 or len({pin["path"] for pin in pins}) != 51:
        raise ValueError("signature file count or duplicate")
    actual = sorted(root.rglob("*.eo"))
    if [Path(pin["path"]) for pin in pins] != actual:
        raise ValueError("signature file set drift")
    manifest = hashlib.sha256()
    symbols = set()
    rules = set()
    programs = set()
    includes = set()
    for pin in pins:
        if set(pin) != {"path", "bytes", "sha256"}:
            raise ValueError("signature pin schema drift")
        verify_pin(pin)
        path = Path(pin["path"])
        manifest.update(str(path.relative_to(root)).encode() + b"\0" + bytes.fromhex(pin["sha256"]))
        parser = SExpressions(path.read_bytes())
        while True:
            parser.space()
            if parser.at == len(parser.raw):
                break
            value, _, _ = parser.expr()
            if not isinstance(value, list) or not value or not isinstance(value[0], str):
                raise ValueError(f"invalid signature command: {path}")
            head = value[0]
            if head == "include":
                if len(value) != 2 or not isinstance(value[1], str) or not value[1].startswith('"'):
                    raise ValueError(f"invalid signature include: {path}")
                target = (path.parent / value[1][1:-1]).resolve()
                includes.add(target)
            elif head in ("declare-rule", "program", "define", "declare-fun", "declare-const",
                          "declare-sort", "declare-parameterized-const"):
                if len(value) < 2 or not isinstance(value[1], str):
                    raise ValueError(f"invalid signature symbol: {path}")
                symbols.add(value[1])
                if head == "declare-rule":
                    rules.add(value[1])
                if head == "program":
                    programs.add(value[1])
    entrypoints = set(map(Path, EXPECTED_ENTRYPOINTS))
    if (packet["signature"]["manifest_sha256"] != EXPECTED_SIGNATURE_SHA256 or
            manifest.hexdigest() != EXPECTED_SIGNATURE_SHA256 or
            includes | entrypoints != set(actual)):
        raise ValueError("signature manifest or include closure drift")
    if entrypoints - set(actual):
        raise ValueError("signature entrypoint outside closure")
    return {"rules": rules, "programs": programs, "symbols": symbols,
            "resolved_files": sorted(str(path) for path in actual),
            "manifest_sha256": manifest.hexdigest()}


def original_symbols(original_path):
    parser = SExpressions(Path(original_path).read_bytes())
    names = set()
    while True:
        parser.space()
        if parser.at == len(parser.raw):
            return names
        value = parser.expr()[0]
        if not isinstance(value, list) or not value:
            raise ValueError("invalid original command")
        if value[0] in ("declare-sort", "declare-fun", "declare-const", "define-sort", "define-fun", "define-fun-rec"):
            if len(value) < 2 or not isinstance(value[1], str):
                raise ValueError("invalid original declaration")
            names.add(value[1])


def body_command(value, closure, defined, source_symbols):
    if not isinstance(value, list) or len(value) < 2 or value[0] not in ALLOWED_BODY:
        raise ValueError("unapproved proof command")
    head, name = value[:2]
    if (not isinstance(name, str) or not name.startswith("@") or name in closure["symbols"] or
            name in source_symbols or name in defined):
        raise ValueError("proof symbol collision or nonlocal name")
    defined.add(name)
    if head == "step":
        rule_positions = [i for i, item in enumerate(value) if item == ":rule"]
        if len(rule_positions) != 1 or rule_positions[0] + 1 >= len(value):
            raise ValueError("step without unique rule")
        rule = value[rule_positions[0] + 1]
        if not isinstance(rule, str) or rule in TRUST_RULES or rule not in closure["rules"]:
            raise ValueError(f"unapproved proof rule: {rule}")
    else:
        rule = None
    if head in ("assume", "step") and len(value) < 3:
        raise ValueError("incomplete proof command")
    signature_symbols = set()
    def check_terms(term):
        if isinstance(term, list):
            for child in term:
                check_terms(child)
        elif isinstance(term, str) and term.startswith("$") and term not in closure["symbols"]:
            raise ValueError(f"unapproved signature symbol: {term}")
        elif isinstance(term, str) and term.startswith("$"):
            signature_symbols.add(term)
    for item in value[2:]:
        check_terms(item)
    return rule, signature_symbols


def retained_original_path(proof_path):
    return Path(proof_path).parent / "original.smt2"


def stage_original(packet, proof_path):
    original = packet["original"]
    verify_pin(original)
    target = retained_original_path(proof_path)
    no_link_components(target.parent)
    if target.parent.stat().st_uid != os.getuid():
        raise ValueError("unowned original destination")
    size = 0
    hashed = hashlib.sha256()
    created = False
    try:
        with Path(original["path"]).open("rb") as source, target.open("xb") as output:
            created = True
            for block in iter(lambda: source.read(1024 * 1024), b""):
                size += len(block)
                hashed.update(block)
                output.write(block)
            output.flush()
            os.fsync(output.fileno())
        if size != original["bytes"] or hashed.hexdigest() != original["sha256"]:
            raise ValueError("original changed while copying")
        verify_pin(original)
        verify_bound_original(packet, proof_path)
        directory = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    except Exception:
        if created:
            target.unlink(missing_ok=True)
        raise
    return target


def verify_bound_original(packet, proof_path):
    verify_pin(packet["original"])
    retained = {**packet["original"], "path": str(retained_original_path(proof_path))}
    verify_pin(retained)
    if Path(retained["path"]).parent.stat().st_uid != os.getuid() or Path(retained["path"]).stat().st_uid != os.getuid():
        raise ValueError("unowned retained original")
    return retained


def extract_proof(raw_path, proof_path, packet, closure, deadline=None):
    if packet["producer_argv"][-1] != str(retained_original_path(proof_path)):
        raise ValueError("producer and checker original path differ")
    retained = verify_bound_original(packet, proof_path)
    fresh_closure = signature_closure(packet)
    if fresh_closure != closure:
        raise ValueError("signature closure changed before extraction")
    source = Path(raw_path)
    no_link_components(source)
    if source.stat().st_uid != os.getuid():
        raise ValueError("unowned producer output")
    raw_size = source.stat().st_size
    if raw_size == 0 or raw_size > packet["limits"]["raw_and_proof_bytes"]:
        raise ValueError("raw output cap")
    if b'"' in str(proof_path).encode() or b'"' in str(retained["path"]).encode():
        raise ValueError("unsafe proof or original path")
    prefix = b"".join(f'(include "{path}")\n'.encode() for path in EXPECTED_ENTRYPOINTS)
    prefix += f'(reference "{retained["path"]}")\n'.encode()
    path = Path(proof_path)
    if path.exists():
        raise ValueError("proof path occupied")
    temporary = None
    try:
        with source.open("rb") as input_file, mmap.mmap(input_file.fileno(), 0, access=mmap.ACCESS_READ) as raw:
            initial = os.fstat(input_file.fileno())
            initial_path = os.stat(source, follow_symlinks=False)
            if (not stat.S_ISREG(initial.st_mode) or initial.st_uid != os.getuid() or
                    initial.st_size != raw_size or
                    (initial_path.st_dev, initial_path.st_ino) != (initial.st_dev, initial.st_ino)):
                raise ValueError("raw output changed before extraction")
            parser = SExpressions(raw, deadline=deadline)
            status, _, _ = parser.expr()
            if status != "unsat":
                raise ValueError("expected one unsat status")
            parser.space()
            if parser.at >= len(raw) or raw[parser.at] != ord("("):
                raise ValueError("missing outer proof")
            parser.at += 1
            defined = set()
            source_symbols = original_symbols(retained["path"])
            steps = 0
            final_command = None
            invoked_rules = set()
            invoked_signature_symbols = set()
            proof_hash = hashlib.sha256()
            proof_bytes = 0
            if raw_size + len(prefix) > packet["limits"]["raw_and_proof_bytes"]:
                raise ValueError("combined raw and proof cap")
            with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".proof-", delete=False) as output:
                temporary = Path(output.name)
                output.write(prefix)
                proof_hash.update(prefix)
                proof_bytes += len(prefix)
                while True:
                    parser.space()
                    if parser.at >= len(raw):
                        raise ValueError("truncated outer proof")
                    if raw[parser.at] == ord(")"):
                        parser.at += 1
                        break
                    start = parser.at
                    value, _, end = parser.expr()
                    if end - start > MAX_COMMAND_BYTES:
                        raise ValueError("proof command byte cap")
                    rule, symbols = body_command(value, closure, defined, source_symbols)
                    final_command = value
                    if rule is not None:
                        invoked_rules.add(rule)
                    invoked_signature_symbols.update(symbols)
                    if value[0] == "step":
                        steps += 1
                    command = raw[start:end]
                    proof_bytes += len(command) + 1
                    if raw_size + proof_bytes > packet["limits"]["raw_and_proof_bytes"]:
                        raise ValueError("combined raw and proof cap")
                    output.write(command + b"\n")
                    proof_hash.update(command + b"\n")
                parser.space()
                if (parser.at != len(raw) or steps == 0 or final_command[0] != "step" or
                        final_command[2] != "false"):
                    raise ValueError("trailing data or missing final false proof step")
                output.flush()
                os.fsync(output.fileno())
            raw_hash = hashlib.sha256()
            for offset in range(0, len(raw), 1024 * 1024):
                parser.check_deadline()
                raw_hash.update(raw[offset:offset + 1024 * 1024])
            current = os.fstat(input_file.fileno())
            path_state = os.stat(source, follow_symlinks=False)
            if (current.st_size != initial.st_size or current.st_mtime_ns != initial.st_mtime_ns or
                    (path_state.st_dev, path_state.st_ino) != (initial.st_dev, initial.st_ino) or
                    digest(source) != raw_hash.hexdigest()):
                raise ValueError("raw output changed during extraction")
            path_state = os.stat(source, follow_symlinks=False)
            if (path_state.st_dev, path_state.st_ino) != (initial.st_dev, initial.st_ino):
                raise ValueError("raw output changed during extraction")
        verify_bound_original(packet, proof_path)
        parser.check_deadline()
        if digest(temporary) != proof_hash.hexdigest():
            raise ValueError("extracted proof changed")
        os.link(temporary, path)
        directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    return {"raw_sha256": raw_hash.hexdigest(), "proof_sha256": proof_hash.hexdigest(), "proof_bytes": proof_bytes,
            "proof_steps": steps, "signature_manifest_sha256": closure["manifest_sha256"],
            "signature_resolved_files": closure["resolved_files"],
            "invoked_rules": sorted(invoked_rules),
            "invoked_signature_symbols": sorted(invoked_signature_symbols),
            "retained_original_sha256": retained["sha256"]}


def verify_packet(packet_path=PACKET, *, reviewed_driver_sha256):
    packet_path = Path(packet_path)
    packet = locations.resolve_paths(json.loads(packet_path.read_text()))
    if set(packet) != EXPECTED_PACKET_KEYS:
        raise ValueError("packet schema drift")
    if (packet["driver_sha256"] != reviewed_driver_sha256 or
            digest(__file__) != reviewed_driver_sha256):
        raise ValueError("driver revision drift")
    policy = POLICIES.get(packet["identity"])
    if policy is None or packet["kind"] != policy["kind"]:
        raise ValueError("packet identity drift")
    if packet["launch_authorization"] != "none; independent packet review required":
        raise ValueError("launch authorization drift")
    if (packet["producer"] != policy["producer"] or packet["checker"] != policy["checker"] or
            packet["original"] != policy["original"]):
        raise ValueError("independently anchored tool or original drift")
    if packet["identity"] == "checkpoint-028-cpc-ethos-synthetic-v1":
        packet["original"] = {**packet["original"], "path": str(HERE / packet["original"]["path"])}
    if (Path(packet["signature"]["root"]) != EXPECTED_SIGNATURE_ROOT or
            packet["signature"]["entrypoints"] != EXPECTED_ENTRYPOINTS or
            set(packet["signature"]) != {"entrypoints", "files", "manifest_sha256", "root",
                                         "source_revision", "source_tag"} or
            packet["signature"]["source_tag"] != "cvc5-1.3.2"):
        raise ValueError("independently anchored signature path drift")
    if packet["retained"] != EXPECTED_RETAINED or packet["extraction"] != (
            "strict single unsat status and one outer CPC list; preserve every body expression byte"):
        raise ValueError("output or extraction contract drift")
    if (packet["producer_source_revision"] != PRODUCER_REVISION or
            packet["checker_source_revision"] != CHECKER_REVISION or
            packet["signature"]["source_revision"] != PRODUCER_REVISION):
        raise ValueError("source revision drift")
    if packet["limits"] != {"wall_seconds_each": 1200, "cpu_seconds_each": 4800,
                             "memory_bytes_each": 30_000_000_000, "physical_cores": [0, 1, 2, 3],
                             "raw_and_proof_bytes": 4 * 1024 ** 3, "checker_output_bytes": 64 * 1024 ** 2,
                             "method_tree_bytes": 5 * 1024 ** 3, "total_seconds": 2500}:
        raise ValueError("adjudication caps drift")
    for pin in (packet["original"], packet["producer"], packet["checker"], *packet["dependencies"]):
        if set(pin) != {"path", "bytes", "sha256"}:
            raise ValueError("pin schema drift")
        verify_pin(pin)
    dependency_manifest = hashlib.sha256()
    dependencies = packet["dependencies"]
    if (len(dependencies) != policy["dependency_count"] or
            [pin["path"] for pin in dependencies] != sorted(pin["path"] for pin in dependencies)):
        raise ValueError("dependency set drift")
    for pin in dependencies:
        dependency_manifest.update(pin["path"].encode() + b"\0" + bytes.fromhex(pin["sha256"]))
    if dependency_manifest.hexdigest() != policy["dependency_sha256"]:
        raise ValueError("dependency manifest drift")
    closure = signature_closure(packet)
    job_root = policy["job_root"]
    if packet["producer_argv"] != [packet["producer"]["path"], "--dump-proofs", "--proof-format-mode=cpc",
                                   "--proof-print-reference", "--proof-granularity=dsl-rewrite",
                                   str(job_root / "original.smt2")]:
        raise ValueError("producer argv drift")
    if packet["checker_argv"] != [packet["checker"]["path"], "--require-proof-of-false", packet["proof_path"]]:
        raise ValueError("checker argv drift")
    if packet["env"] != {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}:
        raise ValueError("environment drift")
    if (Path(packet["job_root"]) != job_root or packet["cwd"] != str(job_root / "work") or
            packet["proof_path"] != str(job_root / "checked-proof.cpc")):
        raise ValueError("job output location drift")
    return packet, closure


def check_unused_job_root(packet):
    job_root = POLICIES[packet["identity"]]["job_root"]
    if os.path.lexists(job_root):
        raise ValueError("job root occupied")
    no_link_components(job_root.parent)
    if job_root.parent.stat().st_uid != os.getuid():
        raise ValueError("job parent linked or unowned")
    disk = shutil.disk_usage(job_root.parent)
    if disk.free < 2 * packet["limits"]["method_tree_bytes"]:
        raise ValueError("insufficient free disk for method and headroom")
    return job_root


def packet_preflight(packet_path=PACKET, *, reviewed_driver_sha256):
    packet, closure = verify_packet(packet_path, reviewed_driver_sha256=reviewed_driver_sha256)
    check_unused_job_root(packet)
    return packet, closure


def checker_verdict(returncode, stdout, stderr):
    return returncode == 0 and stdout == b"correct\n" and stderr == b""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("preflight",))
    parser.add_argument("--packet", type=Path, default=PACKET)
    parser.add_argument("--reviewed-driver-sha256", required=True)
    args = parser.parse_args()
    packet, closure = packet_preflight(args.packet, reviewed_driver_sha256=args.reviewed_driver_sha256)
    result = {"state": "packet_preflight_passed_no_launch", "identity": packet["identity"],
              "signature_manifest_sha256": closure["manifest_sha256"]}
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
