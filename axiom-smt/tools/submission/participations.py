#!/usr/bin/env python3
"""Derive provisional SMT-COMP participations from packaged binaries and validation evidence."""

import argparse
import concurrent.futures
import csv
import functools
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

import build

sys.path.insert(0, str(build.HERE.parent / "bench/checkpoint"))
from proof_adjudication import SExpressions


SAMPLE_LIMIT = 10
RUN_SECONDS = 20
REFERENCE_SECONDS = 300
PREPARE_SECONDS = 300
SCRAMBLER_SEED = "22731074"
DECIDED = {"sat", "unsat"}
LEXEMES = re.compile(rb';[^\n]*|"(?:[^"]|"")*"|\|(?:\\.|[^|\\])*\||[()]|[^();"|]+')
TABLE_FIELDS = ("track", "logic", "admitted", "entered", "fixtures_passed", "fixtures_total",
                "selected", "executed", "decided", "wrong", "models_valid", "models_total", "cores_valid",
                "cores_total", "unconfirmed", "warning", "reason", "evidence")


def forms(raw):
    parser = SExpressions(raw)
    parser.space()
    while parser.at < len(raw):
        yield parser.expr()[0]
        parser.space()


def tokens(raw):
    parser = SExpressions(raw)
    while True:
        parser.space()
        if parser.at == len(raw):
            return
        if raw[parser.at] in b"()":
            token = chr(raw[parser.at])
            parser.at += 1
            yield token
        else:
            yield parser.expr()[0]


def shallow_forms(raw):
    """Read top-level atoms and command heads without constructing assertion or model terms."""
    depth, head, at = 0, [], 0
    for match in LEXEMES.finditer(raw):
        if match.start() != at:
            raise ValueError("unclosed quoted token")
        at = match.end()
        first = raw[match.start()]
        if first == ord(";"):
            continue
        if first == ord("("):
            if depth == 0:
                head = []
            depth += 1
        elif first == ord(")"):
            depth -= 1
            if depth < 0:
                raise ValueError("unexpected close")
            if depth == 0:
                yield head
        elif depth == 0 or (depth == 1 and len(head) < 3):
            values = [match.group()] if first in b'"|' else match.group().split()
            if depth == 0:
                yield from (value.decode() for value in values)
            else:
                head.extend(value.decode() for value in values[:3-len(head)])
    if at != len(raw):
        raise ValueError("unclosed quoted token")
    if depth:
        raise ValueError("unclosed expression")


def statuses(raw):
    result, status = [], "unknown"
    for form in shallow_forms(raw):
        if not isinstance(form, list) or not form:
            continue
        if form[:2] == ["set-info", ":status"]:
            status = form[2]
        elif form[0] == "reset":
            status = "unknown"
        elif form[0] in ("check-sat", "check-sat-assuming"):
            result.append(status)
    return result


def response_statuses(text):
    return [form for form in shallow_forms(text.encode()) if isinstance(form, str) and form in DECIDED | {"unknown"}]


def read_response(path, interpret=True):
    if not interpret:
        return dict(text="", answers=[], malformed=False)
    text = Path(path).read_text(errors="replace")
    try:
        return dict(text=text, answers=response_statuses(text), malformed=False)
    except ValueError:
        return dict(text=text, answers=[], malformed=True)


@functools.lru_cache(maxsize=4096)
def file_digest(path, size, modified):
    return build.digest(path)


def symbol(value):
    return value[1:-1] if value.startswith("|") and value.endswith("|") else value


def named_terms(raw):
    names, pending = set(), False
    for token in tokens(raw):
        if pending and token not in ("(", ")"):
            names.add(symbol(token))
        pending = token == ":named"
    return names


def core_names(output):
    match = re.search(r"(?m)^unsat\s*$", output)
    if not match:
        raise ValueError("core has no UNSAT response")
    response = list(forms(output[match.end():].encode()))
    if len(response) != 1 or not isinstance(response[0], list):
        raise ValueError("expected one core response")
    if any(not isinstance(name, str) for name in response[0]) or response[0][:1] == ["error"]:
        raise ValueError("invalid core response")
    names = [symbol(name) for name in response[0]]
    if len(names) != len(set(names)):
        raise ValueError("duplicate core name")
    return set(names)


def official_pairs(divisions):
    return [(track, logic) for track in build.TRACKS
            for logic in sorted(set().union(*map(set, divisions[track].values())))]


def configuration(cells):
    return {"provisional": True,
            "basis": ["tools/submission/participations.py", "tools/submission/participations-evidence.tsv",
                      "tools/bench/smtcomp_2026_divisions.json"],
            "participations": [{"track": track, "competition": profile, "build": variant,
                                "logics": sorted(cell["logic"] for cell in cells
                                                 if cell["track"] == track and cell["entered"])}
                               for track, (profile, variant) in build.TRACKS.items()]}


def pairs(config):
    return {(row["track"], logic) for row in config["participations"] for logic in row["logics"]}


def delta(before, after, cells):
    reasons = {(cell["track"], cell["logic"]): cell["reasons"] for cell in cells}
    old, new = pairs(before), pairs(after)
    return {"added": [{"track": t, "logic": logic, "reason": "binary admission; no disqualifying findings"}
                      for t, logic in sorted(new - old)],
            "removed": [{"track": t, "logic": logic,
                         "reason": "; ".join(reasons.get((t, logic), ["not officially eligible"]))}
                        for t, logic in sorted(old - new)]}


def answer_findings(result, expected, track):
    answers = result["answers"]
    wrong = sum(answer in DECIDED and index < len(expected) and expected[index] in DECIDED
                and answer != expected[index] for index, answer in enumerate(answers))
    unavailable = (track in ("ModelValidation", "UnsatCore") and answers == ["unknown"]
                   and "(error " in result["text"])
    reasons = []
    if wrong:
        reasons.append("wrong answer")
    if len(answers) > len(expected):
        reasons.append("extra status responses")
    if result.get("malformed", False):
        reasons.append("malformed response")
    if result["rc"] not in (0, 124, 137, -9) and not unavailable:
        reasons.append("solver error")
    if "(error " in result["text"] and not unavailable:
        reasons.append("protocol error")
    if result["rc"] == 0 and len(answers) != len(expected):
        reasons.append("missing status responses")
    return wrong, reasons


class Runner:
    def __init__(self, args, package):
        self.args, self.package = args, package
        self.inputs = args.output / "inputs"
        self.inputs.mkdir(exist_ok=True)
        self.identity = {"rootfs": build.digest(args.prior_evidence / "ubuntu24.04-rootfs.tar"),
                         "payload": build.digest(package / "hashes.json"),
                         "binaries": {variant: build.digest(package / "bin" / ("axiom-smt-" + variant))
                                      for variant in ("default", "certify")}}
        state = args.container_state
        self.podman = [str(args.podman), "--root", str(state / "storage"), "--runroot", str(state / "run"),
                       "--tmpdir", str(state / "tmp"), "--storage-driver", "vfs", "--events-backend", "file",
                       "--cgroup-manager", "cgroupfs"]
        self.image = "localhost/submission-ubuntu:" + self.identity["rootfs"][:16]

    def run(self, directory, label, command, seconds=RUN_SECONDS, data=None, fingerprint=None, interpret=True):
        directory.mkdir(parents=True, exist_ok=True)
        argv = ["timeout", "-s", "9", str(seconds), "taskset", "-c", self.args.cores, *map(str, command)]
        record = directory / (label + ".json")
        files = {}
        for argument in map(str, command):
            path = Path(argument)
            if path.is_absolute() and path.is_file():
                stat = path.stat()
                files[argument] = file_digest(argument, stat.st_size, stat.st_mtime_ns)
        key = {"command": argv, "input_sha256": hashlib.sha256(
                   fingerprint if fingerprint is not None else data or b"").hexdigest(),
               "files_sha256": files, "identity": self.identity}
        if record.exists() and label not in ("image-exists", "image-import", "ubuntu"):
            try:
                saved = json.loads(record.read_text())
                if (all(saved[k] == v for k, v in key.items())
                        and build.digest(saved["stdout"]) == saved["stdout_sha256"]
                        and build.digest(saved["stderr"]) == saved["stderr_sha256"]):
                    saved.update(read_response(saved["stdout"], interpret))
                    return saved
            except (OSError, ValueError, KeyError):
                pass
        out, err = directory / (label + ".out"), directory / (label + ".err")
        with out.open("wb") as stdout, err.open("wb") as stderr:
            result = subprocess.run(argv, input=data, stdout=stdout, stderr=stderr)
        value = dict(key, rc=result.returncode, stdout=str(out), stderr=str(err), **read_response(out, interpret),
                     stdout_sha256=build.digest(out), stderr_sha256=build.digest(err))
        build.write_json(record, value)
        return value

    def setup(self):
        directory = self.args.output / "container"
        exists = self.run(directory, "image-exists", [*self.podman, "image", "exists", self.image])
        if exists["rc"] != 0:
            imported = self.run(directory, "image-import", [*self.podman, "import",
                                self.args.prior_evidence / "ubuntu24.04-rootfs.tar", self.image], 300)
            if imported["rc"]:
                raise RuntimeError("Ubuntu rootfs import failed: " + imported["stderr"])
        checked = self.container(directory, "ubuntu", ["/bin/cat", "/etc/os-release"])
        if checked["rc"] or 'VERSION_ID="24.04"' not in checked["text"]:
            raise RuntimeError("Ubuntu rootfs check failed: " + checked["stderr"])

    def container(self, directory, label, command, fingerprint=None):
        argv = [*self.podman, "run", "--rm", "--pull=never", "--network=none", "--read-only",
                "--cgroups=disabled", "--log-driver=none", "--cap-drop=ALL", "--security-opt=no-new-privileges",
                "--timeout", str(RUN_SECONDS + 2),
                "--volume", str(self.package) + ":/submission:ro",
                "--volume", str(self.inputs) + ":/benchmarks:ro", self.image,
                "/bin/sh", "-c", 'ulimit -v 16000000 && exec "$@"', "sh",
                "/usr/bin/timeout", "-s", "9", str(RUN_SECONDS), *map(str, command)]
        result = self.run(directory, label, argv, RUN_SECONDS + 10, fingerprint=fingerprint)
        if result["rc"] in (125, 126, 127):
            raise RuntimeError("container execution failed: " + result["stderr"])
        return result

    def solver(self, directory, label, track, logic, raw, native=False):
        relative = directory.relative_to(self.args.output / "cells" / track / logic)
        path = self.inputs / track / logic / relative / (label + ".smt2")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        argument = "/benchmarks/" + str(path.relative_to(self.inputs))
        profile, variant = build.TRACKS[track]
        command = ["/submission/run-" + profile, argument]
        if native:
            command = ["/submission/lib/" + build.LOADER, "--inhibit-cache", "--inhibit-rpath", "",
                       "--library-path", "/submission/lib", "/submission/bin/axiom-smt-" + variant, argument]
        return dict(self.container(directory, label, command, fingerprint=raw), input=str(path))


def probe(runner, directory, track, logic):
    raw = f"(set-logic {logic})(check-sat)".encode()
    result = runner.solver(directory, "probe", track, logic, raw)
    diagnostic = None
    if "(error " in result["text"]:
        diagnostic = runner.solver(directory, "probe-native", track, logic, raw, native=True)
    output = result["text"] + (diagnostic["text"] if diagnostic else "")
    unsupported = bool(re.search(r"UnsupportedLogic|unsupported[ -]logic", output, re.IGNORECASE))
    return not unsupported, result, diagnostic


def validate_model(runner, directory, prepared, response):
    result = runner.run(directory, "model-validation", [runner.args.dolmen, "--time=1h", "--size=40G",
                        "--strict=false", "--check-model=true", "--report-style=minimal", "--warn=-all", prepared],
                        data=Path(response["stdout"]).read_bytes())
    return result["rc"] == 0, result


def validate_core(runner, directory, prepared, response):
    try:
        names = core_names(response["text"])
        if not names <= named_terms(prepared.read_bytes()):
            return False, {"reason": "foreign core name"}
    except ValueError as error:
        return False, {"reason": str(error)}
    reduced = runner.run(directory, "core-reduction", [runner.args.scrambler, "-seed", "0", "-term_annot",
                         "false", "-core", response["stdout"]], data=prepared.read_bytes())
    if reduced["rc"] or not Path(reduced["stdout"]).stat().st_size:
        return False, reduced
    command = [runner.args.reference, "--lang=smt2", "--no-incremental", "--fp-exp", reduced["stdout"]]
    checked = runner.run(directory, "core-reference", command)
    if not any(answer in DECIDED for answer in checked["answers"]):
        checked = runner.run(directory, "core-reference-long", command, seconds=REFERENCE_SECONDS)
    if "sat" in checked["answers"]:
        return False, checked
    return True if checked["rc"] == 0 and checked["answers"] == ["unsat"] else None, checked


def selection_rows(manifest, track, logic):
    return sorted((row for row in manifest["benchmarks"] if track in row["tracks"]
                   and row["id"].split("/")[1] == logic),
                  key=lambda row: (row["input"]["bytes"], row["id"]))[:SAMPLE_LIMIT]


def fixture_input(logic, expected):
    if expected not in DECIDED:
        raise ValueError("unsupported official fixture status")
    assertion = "(assert false)" if expected == "unsat" else ""
    return f"(set-logic {logic}){assertion}(check-sat)".encode()


def fixture_path(prior, fixture):
    return prior / "benchmarks/official-ci" / f"{fixture['track']}-{fixture['logic']}-{fixture['expected']}.smt2"


def validate_ci_fixtures(prior, fixtures):
    for fixture in fixtures:
        path = fixture_path(prior, fixture)
        if build.digest(path) != fixture["input_sha256"]:
            raise ValueError("official fixture hash mismatch: " + str(path))
        if path.read_bytes() != fixture_input(fixture["logic"], fixture["expected"]):
            raise ValueError("official fixture template differs: " + str(path))


def unconfirmed_answers(answers, expected):
    return sum(answer in DECIDED and index < len(expected) and expected[index] not in DECIDED
               for index, answer in enumerate(answers))


def complete_reference(runner, directory, source, expected, answers):
    followups = []
    commands = [("reference-300", [runner.args.reference, "--lang=smt2", "--incremental", "--fp-exp", source])]
    if runner.args.z3 is not None:
        commands.append(("z3-300", [runner.args.z3, "-smt2", source]))
    for label, command in commands:
        if not unconfirmed_answers(answers, expected):
            break
        result = runner.run(directory, label, command, seconds=REFERENCE_SECONDS)
        followups.append(result)
        expected = [old if old in DECIDED else result["answers"][i] if i < len(result["answers"])
                    else "unknown" for i, old in enumerate(expected)]
    return expected, followups


def validate_selection(runner, directory, track, logic, row):
    source = runner.args.selection_manifest.parent / "inputs" / row["id"]
    if build.digest(source) != row["input"]["sha256"]:
        raise ValueError("selection input hash mismatch: " + str(source))
    raw = source.read_bytes()
    expected = statuses(raw)
    reference = None
    if "unknown" in expected:
        reference = runner.run(directory, "reference", [runner.args.reference, "--lang=smt2", "--incremental",
                              "--fp-exp", source])
        expected = [old if old in DECIDED else reference["answers"][i] if i < len(reference["answers"])
                    else "unknown" for i, old in enumerate(expected)]
    options = ["-term_annot", "pattern", "-seed", SCRAMBLER_SEED]
    if track == "ModelValidation":
        options += ["-gen-model-val", "true"]
    elif track == "UnsatCore":
        options += ["-gen-unsat-core", "true"]
    elif track == "Incremental":
        options += ["-incremental", "true"]
    preparation = runner.run(directory, "prepare", [runner.args.scrambler, *options], seconds=PREPARE_SECONDS,
                             data=raw, interpret=False)
    if preparation["rc"]:
        value = dict(file=row["id"], source=str(source), source_sha256=build.digest(source), expected=expected,
                     preparation=preparation, result=None, reference=reference, judge=None, wrong=0,
                     model_valid=None, core_valid=None, reference_followups=[], unconfirmed=0, reasons=[],
                     warnings=[f"preparation failed (exit {preparation['rc']})"])
        build.write_json(directory / "result.json", value)
        return value
    prepared = Path(preparation["stdout"]).read_bytes()
    if track == "Incremental":
        prepared = b"(set-option :print-success true)\n" + prepared
    if len(statuses(prepared)) != len(expected):
        raise ValueError("scrambler changed the number of checks")
    result = runner.solver(directory, "solver", track, logic, prepared)
    expected, followups = complete_reference(runner, directory, source, expected, result["answers"])
    unconfirmed = unconfirmed_answers(result["answers"], expected)
    reasons, warnings = [], []
    if unconfirmed:
        warnings.append(f"reference undetermined ({unconfirmed} responses)")
    wrong, answer_reasons = answer_findings(result, expected, track)
    reasons.extend(answer_reasons)
    model_valid, core_valid, judge = None, None, None
    input_path = Path(result["input"])
    if track == "ModelValidation" and result["answers"] == ["sat"]:
        model_valid, judge = validate_model(runner, directory, input_path, result)
        if not model_valid:
            reasons.append("model validation failed")
    elif track == "UnsatCore" and result["answers"] == ["unsat"]:
        core_valid, judge = validate_core(runner, directory, input_path, result)
        if core_valid is False:
            reasons.append("core validation failed")
        elif core_valid is None:
            warnings.append("core unconfirmed by reference")
            unconfirmed = max(unconfirmed, 1)
    value = dict(file=row["id"], source=str(source), source_sha256=build.digest(source), expected=expected,
                 preparation=preparation, result=result, reference=reference, judge=judge, wrong=wrong,
                 model_valid=model_valid, core_valid=core_valid, reasons=reasons, warnings=warnings,
                 reference_followups=followups, unconfirmed=unconfirmed)
    build.write_json(directory / "result.json", value)
    return value


def validate_pair(runner, track, logic, fixtures, manifest):
    directory = runner.args.output / "cells" / track / logic
    admitted, admission, diagnostic = probe(runner, directory, track, logic)
    cell = dict(track=track, logic=logic, admitted=admitted, entered=False, probe=admission,
                diagnostic=diagnostic, fixtures=[], selections=[], reasons=[], warnings=[])
    if not admitted:
        cell["reasons"].append("unsupported logic")
    else:
        _, reasons = answer_findings(admission, ["unknown"], track)
        cell["reasons"].extend("probe: " + reason for reason in reasons)
        for expected in sorted({fixture["expected"] for fixture in fixtures if fixture["track"] == track}):
            raw = fixture_input(logic, expected)
            originals = [fixture for fixture in fixtures
                         if (fixture["track"], fixture["logic"], fixture["expected"]) == (track, logic, expected)]
            if originals:
                path = fixture_path(runner.args.prior_evidence, originals[0])
                if build.digest(path) != originals[0]["input_sha256"]:
                    raise ValueError("official fixture hash mismatch: " + str(path))
            else:
                path = runner.args.output / "fixtures" / f"{track}-{logic}-{expected}.smt2"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
            result = runner.solver(directory / "fixtures", "fixture-" + expected, track, logic, raw)
            wrong, fixture_findings = answer_findings(result, [expected], track)
            correct = result["rc"] == 0 and result["answers"] == [expected] and not fixture_findings
            cell["fixtures"].append(dict(correct=correct, wrong=wrong, source=str(path), result=result))
            if not correct:
                cell["reasons"].append("official fixture failed: " + expected)
        for index, row in enumerate(selection_rows(manifest, track, logic)):
            result = validate_selection(runner, directory / f"selection-{index:02}", track, logic, row)
            cell["selections"].append(result)
            cell["reasons"].extend(row["id"] + ": " + reason for reason in result["reasons"])
            cell["warnings"].extend(row["id"] + ": " + warning for warning in result["warnings"])
        cell["entered"] = not cell["reasons"]
    build.write_json(directory / "result.json", cell)
    print(track, logic, "admitted", admitted, "entered", cell["entered"],
          "samples", len(cell["selections"]), "findings", len(cell["reasons"]), flush=True)
    return cell


def write_table(path, cells):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, TABLE_FIELDS, delimiter="\t")
        writer.writeheader()
        for cell in cells:
            samples, fixtures = cell["selections"], cell["fixtures"]
            row = dict(track=cell["track"], logic=cell["logic"], admitted="yes" if cell["admitted"] else "no",
                       entered="yes" if cell["entered"] else "no", fixtures_passed=sum(f["correct"] for f in fixtures),
                       fixtures_total=len(fixtures), selected=len(samples),
                       executed=sum(sample["result"] is not None for sample in samples),
                       decided=sum(a in DECIDED for sample in samples
                                   for a in (sample["result"] or {}).get("answers", [])),
                       wrong=sum(f["wrong"] for f in fixtures) + sum(s["wrong"] for s in samples),
                       models_valid=sum(s["model_valid"] is True for s in samples),
                       models_total=sum(s["model_valid"] is not None for s in samples),
                       cores_valid=sum(s["core_valid"] is True for s in samples),
                       cores_total=sum(s["core_valid"] is not None or
                                       (cell["track"] == "UnsatCore" and s["judge"] is not None)
                                       for s in samples),
                       unconfirmed=sum(s.get("unconfirmed", 0) for s in samples),
                       warning="; ".join(cell.get("warnings", [])),
                       reason="; ".join(cell["reasons"]),
                       evidence=cell["evidence"])
            writer.writerow(row)


def prepare_package(args):
    archive = args.package
    if archive is None:
        initial = args.output / "package-input"
        if not initial.exists():
            with (args.output / "package-build.log").open("wb") as log:
                subprocess.run(["timeout", "-s", "9", "1800", sys.executable, str(build.HERE / "build.py"),
                                "--source-dir", str(args.source_dir), "--target-dir", str(args.target_dir),
                                "--output", str(initial), "--commit", args.commit, "--cores", args.cores],
                               check=True, stdout=log, stderr=subprocess.STDOUT)
        archive = initial / "axiom-smt.tar.gz"
    unpacked = args.output / "unpacked"
    unpacked.mkdir(exist_ok=True)
    package = unpacked / "axiom-smt"
    with tarfile.open(archive) as packed:
        if package.exists():
            for name in ("build-receipt.json", "hashes.json"):
                if (package / name).read_bytes() != packed.extractfile("axiom-smt/" + name).read():
                    raise ValueError("existing package differs from archive; use an unused output")
        else:
            packed.extractall(unpacked, filter="data")
    receipt = json.loads((package / "build-receipt.json").read_text())
    if receipt["commit"] != args.commit:
        raise ValueError("package revision differs from requested revision")
    for name, expected in receipt["source_sha256"].items():
        if build.digest(args.source_dir / name) != expected:
            raise ValueError("packaged solver source differs: " + name)
    for name, expected in json.loads((package / "hashes.json").read_text()).items():
        if build.digest(package / name) != expected:
            raise ValueError("package payload hash mismatch: " + name)
    return package, receipt


def refresh_pairs(args, runner, divisions_path, requested):
    refresh = getattr(args, "refresh", False)
    if refresh and (not args.only or not args.resume):
        raise ValueError("--refresh requires --only and --resume")
    if not args.only:
        return requested, {}
    previous_evidence = json.loads((args.output / "evidence.json").read_text())
    expected_identity = dict(commit=args.commit, identity=runner.identity,
                             divisions_sha256=build.digest(divisions_path),
                             manifest_sha256=build.digest(args.selection_manifest),
                             ci_source_pins_sha256=build.digest(args.prior_evidence / "logs/official-ci-source-pins.json"))
    if refresh:
        del expected_identity["commit"], expected_identity["identity"]
        if previous_evidence["identity"]["rootfs"] != runner.identity["rootfs"]:
            raise ValueError("partial refresh requires matching rootfs evidence")
    if not args.resume or any(previous_evidence.get(key) != value for key, value in expected_identity.items()):
        raise ValueError("partial refresh requires matching complete resume evidence")
    selected = {tuple(value.split(":")) for value in args.only}
    if not selected <= set(requested):
        raise ValueError("partial refresh contains an unofficial track/logic pair")
    retained = {(cell["track"], cell["logic"]): cell for cell in previous_evidence["cells"]}
    if set(retained) != set(requested):
        raise ValueError("partial refresh requires evidence for every official pair")
    if refresh:
        fixtures = json.loads((args.prior_evidence / "logs/official-ci-replay.json").read_text())["cases"]
        for cell in retained.values():
            expected = {hashlib.sha256(fixture_input(cell["logic"], f["expected"])).hexdigest()
                        for f in fixtures if f["track"] == cell["track"]} if cell["admitted"] else set()
            recorded = {f["result"]["input_sha256"] for f in cell["fixtures"]}
            if expected != recorded:
                raise ValueError("partial refresh requires matching fixture coverage")
    return [pair for pair in requested if pair in selected], retained


def verify_final_package(final, config, receipt):
    with tarfile.open(final / "axiom-smt.tar.gz") as archive:
        packaged = json.load(archive.extractfile("axiom-smt/participations.json"))
        packaged_receipt = json.load(archive.extractfile("axiom-smt/build-receipt.json"))
        if packaged != config or packaged_receipt != receipt:
            raise ValueError("existing final package differs; use an unused output")


def derive(args):
    if args.output.exists() and not args.resume:
        raise ValueError("output exists; use an unused directory or --resume with the same frozen inputs")
    args.output.mkdir(parents=True, exist_ok=True)
    previous = args.output / "previous-participations.json"
    if not previous.exists():
        previous.write_bytes((args.source_dir / "tools/submission/participations.json").read_bytes())
    package, receipt = prepare_package(args)
    runner = Runner(args, package)
    runner.setup()
    divisions_path = args.source_dir / "tools/bench/smtcomp_2026_divisions.json"
    divisions = json.loads(divisions_path.read_text())
    fixtures = json.loads((args.prior_evidence / "logs/official-ci-replay.json").read_text())["cases"]
    validate_ci_fixtures(args.prior_evidence, fixtures)
    manifest = json.loads(args.selection_manifest.read_text())
    requested, retained = refresh_pairs(args, runner, divisions_path, official_pairs(divisions))
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        cells = list(pool.map(lambda pair: validate_pair(runner, *pair, fixtures, manifest), requested))
    if retained:
        retained.update({(cell["track"], cell["logic"]): cell for cell in cells})
        cells = [retained[pair] for pair in official_pairs(divisions)]
    for cell in cells:
        # Relative to the output directory, so the committed evidence table carries no machine path.
        cell["evidence"] = "/".join(("cells", cell["track"], cell["logic"], "result.json"))
    config = configuration(cells)
    evidence = dict(commit=args.commit, identity=runner.identity, divisions_sha256=build.digest(divisions_path),
                    manifest_sha256=build.digest(args.selection_manifest), cells=cells,
                    ci_source_pins_sha256=build.digest(args.prior_evidence / "logs/official-ci-source-pins.json"),
                    delta=delta(json.loads(previous.read_text()), config, cells))
    build.write_json(args.output / "evidence.json", evidence)
    final = args.output / "package-final"
    if not final.exists():
        binaries = {variant: package / "bin" / ("axiom-smt-" + variant) for variant in ("default", "certify")}
        build.package(binaries, config, final, receipt, build.submission_documents(args.source_dir))
    verify_final_package(final, config, receipt)
    write_table(args.source_dir / "tools/submission/participations-evidence.tsv", cells)
    build.write_json(args.source_dir / "tools/submission/participations.json", config)
    print(json.dumps({"entered": sum(c["entered"] for c in cells),
                      "failing": sum(c["admitted"] and not c["entered"] for c in cells),
                      "added": len(evidence["delta"]["added"]), "removed": len(evidence["delta"]["removed"])}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source-dir", "target-dir", "output", "container-state", "prior-evidence",
                 "selection-manifest", "scrambler", "dolmen", "reference"):
        parser.add_argument("--" + name, type=build.absolute_path, required=True)
    parser.add_argument("--package", type=build.absolute_path, help="existing build.py archive of the same solver bytes")
    parser.add_argument("--z3", type=build.absolute_path, help="optional fallback for undecided cvc5 responses")
    parser.add_argument("--only", action="append", default=[], metavar="TRACK:LOGIC",
                        help="refresh one official cell using complete matching --resume evidence")
    parser.add_argument("--refresh", action="store_true",
                        help="allow new solver bytes for --only; retain other cells with their original identities")
    parser.add_argument("--podman", type=build.absolute_path, default=Path("/run/current-system/sw/bin/podman"))
    parser.add_argument("--commit", required=True)
    parser.add_argument("--cores", required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9a-f]{9,40}", args.commit):
        parser.error("commit must be a hexadecimal revision")
    derive(args)


if __name__ == "__main__":
    main()
