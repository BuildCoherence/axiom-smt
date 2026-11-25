import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import all_logic_admission as admission  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402

SAT = b"(set-info :status sat)\n(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun x () U)\n" \
      b"(assert (= x x))\n(check-sat)\n(exit)\n"
LIA = b"(set-logic QF_LIA)\n(declare-fun x () Int)\n(assert (> x 0))\n(check-sat)\n(exit)\n"

FAKE_CAPTURE = r'''
import os, signal, sys, time
data = sys.stdin.buffer.read()
with open(os.environ["FAKE_ARGV_LOG"], "a") as log:
    log.write(" ".join(sys.argv[1:]) + "\n")
if b"CRASHMARK" in data:
    os.kill(os.getpid(), signal.SIGSEGV)
if b"SLOWMARK" in data:
    time.sleep(30)
rows = ["axiom-smt-cli-capture\t1", "input\t" + data.hex()]
def event(status, command, detail=""):
    rows.append("\t".join(["event", str(ordinal()), status, command.encode().hex(), "0", "0", "-",
                           detail.encode().hex() if detail else "", "28"]))
def ordinal():
    return sum(row.startswith(("event", "gap")) for row in rows)
if b"(set-logic QF_UF)" not in data:
    event("rejected", "set-logic", "unsupported-logic@1:12")
    rows.append("gap\t%d\t%s\t%s" % (ordinal(), b"missing-capture".hex(), b"none".hex()))
    rows.append("end\tincomplete\t0")
else:
    event("accepted", "set-logic")
    if b"STATUSMARK" in data:
        rows.append("sat")
    if b"GAPMARK" in data:
        rows.append("gap\t%d\t%s\t%s" % (ordinal(), b"check-record".hex(), b"lost".hex()))
    checks = data.count(b"(check-sat)")
    for check in range(checks):
        event("accepted", "check-sat")
        rows.append("query\t%d\t%d\t0\t0\t-\t0" % (check, ordinal() - 1))
    suffix = b"(get-model)" in data
    if suffix:
        event("result-dependent", "get-model")
    state = "complete" if checks and not suffix and b"GAPMARK" not in data else "incomplete"
    rows.append("end\t%s\t%d" % (state, checks))
if b"STDERRMARK" in data:
    sys.stderr.write("warning\n")
sys.stdout.write("\n".join(rows) + "\n")
'''

QF_UF_MEMBERS = {
    "a/sat.smt2": SAT,
    "a/malformed.smt2": b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert p\n(check-sat)\n",
    "a/quantified.smt2": b"(set-logic QF_UF)\n(declare-sort U 0)\n(assert\n (forall ((y U)) (= y y)))\n"
                         b"(check-sat)\n",
    "a/slow.smt2": SAT + b"; SLOWMARK\n",
    "a/gap.smt2": SAT + b"; GAPMARK\n",
    "a/status.smt2": SAT + b"; STATUSMARK\n",
    "a/crash.smt2": SAT + b"; CRASHMARK\n",
    "a/two-checks.smt2": b"(set-logic QF_UF)\n(check-sat)\n(check-sat)\n",
    "a/model.smt2": b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert p)\n(check-sat)\n(get-model)\n",
    "a/const.smt2": b"(set-logic QF_UF)\n(declare-const p Bool)\n(assert p)\n(check-sat)\n",
    "a/large.smt2": b"(set-logic QF_UF)\n(declare-fun p () Bool)\n" + b"(assert p)\n" * 600 + b"(check-sat)\n",
    "a/undeclared.smt2": SAT,
}
INCREMENTAL_MEMBERS = {
    "b/push.smt2": b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(push 1)\n(assert p)\n(check-sat)\n"
                   b"(pop 1)\n(check-sat)\n(exit)\n",
    "b/no-exit.smt2": b"(set-logic QF_UF)\n(check-sat)\n",
}


def tar_zst(path, members):
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w") as archive:
        for name, payload in members:
            info = tarfile.TarInfo(name)
            if payload is None:
                info.type = tarfile.SYMTYPE
                info.linkname = "../../outside.smt2"
                archive.addfile(info)
            else:
                info.size = len(payload)
                archive.addfile(info, io.BytesIO(payload))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(subprocess.run(["zstd", "-q", "-c"], input=buffer.getvalue(), check=True,
                                    capture_output=True).stdout)


def gz_json(path, value):
    path.write_bytes(gzip.compress(json.dumps(value).encode(), mtime=0))


def file_record(identity, incremental):
    collection, logic, *family, name = identity.split("/")
    return {"incremental": incremental, "logic": logic, "family": family, "name": name}


class Release:
    """A two-logic, two-collection release with every classification case and its organizer files."""

    def __init__(self, root, scan_bytes=4096):
        self.root = root
        release = root / "release"
        archives = {
            ("non-incremental", "QF_UF"): [(f"non-incremental/QF_UF/{name}", data)
                                           for name, data in QF_UF_MEMBERS.items()],
            ("non-incremental", "QF_LIA"): [("non-incremental/QF_LIA/c/lia.smt2", LIA)],
            ("incremental", "QF_UF"): [(f"incremental/QF_UF/{name}", data)
                                       for name, data in INCREMENTAL_MEMBERS.items()],
        }
        archives[("non-incremental", "QF_UF")] += [
            ("non-incremental/QF_UF/a/link.smt2", None),
            ("non-incremental/QF_UF/../escape.smt2", SAT),
            ("non-incremental/QF_UF/a/sat.smt2", SAT),
        ]
        manifest = []
        for (collection, logic), members in archives.items():
            path = release / collection / f"{logic}.tar.zst"
            tar_zst(path, members)
            manifest.append({"collection": collection, "record": "1", "name": path.name,
                             "size": path.stat().st_size, "url": "fixture",
                             "checksum": "md5:" + selection.digest(path, "md5")})
        (release / "manifest.json").write_text(json.dumps(manifest))
        (release / "verification.json").write_text(json.dumps([{**row, "verified": True} for row in manifest]))
        declared = [name for name in QF_UF_MEMBERS if name != "a/undeclared.smt2"] + ["a/missing.smt2"]
        self.population = (
            [f"non-incremental/QF_UF/{name}" for name in declared]
            + ["non-incremental/QF_LIA/c/lia.smt2"]
            + [f"incremental/QF_UF/{name}" for name in INCREMENTAL_MEMBERS]
            + ["non-incremental/QF_AX/d/orphan.smt2"])
        organizer = root / "organizer"
        organizer.mkdir()
        gz_json(organizer / admission.METADATA, {
            "non_incremental": [{"file": file_record(identity, False), "status": "sat", "asserts": 1}
                                for identity in self.population if identity.startswith("non-")],
            "incremental": [{"file": file_record(identity, True), "check_sats": 2}
                            for identity in self.population if identity.startswith("incremental/")]})
        for track, name in selection.TRACK_FILES.items():
            rows = []
            if track == "SingleQuery":
                rows = [{"file": file_record("non-incremental/QF_UF/a/sat.smt2", False), "track": track,
                         "solver": "s", "result": "sat"}]
            gz_json(organizer / name, {"results": rows})
        self.release, self.organizer = release, organizer
        profile = json.loads(admission.PROFILE.read_text())
        profile["budgets"].update({"scan_bytes": scan_bytes, "capture_seconds": 2, "hold_bytes": 1 << 20})
        self.profile = root / "profile.json"
        self.profile.write_text(json.dumps(profile))
        self.binary = root / "fake-axiom-smt"
        self.binary.write_text(f"#!{sys.executable}\n{FAKE_CAPTURE}")
        self.binary.chmod(0o755)
        self.argv_log = root / "argv.log"
        self.pins = mock.patch.multiple(
            selection, RELEASE_MANIFEST_SHA256=selection.digest(release / "manifest.json"),
            RELEASE_VERIFICATION_SHA256=selection.digest(release / "verification.json"),
            SOURCE_SHA256={name: selection.digest(organizer / name) for name in selection.SOURCE_SHA256})

    def freeze(self, output):
        with self.pins, mock.patch.dict(os.environ, {"FAKE_ARGV_LOG": str(self.argv_log)}):
            return admission.freeze(self.release, self.organizer, self.binary, output, self.profile)

    def run(self, output, only=()):
        with mock.patch.dict(os.environ, {"FAKE_ARGV_LOG": str(self.argv_log)}):
            return admission.run(output, 2, set(only))


def rows(output):
    found = {}
    for path in sorted((output / "shards").glob("*.rows.jsonl.gz")):
        with gzip.open(path, "rb") as source:
            for line in source:
                row = json.loads(line)
                found.setdefault(row["id"], []).append(row)
    return found


def classes(row):
    return tuple(row[name]["class"] for name in
                 ("source_validity", "command_profile", "candidate_capability", "execution"))


class InventoryTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.release = Release(self.root)
        self.output = self.root / "inventory"

    def tearDown(self):
        self.temporary.cleanup()

    def test_inventory_keeps_every_archive_member_and_fixed_denominator(self):
        protocol = self.release.freeze(self.output)
        self.assertEqual(protocol["logic_probes"]["QF_LIA"]["accepted"], False)
        first = self.release.run(self.output, {"non-incremental/QF_LIA"})
        expected_ids = set(self.release.population) | {
            "non-incremental/QF_UF/a/undeclared.smt2", "non-incremental/QF_UF/a/link.smt2",
            "non-incremental/QF_UF/../escape.smt2"}
        self.assertFalse(first["inventory_complete"])
        self.assertEqual(first["rows"], len(self.release.population))
        self.assertEqual(first["by_logic"]["QF_UF"]["execution"], {"unstarted": 14})
        final = self.release.run(self.output)
        found = rows(self.output)
        self.assertEqual(set(found), expected_ids - {"non-incremental/QF_AX/d/orphan.smt2"})
        self.assertEqual(final["rows"], len(expected_ids) + 1)
        self.assertEqual(final["declared_population"], len(self.release.population))
        self.assertTrue(final["inventory_complete"])
        self.assertFalse(final["integrity_ok"])
        self.assertEqual(final["integrity"], {"ok": 14, "undeclared-member": 1, "unsafe-member": 2,
                                              "duplicate-member": 1, "missing-member": 1, "missing-archive": 1})
        self.assertEqual(final["by_logic"]["QF_AX"]["execution"], {"harness": 1})
        self.assertEqual(final["duplicate_rows"], 1)
        uf = final["by_logic"]["QF_UF"]
        self.assertEqual(sum(uf["rows"].values()), 18)
        self.assertEqual(uf["execution"], {"complete": 11, "harness": 6, "resource": 1})
        self.assertEqual(final["no_search_violations"], 1)
        self.assertEqual(final["candidate_faults"], 1)

    def test_parts_partition_an_archive_without_loss(self):
        whole = self.root / "whole"
        self.release.freeze(whole)
        expected = self.release.run(whole)
        profile = json.loads(self.release.profile.read_text())
        profile["budgets"]["part_compressed_bytes"] = 300
        self.release.profile.write_text(json.dumps(profile))
        protocol = self.release.freeze(self.output)
        self.assertGreater(protocol["archives"]["non-incremental/QF_UF"]["parts"], 2)
        split = self.release.run(self.output)
        for key in ("rows", "integrity", "by_logic", "declared_population", "archives"):
            self.assertEqual(split[key], expected[key])
        self.assertEqual({identity: len(entries) for identity, entries in rows(self.output).items()},
                         {identity: len(entries) for identity, entries in rows(whole).items()})

    def test_selected_manifest_is_not_full_release_population(self):
        self.release.freeze(self.output)
        summary = self.release.run(self.output)
        found = rows(self.output)
        selected = [identity for identity, entries in found.items() if entries[0]["selected"]]
        self.assertEqual(selected, ["non-incremental/QF_UF/a/sat.smt2"])
        self.assertGreater(summary["declared_population"], len(selected))
        self.assertEqual(found["non-incremental/QF_LIA/c/lia.smt2"][0]["divisions"]["SingleQuery"], "QF_LinearIntArith")

    def test_source_logic_profile_and_capability_are_independent(self):
        self.release.freeze(self.output)
        self.release.run(self.output)
        found = {identity: entries[0] for identity, entries in rows(self.output).items()}
        uf = "non-incremental/QF_UF/a/"
        expected = {
            uf + "sat.smt2": ("valid", "fits", "supported", "complete"),
            uf + "malformed.smt2": ("malformed", "unadjudicated", "supported", "complete"),
            uf + "quantified.smt2": ("outside-declared-logic", "fits", "supported", "complete"),
            uf + "slow.smt2": ("valid", "fits", "unadjudicated", "resource"),
            uf + "gap.smt2": ("valid", "fits", "unadjudicated", "harness"),
            uf + "status.smt2": ("valid", "fits", "unadjudicated", "harness"),
            uf + "crash.smt2": ("valid", "fits", "unadjudicated", "complete"),
            uf + "two-checks.smt2": ("valid", "outside", "supported", "complete"),
            uf + "model.smt2": ("valid", "fits", "supported", "complete"),
            uf + "const.smt2": ("valid", "fits", "supported", "complete"),
            uf + "large.smt2": ("valid", "unadjudicated", "supported", "complete"),
            uf + "undeclared.smt2": ("valid", "fits", "supported", "complete"),
            uf + "missing.smt2": ("unadjudicated",) * 3 + ("harness",),
            uf + "link.smt2": ("unadjudicated",) * 3 + ("harness",),
            "non-incremental/QF_LIA/c/lia.smt2": ("valid", "fits", "unsupported", "complete"),
            "incremental/QF_UF/b/push.smt2": ("valid", "fits", "supported", "complete"),
            "incremental/QF_UF/b/no-exit.smt2": ("valid", "outside", "supported", "complete"),
        }
        for identity, axes in expected.items():
            with self.subTest(identity=identity):
                self.assertEqual(classes(found[identity]), axes)
        self.assertEqual(found[uf + "model.smt2"]["result_dependent_suffix"], 1)
        self.assertEqual(found[uf + "crash.smt2"]["candidate_fault"], "signal 11")
        self.assertEqual(found[uf + "sat.smt2"]["file_status"], "sat")
        self.assertEqual(found[uf + "sat.smt2"]["sha256"], hashlib.sha256(SAT).hexdigest())
        self.assertEqual(found["non-incremental/QF_LIA/c/lia.smt2"]["preparation"]["kind"], "logic-probe")

    def test_preparation_emits_no_status_and_never_runs_solver(self):
        self.release.freeze(self.output)
        self.release.run(self.output)
        invocations = self.release.argv_log.read_text().splitlines()
        self.assertGreater(len(invocations), 10)
        self.assertEqual(set(invocations), {"--capture-cli"})
        status_row = rows(self.output)["non-incremental/QF_UF/a/status.smt2"][0]
        self.assertEqual(status_row["execution"]["reasons"], ["status line emitted during no-solve preparation"])

    def test_bounded_attempts_never_relaunch_spent_shards(self):
        self.release.freeze(self.output)
        archive = self.release.release / "incremental" / "QF_UF.tar.zst"
        archive.write_bytes(archive.read_bytes() + b"drift")
        self.release.run(self.output, {"incremental/QF_UF"})
        summary = self.release.run(self.output, {"incremental/QF_UF"})
        again = self.release.run(self.output, {"incremental/QF_UF"})
        ledger = [json.loads(line) for line in (self.output / "attempts.jsonl").read_text().splitlines()]
        self.assertEqual([event["event"] for event in ledger], ["reserved", "failed"] * 2)
        self.assertEqual(again, {**summary, "summarized": again["summarized"]})
        self.assertEqual(summary["archives"]["incremental/QF_UF"], "attempts-exhausted")
        self.assertEqual(summary["by_logic"]["QF_UF"]["execution"]["harness"], 2)
        self.assertEqual(summary["rows"], len(self.release.population))

    def test_changed_inventory_code_fails_before_launch(self):
        code = self.root / "code.py"
        code.write_text("pinned")
        with mock.patch.object(admission, "CODE", (code,)):
            self.release.freeze(self.output)
            code.write_text("changed")
            with self.assertRaisesRegex(ValueError, "inventory code changed"):
                self.release.run(self.output)
        self.assertFalse((self.output / "attempts.jsonl").exists())

    def test_changed_candidate_fails_before_launch(self):
        self.release.freeze(self.output)
        self.release.binary.write_text(self.release.binary.read_text() + "\n# changed\n")
        with self.assertRaisesRegex(ValueError, "candidate binary changed"):
            self.release.run(self.output)
        self.assertFalse((self.output / "attempts.jsonl").exists())


class ScanTest(unittest.TestCase):
    def scan(self, text, limit=1 << 20):
        return admission.scan_source(text, limit)

    def test_strings_quoted_symbols_and_comments_hide_parentheses(self):
        result = self.scan(b'(set-info :source |a ) (\nb|)\n; ) (\n(set-info :note "x "") (")\n'
                           b'(set-logic\n QF_UF)(check-sat)\n')
        self.assertEqual(result["lexical"], "ok")
        self.assertEqual(result["heads"], [b"set-info", b"set-info", b"set-logic", b"check-sat"])
        self.assertEqual(admission.declared_value(result, b"set-logic"), ["QF_UF"])

    def test_lexical_failures_are_malformed(self):
        cases = {b"(check-sat))": "unbalanced ')'", b"(assert true": "unbalanced '('",
                 b'(set-info :x "open)\n': "unterminated string", b"(assert |x)\n": "unterminated quoted",
                 b"stray (check-sat)": "top-level atom", b"((check-sat))": "without a head"}
        for source, reason in cases.items():
            with self.subTest(source=source):
                result = self.scan(source)
                self.assertEqual(result["lexical"], "malformed")
                self.assertIn(reason, result["reason"])

    def test_quantifier_found_in_deep_lines(self):
        source = b"(set-logic QF_UF)\n(assert (and\n  (exists ((x U)) true)\n  true))\n(check-sat)\n"
        self.assertTrue(self.scan(source)["quantifier"])
        validity = admission.source_validity(self.scan(source), "QF_UF")
        self.assertEqual(validity["class"], "outside-declared-logic")
        quantified = self.scan(source.replace(b"QF_UF", b"UF"))
        self.assertEqual(admission.source_validity(quantified, "UF")["class"], "unadjudicated")
        arithmetic = b"(set-logic QF_UF)\n(declare-fun f (Int) Int)\n(assert (= (f 1) (+ 1 1)))\n(check-sat)\n"
        self.assertEqual(admission.source_validity(self.scan(arithmetic), "QF_UF")["class"], "unadjudicated")

    def test_independent_readers_must_agree(self):
        malformed = self.scan(b"(set-logic QF_UF)(assert p")
        self.assertEqual(admission.source_validity(malformed, "QF_UF", ("valid", "v"))["class"], "unadjudicated")
        self.assertEqual(admission.source_validity(malformed, "QF_UF", ("malformed", "v"))["class"], "malformed")
        clean = self.scan(SAT)
        self.assertEqual(admission.source_validity(clean, "QF_UF", ("valid", "v"))["class"], "valid")
        self.assertEqual(admission.source_validity(clean, "QF_UF", (None, "limit"))["class"], "unadjudicated")

    def test_truncated_scan_is_unadjudicated(self):
        result = self.scan(SAT, 20)
        self.assertEqual(result["lexical"], "truncated")
        self.assertEqual(admission.source_validity(result, "QF_UF")["class"], "unadjudicated")
        profile = json.loads(admission.PROFILE.read_text())
        self.assertEqual(admission.command_profile(result, "non-incremental", "QF_UF", profile)[0]["class"],
                         "unadjudicated")

    def test_profile_follows_the_official_scrambler(self):
        profile = json.loads(admission.PROFILE.read_text())
        cases = {
            b"(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)": "fits",
            b"(set-option :produce-unsat-cores true)(set-logic QF_UF)(check-sat)": "fits",
            b"(set-option :produce-models true)(set-logic QF_UF)(check-sat)": "outside",
            b"(set-option :print-success true)(set-logic QF_UF)(check-sat)": "outside",
            b"(set-logic QF_UF)(define-fun-rec f () Bool true)(check-sat)": "outside",
        }
        for source, expected in cases.items():
            with self.subTest(source=source):
                verdict, _ = admission.command_profile(self.scan(source), "non-incremental", "QF_UF", profile)
                self.assertEqual(verdict["class"], expected, verdict)

    def test_profile_rules(self):
        profile = json.loads(admission.PROFILE.read_text())
        cases = {
            b"(set-logic QF_UF)(declare-sort U 1)(check-sat)": "nonzero arity",
            b"(set-logic QF_UF)(define-sort S (X) X)(check-sat)": "define-sort with parameters",
            b"(set-logic QF_UF)(push 1)(check-sat)": "push outside",
            b"(declare-fun p () Bool)(set-logic QF_UF)(check-sat)": "before set-logic",
            b"(set-logic QF_UF)(set-option :random-seed 1)(check-sat)": "set-option outside",
            b"(set-logic QF_UF)(get-model)(check-sat)": "before any check-sat",
            b"(set-logic QF_UF)(declare-datatypes ((D 0)) (((c))))(check-sat)": "without datatypes",
            b"(set-logic QF_UF)(exit)(check-sat)": "exit before",
            b"(set-logic QF_UF)(set-logic QF_UF)(check-sat)": "second set-logic",
            b"(set-logic QF_UF)(check-sat-assuming (p))": "check-sat-assuming outside",
        }
        for source, reason in cases.items():
            with self.subTest(source=source):
                verdict, _ = admission.command_profile(self.scan(source), "non-incremental", "QF_UF", profile)
                self.assertEqual(verdict["class"], "outside")
                self.assertTrue(any(reason in text for text in verdict["reasons"]), verdict)
        fits, _ = admission.command_profile(
            self.scan(b"(set-option :print-success false)(set-logic QF_DT)(declare-datatypes ((D 0)) (((c))))"
                      b"(check-sat)(exit)"), "non-incremental", "QF_DT", profile)
        self.assertEqual(fits["class"], "fits")


class ValidatorTest(unittest.TestCase):
    """Qualifies the pinned Dolmen diagnostics this inventory relies on."""

    def test_dolmen_splits_malformed_from_outside_logic(self):
        _, validator = admission.model_validation.toolchain()
        budgets = json.loads(admission.PROFILE.read_text())["budgets"]
        cases = {
            SAT: "valid", LIA: "valid",
            b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert p\n(check-sat)\n": "malformed",
            b"(set-logic QF_LIA)\n(declare-fun p () Bool)\n(assert (= p 1))\n(check-sat)\n": "malformed",
            b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert (= p 1))\n(check-sat)\n": None,
            b"(set-logic QF_LRA)\n(declare-fun x () Real)\n(declare-fun f (Real) Real)\n"
            b"(assert (= (* (f x) 2) 0))\n(check-sat)\n": None,
            b"(set-logic QF_UF)\n(assert q)\n(check-sat)\n": None,
            b"(set-logic QF_UFLIA)\n(declare-fun f (Int) Int)\n(assert (= (* (f 1) 2) 4))\n(check-sat)\n": None,
            b"(set-logic QF_UF)\n(declare-fun x () Int)\n(assert (> x 0))\n(check-sat)\n":
                "outside-declared-logic",
            b"(set-logic QF_UF)\n(declare-sort U 0)\n(assert (forall ((y U)) (= y y)))\n(check-sat)\n":
                "outside-declared-logic",
        }
        with tempfile.TemporaryDirectory() as scratch:
            for source, expected in cases.items():
                with self.subTest(source=source):
                    verdict = admission.validate_source(validator["binary"]["path"], source, len(source),
                                                        budgets, scratch)
                    self.assertEqual(verdict[0], expected, verdict)
            self.assertEqual(admission.validate_source(validator["binary"]["path"], SAT, 1 << 30, budgets,
                                                       scratch)[0], None)


@unittest.skipUnless(os.environ.get("AXIOM_SMT_CAPTURE_BINARY"), "set AXIOM_SMT_CAPTURE_BINARY to a release build")
class RealCaptureTest(unittest.TestCase):
    def test_real_capture_prepares_without_status(self):
        binary = Path(os.environ["AXIOM_SMT_CAPTURE_BINARY"])
        budgets = json.loads(admission.PROFILE.read_text())["budgets"]
        model = SAT.replace(b"(exit)", b"(get-model)\n(exit)")
        cases = {SAT: ("supported", "complete", 1), model: ("supported", "complete", 1),
                 LIA: ("unsupported", "complete", 1)}
        with tempfile.TemporaryDirectory() as scratch:
            for source, (capability, execution, checks) in cases.items():
                with self.subTest(source=source):
                    run = admission.run_capture(binary, source, budgets, scratch)
                    self.assertFalse(any(line.strip() in admission.STATUS_LINES
                                         for line in run["stdout"].splitlines()))
                    verdict = admission.classify_capture(run, source, budgets)
                    self.assertEqual((verdict[0]["class"], verdict[1]["class"], verdict[3]),
                                     (capability, execution, checks))


if __name__ == "__main__":
    unittest.main()
