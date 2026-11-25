#!/usr/bin/env python3
"""Behavioral checks for the array measurement driver."""

import csv
import importlib.util
import json
import subprocess
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location(
    "array_chain_run", Path(__file__).resolve().with_name("array_chain_run.py"))
driver = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(driver)


class DriverTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.inputs = self.root / "input"
        self.inputs.mkdir()
        (self.inputs / "sample.smt2").write_text(
            "(set-logic QF_AX) (set-info :status sat) "
            "(declare-sort I 0) (declare-sort E 0) "
            "(declare-fun a () (Array I E)) (declare-fun i () I) "
            "(assert (= (select a i) (select a i))) (check-sat)\n")
        for name in ("cvc5", "z3"):
            (self.root / (name + ".tsv")).write_text(
                "key\tresult\ttimed_out\terror\nsample.smt2\tsat\t0\t\n")

    def prepare(self):
        args = type("Args", (), dict(
            inputs=str(self.inputs), workdir=str(self.root / "prepared"),
            expected_cvc5=str(self.root / "cvc5.tsv"),
            expected_z3=str(self.root / "z3.tsv"), cvc5=None, z3=None,
            runner="", cpu_set="", timeout=10))()
        return driver.prepare(args)

    def fake_harness(self):
        path = self.root / "harness"
        path.write_text(
            "#!/usr/bin/env python3\n"
            "import os\nfrom pathlib import Path\n"
            "listing=Path(os.environ['ARRAY_CHAIN_LIST']).read_text().strip().split('\\t')\n"
            "row=['0']*%d\n" % len(driver.FIELDS) +
            "row[0:5]=[listing[0],listing[1],'sat','evaluation','sat']\n"
            "row[16:18]=['true','false']\nrow[21]=''\n"
            "Path(os.environ['ARRAY_CHAIN_OUTPUT']).write_text('\\t'.join(row)+'\\n')\n"
            "Path(__file__).with_suffix('.calls').open('a').write('called\\n')\n")
        path.chmod(0o755)
        return path

    def run_args(self, manifest, harness):
        return type("Args", (), dict(
            workdir=str(self.root / "run"), manifest=str(manifest),
            harness=str(harness), plant="", nodes=None, lemmas=None,
            rows=None, timeout=10, runner="", cpu_set="", jobs=1))()

    def alter_harness(self, **changes):
        harness = self.fake_harness()
        code = ("\nrow=Path(os.environ['ARRAY_CHAIN_OUTPUT']).read_text().strip().split('\\t')\n")
        for field, value in changes.items():
            code += "row[%d]=%r\n" % (driver.FIELDS.index(field), value)
        code += "Path(os.environ['ARRAY_CHAIN_OUTPUT']).write_text('\\t'.join(row)+'\\n')\n"
        harness.write_text(harness.read_text() + code)
        return harness

    def test_cli_timeout_default_and_override_are_recorded_in_summary(self):
        manifest = self.prepare()
        harness = self.fake_harness()
        for name, option, expected in (("default-limit", [], 1200),
                                       ("custom-limit", ["--timeout", "17"], 17)):
            workdir = self.root / name
            command = [sys.executable, "-B", str(SPEC.origin), "run", "--manifest", str(manifest),
                       "--harness", str(harness), "--workdir", str(workdir)] + option
            result = subprocess.run(command, capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            summary = json.loads(result.stdout.strip().splitlines()[-1])
            self.assertEqual(summary["timeout"], expected)
            self.assertEqual(summary["right"], 1)
            self.assertEqual(json.loads((workdir / "totals.json").read_text())["timeout"], expected)
            self.assertEqual(json.loads((workdir / "config.json").read_text())["timeout"], expected)
            self.assertEqual(harness.with_suffix(".calls").read_text().count("called"),
                             1 if name == "default-limit" else 2)

    def test_timeout_is_passed_to_the_process_and_abnormal_is_not_right(self):
        harness = self.fake_harness()
        harness.write_text(harness.read_text() + "import time\ntime.sleep(5)\n")
        args = self.run_args(self.prepare(), harness)
        args.timeout = 1
        totals = driver.run(args)
        self.assertEqual(totals["timeout"], 1)
        self.assertEqual(totals["abnormal"], 1)
        self.assertEqual(totals["right"], 0)
        self.assertEqual(driver.failed_exit(totals), 1)

    def test_definitions_reference_term_set_and_count(self):
        reference = driver.reference
        translator = reference.translator
        census = []
        collect = translator.collect

        def capture(terms, inference):
            result = collect(terms, inference)
            census.append(result)
            return result

        original = reference.FIXTURE / "orig/swap_swap_invalid_t3_np_nf_ai_00009_005.smt2"
        with patch.object(translator, "collect", side_effect=capture):
            result = translator.Translator(translator.parse_file(str(original))).translate()
        stores, pairs, indices, _ = census[-1]
        self.assertEqual(result["sharing"], "fresh-constants")
        self.assertEqual(len(stores), 28)
        self.assertEqual(len(pairs), 13)
        self.assertEqual(set(indices.values()), {"i0", "i1", "i2", "i3", "i4", "i5", "i7", "i8"})
        others = set(indices.values()) - {"i3"}
        others.update("__w%d" % i for i in range(len(pairs)))
        self.assertEqual(others, {"i0", "i1", "i2", "i4", "i5", "i7", "i8"} |
                         {"__w%d" % i for i in range(13)})
        self.assertEqual(result["n_instances_raw"], 601)
        self.assertEqual(result["n_instances_raw"] - 253, 28 * 12 + 12)

    def test_manifest_expected_status_cannot_be_replaced_by_returned_declaration(self):
        manifest = self.prepare()
        items = json.loads(manifest.read_text())
        items[0]["declared"] = "unsat"
        manifest.write_text(json.dumps(items))
        harness = self.alter_harness(declared="sat")
        totals = driver.run(self.run_args(manifest, harness))
        self.assertEqual(totals["wrong"], 1)
        self.assertEqual(totals["right"], 0)

    def test_answered_rows_require_each_check_and_nonzero_exit_without_it(self):
        manifest = self.prepare()
        for number, (status, flags, certify) in enumerate((
            ("sat", dict(evaluated="false"), False),
            ("unsat", dict(evaluated="false", matched="false"), False),
            ("unsat", dict(evaluated="false", matched="true", certified="false"), True),
        )):
            with self.subTest(status=status, flags=flags):
                items = json.loads(manifest.read_text())
                items[0]["declared"] = status
                manifest.write_text(json.dumps(items))
                harness = self.alter_harness(status=status, engine_status=status, **flags)
                args = self.run_args(manifest, harness)
                args.workdir = str(self.root / ("flags-%d" % number))
                args.require_certified = certify
                totals = driver.run(args)
                self.assertEqual(totals["right"], 0)
                self.assertEqual(totals["answered, not shown"], 1)
                command = [sys.executable, "-B", str(SPEC.origin), "run", "--manifest", str(manifest),
                           "--harness", str(harness), "--workdir", args.workdir, "--timeout", "10"]
                if certify:
                    command.append("--require-certified")
                with (self.root / ("flags-%d.log" % number)).open("w") as stream:
                    proc = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, check=False)
                self.assertNotEqual(proc.returncode, 0)

    def test_duplicate_manifest_is_refused_with_typed_message_before_running(self):
        manifest = self.prepare()
        items = json.loads(manifest.read_text())
        manifest.write_text(json.dumps(items + items))
        harness = self.fake_harness()
        with self.assertRaisesRegex(ValueError, "duplicate (key|path)") as caught:
            driver.run(self.run_args(manifest, harness))
        self.assertEqual(type(caught.exception).__name__, "ManifestError")
        self.assertFalse(harness.with_suffix(".calls").exists())

    def test_cached_row_without_completion_record_is_run_again(self):
        harness = self.fake_harness()
        manifest = self.prepare()
        args = self.run_args(manifest, harness)
        self.assertEqual(driver.run(args)["right"], 1)
        item = json.loads(manifest.read_text())[0]
        stem = driver.hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        (Path(args.workdir) / (stem + ".process.json")).unlink()
        self.assertEqual(driver.run(args)["right"], 1)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\ncalled\n")

    def test_returned_file_cannot_claim_another_manifest_item(self):
        harness = self.alter_harness(file=str(self.root / "other.smt2"))
        totals = driver.run(self.run_args(self.prepare(), harness))
        self.assertEqual(totals["error"], 1)
        self.assertEqual(totals["right"], 0)

    def test_different_keys_cannot_repeat_a_path(self):
        manifest = self.prepare()
        items = json.loads(manifest.read_text())
        second = {**items[0], "key": "different"}
        manifest.write_text(json.dumps(items + [second]))
        harness = self.fake_harness()
        with self.assertRaisesRegex(ValueError, "duplicate path"):
            driver.run(self.run_args(manifest, harness))
        self.assertFalse(harness.with_suffix(".calls").exists())

    def test_zero_exit_completion_for_a_different_key_is_run_again(self):
        harness = self.fake_harness()
        manifest = self.prepare()
        args = self.run_args(manifest, harness)
        driver.run(args)
        item = json.loads(manifest.read_text())[0]
        stem = driver.hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        path = Path(args.workdir) / (stem + ".process.json")
        completion = json.loads(path.read_text())
        completion["key"] = "different"
        path.write_text(json.dumps(completion))
        self.assertEqual(driver.run(args)["right"], 1)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\ncalled\n")

    def test_audit_without_completion_does_not_report_right(self):
        harness = self.fake_harness()
        manifest = self.prepare()
        args = self.run_args(manifest, harness)
        driver.run(args)
        item = json.loads(manifest.read_text())[0]
        stem = driver.hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        (Path(args.workdir) / (stem + ".process.json")).unlink()
        audit_args = type("Args", (), dict(source=args.workdir, workdir=str(self.root / "audit")))()
        totals = driver.audit(audit_args)
        self.assertEqual(totals["right"], 0)
        self.assertEqual(totals["answered, not shown"], 1)

    def test_repeated_audit_rows_cannot_inflate_right(self):
        harness = self.fake_harness()
        args = self.run_args(self.prepare(), harness)
        driver.run(args)
        rows = Path(args.workdir) / "rows.tsv"
        lines = rows.read_text().splitlines()
        rows.write_text("\n".join(lines + [lines[1]]) + "\n")
        audit_args = type("Args", (), dict(source=args.workdir, workdir=str(self.root / "audit")))()
        with self.assertRaisesRegex(ValueError, "duplicate row"):
            driver.audit(audit_args)

    def test_engine_agreement_is_required_even_with_a_true_verifier_flag(self):
        harness = self.alter_harness(engine_status="")
        totals = driver.run(self.run_args(self.prepare(), harness))
        self.assertEqual(totals["right"], 0)
        self.assertEqual(totals["answered, not shown"], 1)

    def test_abstract_generation_preserves_roles_and_oracle_status(self):
        manifest = json.loads(self.prepare().read_text())
        self.assertEqual(len(manifest), 1)
        self.assertEqual(manifest[0]["declared"], "sat")
        self.assertEqual(Path(manifest[0]["roles"]).read_text(),
                         "A0\tI\tE\tsel_0\tsto_0\tnone\n")
        self.assertIn("(sel_0 a i)", Path(manifest[0]["abstract"]).read_text())
        self.assertTrue(Path(manifest[0]["abstract"]).is_absolute())

    def test_rows_are_collected_and_resume_does_not_run_again(self):
        harness = self.fake_harness()
        args = self.run_args(self.prepare(), harness)
        self.assertEqual(driver.run(args)["right"], 1)
        self.assertEqual(driver.run(args)["evaluated"], 1)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\n")
        with (Path(args.workdir) / "rows.tsv").open() as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        self.assertEqual(rows[0]["status"], "sat")

    def test_configuration_change_cannot_reuse_clean_rows(self):
        args = self.run_args(self.prepare(), self.fake_harness())
        driver.run(args)
        args.plant = "fresh-defaults"
        with self.assertRaisesRegex(ValueError, "configuration changed"):
            driver.run(args)

    def test_changed_original_cannot_reuse_a_cached_row(self):
        args = self.run_args(self.prepare(), self.fake_harness())
        driver.run(args)
        with (self.inputs / "sample.smt2").open("a") as stream:
            stream.write("; changed\n")
        with self.assertRaisesRegex(ValueError, "changed original"):
            driver.run(args)

    def test_no_row_process_failure_is_recorded(self):
        harness = self.root / "failure"
        harness.write_text("#!/usr/bin/env python3\nraise SystemExit(7)\n")
        harness.chmod(0o755)
        totals = driver.run(self.run_args(self.prepare(), harness))
        self.assertEqual(totals["abnormal"], 1)
        self.assertEqual(totals["error"], 0)
        self.assertEqual(totals["right"], 0)

    def test_abnormal_end_after_answer_is_never_right_and_cli_fails(self):
        harness = self.fake_harness()
        harness.write_text(harness.read_text() + "raise SystemExit(7)\n")
        manifest = self.prepare()
        args = self.run_args(manifest, harness)
        log = self.root / "driver.log"
        with log.open("w") as stream:
            proc = subprocess.run([sys.executable, "-B", str(SPEC.origin), "run",
                                   "--manifest", str(manifest), "--harness", str(harness),
                                   "--workdir", args.workdir, "--timeout", str(args.timeout)], stdout=stream,
                                  stderr=subprocess.STDOUT, check=False)
        self.assertNotEqual(proc.returncode, 0)
        totals = json.loads((Path(args.workdir) / "totals.json").read_text())
        self.assertEqual(totals["abnormal"], 1)
        for category in ("right", "wrong", "sat", "refused", "unknown", "error", "evaluated"):
            self.assertEqual(totals[category], 0)
        rows = list(csv.DictReader((Path(args.workdir) / "rows.tsv").open(), delimiter="\t"))
        self.assertEqual(rows[0]["status"], "abnormal")
        self.assertEqual((Path(args.workdir) / "abnormal-paths.list").read_text(), rows[0]["file"] + "\n")
        self.assertEqual(driver.run(args)["abnormal"], 1)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\ncalled\n")

    def test_caught_abnormal_row_is_normalized_without_its_message(self):
        harness = self.fake_harness()
        harness.write_text(harness.read_text().replace("'sat','evaluation','sat'",
                           "'error(unwind: fixture)','engine',''"))
        args = self.run_args(self.prepare(), harness)
        totals = driver.run(args)
        self.assertEqual(totals["abnormal"], 1)
        self.assertEqual(totals["right"], 0)
        self.assertNotIn("fixture", (Path(args.workdir) / "rows.tsv").read_text())

    def test_abnormal_end_with_partial_row_still_has_a_complete_outcome(self):
        harness = self.fake_harness()
        harness.write_text(harness.read_text() +
                           "Path(os.environ['ARRAY_CHAIN_OUTPUT']).write_text('partial')\n"
                           "raise SystemExit(7)\n")
        args = self.run_args(self.prepare(), harness)
        totals = driver.run(args)
        self.assertEqual(totals["abnormal"], 1)
        with (Path(args.workdir) / "rows.tsv").open() as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        self.assertEqual(rows[0]["status"], "abnormal")
        self.assertEqual(rows[0]["file"], str(self.inputs / "sample.smt2"))

    def test_audit_counts_saved_rows_and_exit_records_without_running(self):
        harness = self.fake_harness()
        args = self.run_args(self.prepare(), harness)
        driver.run(args)
        source = Path(args.workdir)
        item = json.loads(Path(args.manifest).read_text())[0]
        stem = driver.hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        (source / (stem + ".process.json")).write_text('{"returncode": 7}\n')
        destination = self.root / "audit"
        audit_args = type("Args", (), dict(source=str(source), workdir=str(destination)))()
        totals = driver.audit(audit_args)
        self.assertEqual(totals["abnormal"], 1)
        self.assertEqual(totals["right"], 0)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\n")
        self.assertEqual(json.loads((destination / "abnormal-records.json").read_text())[0]["returncode"], 7)

    def test_interrupted_invocation_is_run_again(self):
        harness = self.fake_harness()
        manifest = self.prepare()
        args = self.run_args(manifest, harness)
        workdir = Path(args.workdir)
        workdir.mkdir()
        item = json.loads(manifest.read_text())[0]
        stem = driver.hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        (workdir / (stem + ".started.json")).write_text("{}\n")
        self.assertEqual(driver.run(args)["right"], 1)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\n")

    def test_oracle_disagreement_stops_before_abstraction(self):
        (self.root / "z3.tsv").write_text("key\tresult\n sample.smt2\tunsat\n".replace("\n ", "\n"))
        with self.assertRaisesRegex(ValueError, "oracle disagreement"):
            self.prepare()

    def test_internal_fault_is_counted_as_error_not_incompleteness(self):
        for status in ("error(Internal(OriginalEvaluation))",
                       "unknown(InternalFault(OriginalEvaluation))"):
            row = driver.failed_row(dict(file="input", declared="sat"), status)
            totals = driver.summarize([row])
            self.assertEqual(totals["error"], 1, status)
            self.assertEqual(totals["unknown"], 0, status)
            self.assertEqual(totals["refused"], 0, status)
            self.assertEqual(totals["right"], 0, status)

    def test_incomplete_is_counted_separately_from_refusal(self):
        row = driver.failed_row(dict(file="input", declared="sat"),
                                "refused(Incomplete { bound: Lemmas })")
        totals = driver.summarize([row])
        self.assertEqual(totals["unknown"], 1)
        self.assertEqual(totals["refused"], 0)

    def test_wrong_answer_stops_before_the_next_problem(self):
        harness = self.fake_harness()
        manifest = self.prepare()
        items = json.loads(manifest.read_text())
        items[0]["declared"] = "unsat"
        second = dict(items[0])
        second_file = self.inputs / "second.smt2"
        second_file.write_bytes(Path(second["file"]).read_bytes())
        second.update(key="second.smt2", file=str(second_file))
        manifest.write_text(json.dumps(items + [second]))
        args = self.run_args(manifest, harness)
        args.stop_on_wrong = True
        with self.assertRaisesRegex(ValueError, "wrong chain answer"):
            driver.run(args)
        self.assertEqual(harness.with_suffix(".calls").read_text(), "called\n")
        self.assertEqual(json.loads((Path(args.workdir) / "wrong-answer.json").read_text())["status"], "sat")

    def test_table_comparison_keeps_wrong_reason_and_counts_in_full(self):
        admitted = dict(row="admitted", expected="admitted", cvc5="sat", z3="sat",
                        n_instances_raw="3", n_row="1", n_other="1", n_ext="1", n_witnesses="1")
        refused = dict(row="refused", expected="refused", **{"class": "const-array"})
        row = driver.failed_row(dict(file="/admitted.smt2", declared="sat"), "sat")
        row.update(evaluated="true", instances="3", same_index="1", other_index="1",
                   extensionality="1", witnesses="1")
        refusal = driver.failed_row(dict(file="/refused.smt2", declared="sat"), "refused(Function { symbol: x })")
        refusal.update(stage="admission")
        result = driver.table_comparison([admitted, refused], [row, refusal])
        self.assertEqual(result["counts"]["equal"], 1)
        self.assertEqual(result["counts"]["oracle_counts"], 1)
        self.assertEqual(result["differences"][0]["table"], refused)
        self.assertEqual(result["differences"][0]["harness"], refusal)
        row["same_index"] = "0"
        result = driver.table_comparison([admitted], [row])
        self.assertEqual(result["counts"]["equal"], 0)
        self.assertEqual(result["differences"][0]["differences"][0]["instance_counts"]["same_index"],
                         dict(actual="0", expected="1"))

    def test_table_mode_reads_its_fixture_and_runs_the_harness(self):
        prepared = json.loads(self.prepare().read_text())[0]
        fixture = self.root / "fixture"
        for name in ("orig", "abstract"):
            (fixture / name).mkdir(parents=True)
        (fixture / "orig/sample.smt2").write_bytes(Path(prepared["file"]).read_bytes())
        for extension in ("smt2", "roles"):
            (fixture / ("abstract/sample." + extension)).write_bytes(
                Path(prepared["abstract"] if extension == "smt2" else prepared["roles"]).read_bytes())
        item = dict.fromkeys(driver.reference.COLUMNS, "")
        item.update(row="sample", expected="admitted", cvc5="sat", z3="sat", logic="QF_AX",
                    n_instances_raw="0", n_row="0", n_other="0", n_ext="0", n_witnesses="0")
        (fixture / "array_rows.tsv").write_text("\t".join(driver.reference.COLUMNS) + "\n" +
                                               "\t".join(item[c] for c in driver.reference.COLUMNS) + "\n")
        args = self.run_args(self.root / "unused", self.fake_harness())
        args.fixture, args.require_certified = str(fixture), False
        driver.table(args)
        result = json.loads((Path(args.workdir) / "table-comparison.json").read_text())
        self.assertEqual(result["counts"]["equal"], 1)


    def test_control_refused_for_another_reason_fails_the_run(self):
        manifest = self.prepare()
        items = json.loads(manifest.read_text())
        items[0]["declared"] = "refused:const-array"
        manifest.write_text(json.dumps(items))
        for number, (status, stage, failed) in enumerate((
            ("refused(ConstantArray { symbol: k })", "admission", False),
            ("refused(InterpretedSort { array: a, sort: s })", "admission", True),
            ("refused(ConstantArray { symbol: k })", "reduction", True),
        )):
            with self.subTest(status=status, stage=stage):
                harness = self.alter_harness(status=status, stage=stage, engine_status="",
                                             evaluated="false")
                args = self.run_args(manifest, harness)
                args.workdir = str(self.root / ("control-%d" % number))
                totals = driver.run(args)
                self.assertEqual(totals["refused"], 0 if failed else 1)
                self.assertEqual(totals["refused, wrong reason"], 1 if failed else 0)
                self.assertEqual(driver.failed_exit(totals), int(failed))
                command = [sys.executable, "-B", str(SPEC.origin), "audit", "--source", args.workdir,
                           "--workdir", str(self.root / ("control-audit-%d" % number))]
                proc = subprocess.run(command, capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, int(failed), proc.stderr)

    def test_peak_resident_set_is_recorded_per_file(self):
        manifest = self.prepare()
        item = json.loads(manifest.read_text())[0]
        stem = driver.hashlib.sha256(item["file"].encode()).hexdigest()[:16]
        harness = self.fake_harness()
        harness.write_text(harness.read_text() +
                           "Path(os.environ['ARRAY_CHAIN_MEMORY']).write_text('4321\\n')\n")
        args = self.run_args(manifest, harness)
        totals = driver.run(args)
        process = json.loads((Path(args.workdir) / (stem + ".process.json")).read_text())
        self.assertEqual(process["peak_kib"], 4321)
        self.assertEqual(totals["peak_kib"], dict(measured=1, max=4321, max_file=item["file"], median=4321))
        # A process killed at the limit writes no peak: nothing is measured, and no stale value is kept.
        harness.write_text(harness.read_text().replace(
            "Path(os.environ['ARRAY_CHAIN_MEMORY'])", "__import__('time').sleep(5) or Path(os.environ['ARRAY_CHAIN_MEMORY'])"))
        args.timeout = 1
        args.workdir = str(self.root / "killed")
        Path(args.workdir).mkdir()
        (Path(args.workdir) / (stem + ".memory")).write_text("77\n")
        totals = driver.run(args)
        self.assertEqual(totals["abnormal"], 1)
        self.assertEqual(totals["peak_kib"], dict(measured=0, max=None, max_file=None, median=None))

if __name__ == "__main__":
    unittest.main()
