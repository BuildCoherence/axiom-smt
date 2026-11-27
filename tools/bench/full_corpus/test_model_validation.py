import base64
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

import model_validation as validation


ORIGINAL = (b"(set-logic QF_UF)\n(declare-const x Bool)\n"
            b"(declare-const unused Bool)\n(assert x)\n(check-sat)\n(exit)\n")
GOOD = (b"sat\n((define-fun x () Bool true)\n"
        b"(define-fun unused () Bool false))\n")
FIXTURES = Path(__file__).resolve().parent.parent / "fixtures" / "stage1-verification"


class ModelValidationTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="axiom-model-validation-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.original = self.root / "original.smt2"
        self.original.write_bytes(ORIGINAL)
        self.model = self.root / "model.rsmt2"

    def dolmen(self, response):
        self.model.write_bytes(response)
        _, actual = validation.toolchain()
        argv = [actual["binary"]["path"], *validation.OFFICIAL_FLAGS, str(self.original)]
        return validation._bounded_checker(argv, 5, validation.CHECKER_RAW_CAP, self.model)

    def state(self, result):
        return validation._checker_state(result, base64.b64decode(result["stdout_base64"]),
                                         base64.b64decode(result["stderr_base64"]))

    def worker_check(self, response):
        self.model.write_bytes(response)
        _, actual = validation.toolchain()
        output = io.StringIO()
        with redirect_stdout(output):
            validation.check(actual["binary"]["path"], str(self.original), str(self.model))
        return json.loads(output.getvalue())

    def fake_dolmen(self, *, version="0.8.1\n", identity=None, directory="bin"):
        package = self.root / "fake-package"
        executable_dir = package / directory
        executable_dir.mkdir(parents=True)
        executable = executable_dir / "dolmen"
        executable.write_text(
            f"#!{sys.executable}\nimport sys\nsys.stdout.write({version!r})\n")
        executable.chmod(0o700)
        identity_path = package / "share" / "axiom-smt-verification" / "dolmen-source.json"
        identity_path.parent.mkdir(parents=True)
        identity_path.write_text(json.dumps(identity or validation.DOLMEN_IDENTITY))
        return executable_dir, executable, identity_path

    def test_exact_declared_name_inventory(self):
        self.assertEqual(validation.declared_symbols(self.original), {b"x", b"unused"})
        self.model.write_bytes(GOOD)
        self.assertEqual(validation.model_definitions(self.model), {b"x", b"unused"})
        self.model.write_bytes(GOOD.replace(b"(define-fun unused () Bool false)", b""))
        self.assertEqual(validation.model_definitions(self.model), {b"x"})
        self.model.write_bytes(GOOD + b"(define-fun extra () Bool true)\n")
        with self.assertRaises(validation.Unsupported):
            validation.model_definitions(self.model)

    def test_quoted_declarations_and_unsupported_scope(self):
        self.original.write_bytes(
            b"(set-logic QF_UF)\n; (declare-const ghost Bool)\n"
            b"(declare-fun |x with space| () Bool)\n(assert |x with space|)\n"
            b"(check-sat)\n(exit)\n")
        self.assertEqual(validation.declared_symbols(self.original), {b"x with space"})
        self.original.write_bytes(ORIGINAL.replace(b"(check-sat)",
                                                   b"(push 1)\n(check-sat)"))
        with self.assertRaises(validation.Unsupported):
            validation.declared_symbols(self.original)

    def test_malformed_model_is_not_accepted(self):
        for response in (b"sat\n", b"sat\n((define-fun x () Bool true)",
                         b"unknown\n", GOOD + b"unsat\n",
                         GOOD.replace(b"(define-fun x", b"(define-fun unused")):
            with self.subTest(response=response):
                self.model.write_bytes(response)
                with self.assertRaises(validation.Unsupported):
                    validation.model_definitions(self.model)

    def test_dolmen_verdicts_and_unused_declaration_gap(self):
        good = self.dolmen(GOOD)
        self.assertEqual(validation._checker_state(good, b"", b"")[0], "valid")
        self.assertEqual(good["exit"], 0)
        self.assertEqual(base64.b64decode(good["stdout_base64"]), b"")
        self.assertEqual(base64.b64decode(good["stderr_base64"]), b"")

        false_model = GOOD.replace(b"x () Bool true", b"x () Bool false")
        false_result = self.dolmen(false_model)
        self.assertEqual(false_result["exit"], 6)
        self.assertEqual(self.state(false_result)[0], "invalid")

        omitted = GOOD.replace(b"(define-fun unused () Bool false)", b"")
        omitted_result = self.dolmen(omitted)
        self.assertEqual(omitted_result["exit"], 0)
        self.model.write_bytes(omitted)
        self.assertNotEqual(validation.model_definitions(self.model),
                            validation.declared_symbols(self.original))

        wrong_type = GOOD.replace(b"unused () Bool false", b"unused () Int 1")
        wrong_result = self.dolmen(wrong_type)
        self.assertNotEqual(wrong_result["exit"], 0)

    def test_pinned_dolmen_fixtures(self):
        self.original.write_bytes((FIXTURES / "total-model.smt2").read_bytes())
        valid = self.dolmen((FIXTURES / "total-model.rsmt2").read_bytes())
        valid_stdout = base64.b64decode(valid["stdout_base64"])
        valid_stderr = base64.b64decode(valid["stderr_base64"])
        self.assertEqual(validation._checker_state(valid, valid_stdout, valid_stderr)[0],
                         "valid")
        invalid = self.dolmen((FIXTURES / "bad-total-model.rsmt2").read_bytes())
        invalid_stdout = base64.b64decode(invalid["stdout_base64"])
        invalid_stderr = base64.b64decode(invalid["stderr_base64"])
        self.assertEqual(validation._checker_state(
            invalid, invalid_stdout, invalid_stderr)[0], "invalid")

    def test_bounded_worker_prechecks_before_dolmen(self):
        positive = self.worker_check(GOOD)
        self.assertEqual(positive["precheck"]["state"], "passed")
        self.assertEqual(positive["dolmen"]["exit"], 0)
        missing = self.worker_check(
            GOOD.replace(b"(define-fun unused () Bool false)", b""))
        self.assertEqual(missing["precheck"]["state"], "unknown")
        self.assertIn("partial model", missing["precheck"]["reason"])
        self.assertEqual(missing["precheck"]["missing"], ["unused"])
        self.assertIsNone(missing["dolmen"])
        extra = self.worker_check(
            GOOD.replace(b"(define-fun unused () Bool false)",
                         b"(define-fun unexpected () Bool false)"))
        self.assertEqual(extra["precheck"]["state"], "unknown")
        self.assertEqual(extra["precheck"]["missing"], ["unused"])
        self.assertEqual(extra["precheck"]["extra"], ["unexpected"])
        self.assertIsNone(extra["dolmen"])
        truncated = self.worker_check(GOOD[:-4])
        self.assertEqual(truncated["precheck"]["state"], "unknown")
        self.assertIsNone(truncated["dolmen"])

    def test_producer_status_distinguishes_invalid_from_unknown(self):
        self.assertEqual(validation._producer_state(b"sat\n", b""), (None, None))
        self.assertEqual(validation._producer_state(b"unsat\n", b"")[0], "invalid")
        self.assertEqual(validation._producer_state(b"unknown\n", b"")[0], "unknown")
        self.assertEqual(validation._producer_state(b"sat\n", b"warning")[0],
                         "harness_failure")

    def test_checker_bounds_and_non_success_exits(self):
        output = validation._bounded_checker(
            [sys.executable, "-c", "print('x' * 4096)"], 5, 32, os.devnull)
        self.assertTrue(output["over_cap"])
        self.assertEqual(validation._checker_state(output, b"", b"")[0], "unknown")
        timeout = validation._bounded_checker(
            [sys.executable, "-c", "import time; time.sleep(3)"], 0.05, 32, os.devnull)
        self.assertTrue(timeout["timeout"])
        self.assertEqual(validation._checker_state(timeout, b"", b"")[0], "unknown")

    def test_official_flags_and_model_on_stdin(self):
        self.assertEqual(validation.OFFICIAL_FLAGS, [
            "--time=1h", "--size=40G", "--strict=false", "--check-model=true",
            "--report-style=minimal", "--warn=-all"])
        seen = self.root / "seen.json"
        fake = self.root / "fake-dolmen"
        fake.write_text(f"#!{sys.executable}\nimport json, sys\n"
                        f"open({str(seen)!r}, 'w').write(json.dumps("
                        "[sys.argv[1:], sys.stdin.read()]))\n")
        fake.chmod(0o700)
        self.model.write_bytes(GOOD)
        with redirect_stdout(io.StringIO()):
            validation.check(str(fake), str(self.original), str(self.model))
        self.assertEqual(json.loads(seen.read_text()),
                         [[*validation.OFFICIAL_FLAGS, str(self.original)], GOOD.decode()])
        bad = self.worker_check(GOOD.replace(b"x () Bool true", b"x () Bool false"))
        self.assertEqual(bad["dolmen"]["exit"], 6)

    def test_warning_only_model_is_valid(self):
        warned = GOOD.replace(b"false))", b"false)\n(define-fun f ((x!0 Bool)) Bool true))")
        result = self.dolmen(warned)
        self.assertEqual(result["exit"], 0)
        self.assertEqual(self.state(result), ("valid", "Dolmen exit 0"))
        self.assertEqual(validation._checker_state(
            {"exit": 0, "signal": None, "timeout": False, "over_cap": False,
             "launch_error": None}, b"", b"Warning: unused parameter\n")[0], "valid")

    def test_bad_model_is_invalid_by_its_final_report_line(self):
        result = self.dolmen(GOOD.replace(b"x () Bool true", b"x () Bool false"))
        self.assertEqual(self.state(result), ("invalid", "Dolmen E:bad-model"))
        failed = {"exit": 5, "signal": None, "timeout": False, "over_cap": False,
                  "launch_error": None}
        self.assertEqual(validation._checker_state(failed, b"", b"note\nE:bad-model\n")[0],
                         "invalid")
        self.assertEqual(validation._checker_state(failed, b"", b"E:bad-model\nE:other\n")[0],
                         "unknown")

    def test_parse_error_is_not_valid(self):
        result = self.dolmen(b"sat\n(garbage\n")
        self.assertEqual(result["exit"], 3)
        self.assertEqual(self.state(result), ("unknown", "model parsing error: E:parsing-error"))
        failed = {"exit": 6, "signal": None, "timeout": False, "over_cap": False,
                  "launch_error": None}
        self.assertEqual(validation._checker_state(failed, b"", b"E:unbound-id\n"),
                         ("unknown", "model parsing error: E:unbound-id"))
        self.assertEqual(validation._checker_state(failed, b"", b""),
                         ("unknown", "model parsing error: exit 6 without a report"))

    def test_validator_timeout_is_not_valid(self):
        timed_out = {"exit": 2, "signal": None, "timeout": False, "over_cap": False,
                     "launch_error": None}
        self.assertEqual(validation._checker_state(timed_out, b"", b"E:bad-model\n"),
                         ("unknown", "validator timeout"))

    def test_validation_only_model_request_preserves_original(self):
        producer = self.root / "candidate"
        producer.write_text(
            f"#!{sys.executable}\nimport sys\n"
            "data = sys.stdin.buffer.read()\n"
            "assert data.startswith(b'(set-option :produce-models true)\\n')\n"
            "assert data.count(b'(get-model)') == 1\n"
            "assert data.endswith(b'(get-model)\\n(exit)\\n')\n"
            f"sys.stdout.buffer.write({GOOD!r})\n")
        producer.chmod(0o700)
        output = self.root / "response.rsmt2"
        validation.produce(self.original, producer, output, len(ORIGINAL),
                           validation.digest(self.original))
        self.assertEqual(output.read_bytes(), GOOD)
        self.assertEqual(self.original.read_bytes(), ORIGINAL)

    def test_changed_original_or_unavailable_checker_cannot_validate(self):
        expected = validation.digest(self.original)
        self.original.write_bytes(ORIGINAL.replace(b"(assert x)", b"(assert y)"))
        with self.assertRaises(ValueError):
            validation.pin(self.original, len(ORIGINAL), expected)
        missing = self.root / "missing-toolchain.json"
        with mock.patch.object(validation, "TOOLCHAIN", missing):
            with self.assertRaisesRegex(ValueError, str(missing)):
                validation.toolchain()

    def test_toolchain_records_resolved_binary_identities(self):
        manifest, actual = validation.toolchain()
        self.assertEqual(manifest, validation.EXPECTED_TOOLCHAIN)
        self.assertEqual(Path(actual["binary"]["path"]).name, "dolmen")
        self.assertRegex(actual["binary"]["sha256"], r"^[0-9a-f]{64}$")
        self.assertRegex(actual["source_identity"]["sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual(actual["version_stdout"], "0.8.1\n")

    def test_wrong_source_identity_fails_with_path_only_diagnostic(self):
        identity = json.loads(json.dumps(validation.DOLMEN_IDENTITY))
        identity["source"]["revision"] = "0" * 40
        executable_dir, _, identity_path = self.fake_dolmen(identity=identity)
        with mock.patch.dict("os.environ", {"PATH": str(executable_dir)}):
            with self.assertRaisesRegex(ValueError, str(identity_path)) as raised:
                validation.toolchain()
        self.assertNotIn("0" * 40, str(raised.exception))

    def test_wrong_version_fails_with_path_only_diagnostic(self):
        executable_dir, executable, _ = self.fake_dolmen(version="9.9.9\n")
        with mock.patch.dict("os.environ", {"PATH": str(executable_dir)}):
            with self.assertRaisesRegex(ValueError, str(executable)) as raised:
                validation.toolchain()
        self.assertNotIn("9.9.9", str(raised.exception))

    def test_wrong_executable_path_fails_with_path_only_diagnostic(self):
        executable_dir, executable, _ = self.fake_dolmen(directory="wrong")
        with mock.patch.dict("os.environ", {"PATH": str(executable_dir)}):
            with self.assertRaisesRegex(ValueError, str(executable)):
                validation.toolchain()

    def test_missing_executable_fails_without_silent_skip(self):
        with mock.patch.dict("os.environ", {"PATH": ""}):
            with self.assertRaisesRegex(ValueError, r"Dolmen executable unavailable: dolmen"):
                validation.toolchain()

    def test_unclean_owned_scope_cannot_validate(self):
        record = {"cleanup": {"state": {"populated": True, "pids": [123]},
                              "failed": False},
                  "failure_category": None, "worker_error": None, "tree_error": None}
        audit = {"valid": True, "failures": []}
        with mock.patch.object(validation.supervision, "audit", return_value=audit):
            with self.assertRaises(RuntimeError):
                validation._clean(self.root, "checker", record, "fixture")


if __name__ == "__main__":
    unittest.main()
