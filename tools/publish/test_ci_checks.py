from contextlib import nullcontext
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import ci_checks
import test_verification as verification_fixtures
import verification

PUBLIC_ROOT = ci_checks.ROOT


CARGO_PROBE = r'''
import json, os, pathlib, sys
args = sys.argv[1:]
log = pathlib.Path(os.environ['AXIOM_CARGO_PROBE_LOG'])
with log.open('a') as output:
    output.write(json.dumps({'args': args, 'cwd': os.getcwd(), 'env': {
        name: os.environ.get(name) for name in ('RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS',
        'CARGO_TARGET_DIR', 'CARGO_BUILD_JOBS', 'CARGO_PROFILE_TEST_DEBUG',
        'CARGO_PROFILE_TEST_LTO', 'CARGO_PROFILE_TEST_OPT_LEVEL', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER')}}) + '\n')
count = len(log.read_text().splitlines())
if count == int(os.environ.get('AXIOM_CARGO_PROBE_FAIL_AT', '0')):
    raise SystemExit(37)

def suite(binary, name, kind, cases):
    return {'binary-id': binary, 'binary-name': name, 'kind': kind, 'status': 'listed',
            'testcases': {case: {'ignored': ignored, 'filter-match':
                {'status': 'mismatch', 'reason': 'ignored'} if ignored else {'status': 'matches'}}
                for case, ignored in cases}}

def listing(role):
    if role == 'other':
        suites = {'axiom-smt::bin/axiom-sat': suite('axiom-smt::bin/axiom-sat', 'axiom-sat', 'bin', []),
                  'axiom-smt::bin/axiom-smt': suite('axiom-smt::bin/axiom-smt', 'axiom-smt', 'bin',
                                                 [('cli-' + str(i), False) for i in range(4)]),
                  'axiom-smt::integration': suite('axiom-smt::integration', 'integration', 'test',
                                                 [('integration-' + str(i), False) for i in range(4)])}
    else:
        suites = {'axiom-smt': suite('axiom-smt', 'axiom_smt', 'lib',
                  [(part + '-test-' + str(i), False) for part in (('a', 'c') if role == 'a' else ('b',))
                   for i in range(4)] + [(part + '-optional', True)
                   for part in (('a', 'c') if role == 'a' else ('b',))])}
    return {'rust-suites': suites, 'test-count': sum(len(s['testcases']) for s in suites.values())}

if args[:2] == ['nextest', 'archive']:
    role = pathlib.Path(args[args.index('--archive-file') + 1]).name.split('.')[0]
    flags = os.environ.get('CARGO_ENCODED_RUSTFLAGS', '')
    if flags: raise SystemExit(38)
    if role != 'other' and not os.environ.get('RUSTC_WRAPPER'): raise SystemExit(38)
    pathlib.Path(args[args.index('--archive-file') + 1]).write_text(role)
elif args[:2] == ['nextest', 'list'] and '--archive-file' not in args:
    print(json.dumps({'rust-suites': {'axiom-smt': {'testcases': json.loads(os.environ['AXIOM_CARGO_PROBE_WEEKLY'])}}}))
elif args[:2] == ['nextest', 'list']:
    role = pathlib.Path(args[args.index('--archive-file') + 1]).read_text()
    print(json.dumps(listing(role)))
elif args[:2] == ['nextest', 'run'] and '--archive-file' in args:
    import tomllib
    from xml.etree.ElementTree import Element, SubElement, tostring
    role = pathlib.Path(args[args.index('--archive-file') + 1]).read_text()
    index = int(args[args.index('--partition') + 1].split(':')[1].split('/')[0])
    config = pathlib.Path(args[args.index('--tool-config-file') + 1].split(':', 1)[1])
    store = pathlib.Path(tomllib.loads(config.read_text())['store']['dir'])
    junit = store / 'gate/junit.xml'
    junit.parent.mkdir(parents=True)
    xml = Element('testsuites')
    for binary, suite in listing(role)['rust-suites'].items():
        names = sorted(name for name, case in suite['testcases'].items() if not case['ignored'])
        for name in names[index - 1::4]:
            SubElement(xml, 'testcase', classname=binary, name=name)
    if os.environ.get('AXIOM_CARGO_PROBE_NO_JUNIT') != role:
        junit.write_bytes(tostring(xml))
    if os.environ.get('AXIOM_CARGO_PROBE_RUN_FAIL') == role:
        raise SystemExit(39)
'''


class AggregateTests(unittest.TestCase):
    def setUp(self):
        environment = {name: value for name, value in os.environ.items()
                       if not name.startswith("GITHUB_") and name != "GH_TOKEN"}
        clean = patch.dict(os.environ, environment, clear=True)
        clean.start()
        self.addCleanup(clean.stop)

    def test_every_nonsuccess_is_red_at_cli(self):
        for outcome in ("failure", "cancelled", "skipped", "unknown"):
            with self.subTest(outcome=outcome):
                env = dict(os.environ, NEEDS_JSON=json.dumps({"plant": {"result": outcome}}))
                result = subprocess.run([sys.executable, str(Path(ci_checks.__file__)), "aggregate"],
                                        env=env, capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
        ci_checks.aggregate({"first": {"result": "success"}, "second": {"result": "success"}})
        for missing in ({}, {"plant": {}}, []):
            with self.assertRaises(ValueError):
                ci_checks.aggregate(missing)

    def test_fork_only_selects_generic_scan(self):
        with tempfile.TemporaryDirectory() as temporary:
            event = Path(temporary) / "event.json"
            for fork in (False, True):
                event.write_text(json.dumps({"pull_request": {
                    "head": {"repo": {"full_name": "external/project" if fork else "owner/project"}},
                    "base": {"repo": {"full_name": "owner/project"}}}}))
                with patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request", GITHUB_EVENT_PATH=str(event)), \
                        patch.object(ci_checks.sys, "argv", ["ci_checks.py", "scan"]), \
                        patch.object(ci_checks.subprocess, "run") as run:
                    ci_checks.main()
                    self.assertEqual("--generic-only" in run.call_args.args[0], fork)

    def test_scan_library_uses_explicit_fork_despite_ambient_event(self):
        with patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request", GITHUB_EVENT_PATH="missing-event.json"):
            for fork in (False, True):
                with self.subTest(fork=fork), patch.object(ci_checks.subprocess, "run") as run:
                    ci_checks.scan(fork=fork)
                    self.assertEqual("--generic-only" in run.call_args.args[0], fork)
            with patch.object(ci_checks.subprocess, "run") as run:
                ci_checks.scan()
                self.assertNotIn("--generic-only", run.call_args.args[0])

    def test_scan_cli_refuses_missing_or_malformed_pull_request_payload(self):
        with tempfile.TemporaryDirectory() as temporary:
            event = Path(temporary) / "event.json"
            cases = ((None, KeyError), ("{", json.JSONDecodeError), ("{}", KeyError),
                     ('{"pull_request":{"head":null}}', TypeError))
            for payload, error in cases:
                with self.subTest(payload=payload):
                    environment = {"GITHUB_EVENT_NAME": "pull_request"}
                    if payload is not None:
                        event.write_text(payload)
                        environment["GITHUB_EVENT_PATH"] = str(event)
                    with patch.dict(os.environ, environment), \
                            patch.object(ci_checks.sys, "argv", ["ci_checks.py", "scan"]), \
                            patch.object(ci_checks.subprocess, "run") as run, self.assertRaises(error):
                        ci_checks.main()
                    run.assert_not_called()

    def test_tiered_aggregate_forwards_cli_branch_to_policy(self):
        fixture = verification_fixtures
        repo = Path("synthetic-repository")
        with patch.object(verification.source_tree, "from_commit", return_value=fixture.SOLVER), \
                patch.object(verification, "proof_inputs", return_value=fixture.INPUTS), \
                patch.object(verification, "ancestor", return_value=True), \
                patch.object(verification, "utc_now", return_value=fixture.NOW), \
                patch.object(ci_checks, "ROOT", repo), \
                patch.object(ci_checks.sys, "argv", ["ci_checks.py", "aggregate", "--tiered"]):
            for mode, branch in (("reuse", "relay/13"), ("reuse", "relay/full-13"), ("reuse", None),
                                 ("full", "relay/full-13")):
                decision = verification.decide(repo, fixture.TIP, fixture.snapshot(fixture.entry()),
                                               event="schedule" if mode == "full" else "push", now=fixture.NOW)
                needs = {name: {"result": "skipped" if mode == "reuse" and name in verification.HEAVY_FAMILIES else "success"}
                         for name in verification.FAST_FAMILIES | verification.HEAVY_FAMILIES}
                needs["decision"]["outputs"] = {"decision": json.dumps(decision)}
                environment = {"GITHUB_SHA": fixture.TIP, "NEEDS_JSON": json.dumps(needs)}
                if branch is not None:
                    environment["GITHUB_REF_NAME"] = branch
                with self.subTest(mode=mode, branch=branch), patch.dict(os.environ, environment), \
                        patch("sys.stdout", new=io.StringIO()) as output:
                    if mode == "reuse" and branch == "relay/full-13":
                        with self.assertRaisesRegex(verification.VerificationError, "full relay ref lost its full decision"):
                            ci_checks.main()
                    else:
                        ci_checks.main()
                        self.assertEqual(output.getvalue().strip(), "reused from " + fixture.BASE if mode == "reuse"
                                         else "full verification passed")


class SmokeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="ci-smoke-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.binary = self.root / "target/debug/axiom-smt"
        self.binary.parent.mkdir(parents=True)
        self.receipt = self.root / "smoke.json"
        self.environment = patch.dict(os.environ, CARGO_TARGET_DIR="target")
        self.environment.start()
        self.addCleanup(self.environment.stop)

    def binary_script(self, body):
        self.binary.write_text("#!" + sys.executable + "\n" + body)
        self.binary.chmod(0o755)

    def test_debug_build_and_both_expected_answers_produce_receipt(self):
        self.binary_script("import sys\nprint('unsat' if '(distinct' in sys.stdin.read() else 'sat')\n")
        with patch.object(ci_checks, "ROOT", self.root), patch.object(ci_checks, "run") as build:
            ci_checks.smoke(self.receipt)
        command = build.call_args.args[0]
        self.assertEqual(command[command.index("--package") + 1], "axiom-smt")
        self.assertNotIn("--release", command)
        record = json.loads(self.receipt.read_text())
        self.assertEqual([r["observed"] for r in record["results"]], ["sat", "unsat"])
        self.assertEqual(record["profile"], "dev")

    def test_contradiction_unknown_and_process_failure_never_produce_receipt(self):
        for body in ("print('sat')\n", "print('unknown')\n", "raise SystemExit(7)\n"):
            with self.subTest(body=body):
                self.binary_script(body)
                with patch.object(ci_checks, "ROOT", self.root), patch.object(ci_checks, "run"), \
                        self.assertRaises(ValueError):
                    ci_checks.smoke(self.receipt)
                self.assertFalse(self.receipt.exists())

    def test_failed_build_does_not_execute_existing_binary(self):
        marker = self.root / "executed"
        self.binary_script("from pathlib import Path\nPath(" + repr(str(marker)) + ").write_text('bad')\n")
        with patch.object(ci_checks, "ROOT", self.root), \
                patch.object(ci_checks, "run", side_effect=subprocess.CalledProcessError(17, ["cargo"])), \
                self.assertRaises(subprocess.CalledProcessError):
            ci_checks.smoke(self.receipt)
        self.assertFalse(marker.exists())
        self.assertFalse(self.receipt.exists())

    def test_old_receipt_is_preserved_and_never_presented_as_a_new_smoke(self):
        self.receipt.write_text("old evidence")
        with patch.object(ci_checks, "run") as build, self.assertRaises(ValueError):
            ci_checks.smoke(self.receipt)
        build.assert_not_called()
        self.assertEqual(self.receipt.read_text(), "old evidence")


class ArchiveBoundaryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.checkout = self.root / "checkout"
        publish = self.checkout / "tools/publish"
        publish.mkdir(parents=True)
        for name in ("ci_checks.py", "ci_test_source.py"):
            shutil.copy2(PUBLIC_ROOT / "tools/publish" / name, publish / name)
        self.command = publish / "ci_checks.py"
        package = self.checkout / "crates/axiom-smt"
        (package / "src").mkdir(parents=True)
        (self.checkout / ".cargo").mkdir()
        (self.checkout / "tools/bench").mkdir(parents=True)
        (self.checkout / "Cargo.toml").write_text('[workspace]\nmembers=["crates/axiom-smt","crates/native-consumer"]\nresolver="2"\n')
        native = self.checkout / "crates/native-consumer"
        (native / "src").mkdir(parents=True)
        (native / "Cargo.toml").write_text('[package]\nname="axiom-native-consumer"\nversion="0.1.0"\nedition="2021"\n')
        (native / "src/lib.rs").write_text('compile_error!("solver jobs must not build this package");\n')
        (package / "Cargo.toml").write_text('[package]\nname="axiom-smt"\nversion="0.1.0"\nedition="2021"\n')
        (self.checkout / "Cargo.lock").write_text('version=4\n[[package]]\nname="axiom-native-consumer"\nversion="0.1.0"\n[[package]]\nname="axiom-smt"\nversion="0.1.0"\n')
        (self.checkout / ".cargo/config.toml").write_text('[build]\nrustc-wrapper="tools/bench/rustc_repro.py"\n[env]\nAXIOM_SMT_WORKSPACE_ROOT={value=".",relative=true}\n')
        (package / "src/lib.rs").write_text('#[cfg(test)] mod a;\n#[cfg(test)] mod b;\n#[cfg(test)] mod c;\n')
        for role in ("a", "b", "c"):
            (package / "src" / (role + ".rs")).write_text('#[test] fn case() {}\n')
        for name in ("rustc_repro.py", "nextest_gate.py"):
            shutil.copy2(PUBLIC_ROOT / "tools/bench" / name, self.checkout / "tools/bench" / name)
        root_patch = patch.object(ci_checks, "ROOT", self.checkout)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        self.log = self.root / "calls.jsonl"
        cargo = self.root / "cargo"
        cargo.write_text("#!" + sys.executable + "\n" + CARGO_PROBE)
        cargo.chmod(0o755)
        self.env = dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ["PATH"],
                        AXIOM_CARGO_PROBE_LOG=str(self.log), CARGO_TARGET_DIR=str(self.root / "target"),
                        CARGO_BUILD_JOBS="1", CARGO_PROFILE_TEST_DEBUG="0", CARGO_PROFILE_TEST_LTO="off",
                        CARGO_PROFILE_TEST_OPT_LEVEL="1")
        for name in ci_checks.ci_test_source.AMBIENT_COMPILER:
            self.env.pop(name, None)

    def cli(self, *args, **env):
        return subprocess.run([sys.executable, str(self.command), *map(str, args)],
                              env=dict(self.env, **env), capture_output=True, text=True)

    def assert_ok(self, completed):
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)

    def calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()] if self.log.exists() else []

    def build(self, feature="plain", directory=None):
        directory = directory or self.root / ("archive-" + feature)
        self.assert_ok(self.cli("archive", feature, "--out", directory))
        return directory

    def inventory(self, archive, directory):
        directory.mkdir(parents=True)
        shutil.copy2(archive / "manifest.json", directory / "manifest.json")
        shutil.copytree(archive / "listings", directory / "listings")
        return directory

    def results(self, archive, feature="plain", parent=None):
        parent = parent or self.root / "results"
        result = []
        for index in range(1, 5):
            directory = parent / f"shard-{feature}-{index}"
            self.assert_ok(self.cli("shard", feature, "--archive", archive, "--index", index, "--out", directory))
            result.append(directory)
        return result

    def reseal(self, inventory):
        manifest = json.loads((inventory / "manifest.json").read_text())
        for part in manifest["parts"]:
            part["listing_sha256"] = ci_checks.digest(inventory / part["listing"])
        ci_checks.atomic_json(inventory / "manifest.json", manifest)
        return ci_checks.digest(inventory / "manifest.json")

    def seal_results(self, results, identity=None):
        for directory in results:
            receipt = json.loads((directory / "complete.json").read_text())
            if identity:
                receipt["inventory_sha256"] = identity
            for part in receipt["parts"]:
                part["junit_sha256"] = ci_checks.digest(directory / part["junit"])
            ci_checks.atomic_json(directory / "complete.json", receipt)

    def test_fetch_uses_one_shared_locked_workspace_graph_and_preserves_failure(self):
        self.assert_ok(self.cli("fetch"))
        self.assertEqual([row["args"] for row in self.calls()], [
            ["fetch", "--locked"]])
        self.assertEqual(self.calls()[0]["cwd"], str(self.checkout))
        self.log.unlink()
        self.assertNotEqual(self.cli("fetch", AXIOM_CARGO_PROBE_FAIL_AT="1").returncode, 0)
        self.assertEqual(len(self.calls()), 1)

    def test_archive_keeps_every_target_kind_in_its_own_clean_target_directory(self):
        self.build("certify")
        calls = self.calls()
        builds = [row for row in calls if row["args"][:2] == ["nextest", "archive"]]
        selected = [[item for item in row["args"] if item in ("--lib", "--bins", "--test", "*")] for row in builds]
        self.assertEqual(sorted(selected), [["--bins", "--test", "*"], ["--lib"], ["--lib"]])
        self.assertEqual([row["args"][0] for row in calls if "--doc" in row["args"]], ["test"])
        self.assertTrue(all(row["env"]["CARGO_ENCODED_RUSTFLAGS"] is None for row in calls))
        targets = {row["env"]["CARGO_TARGET_DIR"] for row in builds}
        self.assertEqual(len(targets), 3)
        self.assertFalse(any(Path(target).exists() for target in targets))

    def test_fault_lane_refuses_empty_selections_and_stops_at_each_failure(self):
        self.assert_ok(self.cli("faults"))
        self.assertEqual(len(self.calls()), 4)
        for failed in range(1, 5):
            with self.subTest(failed=failed):
                self.log.unlink()
                self.assertNotEqual(self.cli("faults", AXIOM_CARGO_PROBE_FAIL_AT=str(failed)).returncode, 0)
                calls = self.calls()
                self.assertEqual(len(calls), failed)
                self.assertTrue(all(row["args"][row["args"].index("--no-tests") + 1] == "fail" for row in calls))

    def test_weekly_lane_refuses_any_group_without_a_matching_test(self):
        cases = {"two-worker engine": ("engine::worker::case", False),
                 "two-worker encoding": ("engine::encode::worker_check::case", False),
                 "two-worker sessions": ("session::tests::two_worker_case", False),
                 "long checks": ("model::tests::weekly_case", True)}
        for missing in (None, *cases):
            with self.subTest(missing=missing):
                self.log.unlink(missing_ok=True)
                listed = {name: {"ignored": ignored} for group, (name, ignored) in cases.items() if group != missing}
                environment = dict(self.env, AXIOM_CARGO_PROBE_WEEKLY=json.dumps(listed))
                with patch.dict(os.environ, environment, clear=True):
                    if missing is None:
                        ci_checks.weekly_library()
                    else:
                        with self.assertRaisesRegex(ValueError, "no weekly test matches: " + missing + "$"):
                            ci_checks.weekly_library()
                runs = [row for row in self.calls() if row["args"][:2] == ["nextest", "run"]]
                self.assertEqual(len(runs), len(listed) * len(ci_checks.ci_test_source.ROLES))

    def test_archive_build_list_doc_failures_never_publish_manifest(self):
        for failed in range(1, 8):
            with self.subTest(failed=failed):
                self.log.unlink(missing_ok=True)
                archive = self.root / f"failed-{failed}"
                completed = self.cli("archive", "plain", "--out", archive, AXIOM_CARGO_PROBE_FAIL_AT=str(failed))
                self.assertNotEqual(completed.returncode, 0)
                self.assertEqual(len(self.calls()), failed)
                self.assertFalse((archive / "manifest.json").exists())
                self.assertFalse(ci_checks.other_directory("plain").exists())
                self.assertTrue(all(not Path(row["env"]["CARGO_TARGET_DIR"]).exists() for row in self.calls()))

    def test_archive_listing_ownership_refuses_foreign_outputs_and_cleans_after_failure(self):
        parent = self.root / "listing-parent"
        parent.mkdir()
        extraction = parent / "listing-extract"
        foreign = self.root / "foreign-listing"
        foreign.mkdir()
        artifacts = self.root / "listing-artifacts"
        (artifacts / "archives").mkdir(parents=True)
        (artifacts / "listings").mkdir()
        environment = dict(self.env, CARGO_TARGET_DIR=str(parent / "target"))
        for kind in ("stale", "symlink", "concurrent"):
            with self.subTest(kind=kind):
                self.log.unlink(missing_ok=True)
                if kind == "stale":
                    extraction.mkdir()
                elif kind == "symlink":
                    extraction.symlink_to(foreign, target_is_directory=True)
                claim = ci_checks.owned_directory(extraction) if kind == "concurrent" else nullcontext()
                with claim:
                    sentinel = (foreign if kind == "symlink" else extraction) / "sentinel"
                    sentinel.write_text("keep")
                    with self.assertRaises((FileExistsError, ValueError)):
                        ci_checks.archive_part("plain", "other", artifacts, environment,
                                              self.checkout, ["--bins", "--test", "*"])
                    self.assertEqual(sentinel.read_text(), "keep")
                    self.assertEqual(len(self.calls()), 1)
                if extraction.is_symlink():
                    extraction.unlink()
                elif extraction.exists():
                    shutil.rmtree(extraction)
        self.log.unlink()
        with self.assertRaises(subprocess.CalledProcessError):
            ci_checks.archive_part("plain", "other", artifacts,
                dict(environment, AXIOM_CARGO_PROBE_FAIL_AT="2"), self.checkout,
                ["--bins", "--test", "*"])
        self.assertEqual(len(self.calls()), 2)
        self.assertFalse(extraction.exists())
        self.assertTrue((artifacts / "archives/other.tar.zst").is_file())

    def test_ambient_flags_and_stale_outputs_fail_before_cargo(self):
        for flag in ci_checks.ci_test_source.AMBIENT_COMPILER:
            completed = self.cli("archive", "plain", "--out", self.root / flag, **{flag: "--cfg=plant"})
            self.assertNotEqual(completed.returncode, 0)
        self.assertEqual(self.calls(), [])
        archive = self.build()
        count = len(self.calls())
        self.assertNotEqual(self.cli("archive", "plain", "--out", archive).returncode, 0)
        self.assertEqual(len(self.calls()), count)

    def test_other_target_ownership_refuses_stale_concurrent_and_symlink_outputs(self):
        directory = ci_checks.other_directory("plain")
        with ci_checks.owned_directory(directory):
            sentinel = directory / "sentinel"
            sentinel.write_text("keep")
            with self.assertRaises(FileExistsError):
                with ci_checks.owned_directory(directory):
                    self.fail("concurrent claim succeeded")
            self.assertEqual(sentinel.read_text(), "keep")
        self.assertFalse(directory.exists())
        foreign = self.root / "foreign"
        foreign.mkdir()
        (foreign / "sentinel").write_text("keep")
        directory.symlink_to(foreign, target_is_directory=True)
        with self.assertRaises(ValueError):
            with ci_checks.owned_directory(directory):
                self.fail("symlink claim succeeded")
        self.assertEqual((foreign / "sentinel").read_text(), "keep")

    def test_real_archives_restore_embedded_binary_paths_without_producer_targets(self):
        package = self.checkout / "crates/axiom-smt"
        (package / "Cargo.toml").write_text((package / "Cargo.toml").read_text() +
            '\n[[bin]]\nname="axiom-sat"\npath="src/sat.rs"\n')
        (package / "src/main.rs").write_text('fn main() { println!("ok"); }\n')
        (package / "src/sat.rs").write_text('fn main() {}\n')
        for role in ("a", "b", "c"):
            (package / "src" / (role + ".rs")).write_text("".join(
                f"#[test] fn case_{index}() {{ assert_eq!(2 + 2, 4); }}\n" for index in range(4)))
        (package / "tests").mkdir()
        integration = 'const BIN: &str = env!("CARGO_BIN_EXE_axiom-smt");\n'
        integration += 'fn check() { let out = std::process::Command::new(BIN).output().unwrap(); assert!(out.status.success()); assert_eq!(out.stdout, b"ok\\n"); }\n'
        integration += "".join(f"#[test] fn cli_{index}() {{ check(); }}\n" for index in range(4))
        (package / "tests/cli.rs").write_text(integration)
        (self.checkout / ".config").mkdir()
        (self.checkout / ".config/nextest.toml").write_text(
            '[profile.gate]\ntest-threads=2\n[profile.gate.junit]\npath="junit.xml"\n')
        with (package / "src/lib.rs").open("a") as output:
            output.write('\n/// ```\n/// assert_eq!(axiom_smt::documented(), 42);\n/// ```\npub fn documented() -> u32 { 42 }\n')
        trace = self.root / "rustc.jsonl"
        wrapper = self.checkout / "trace.py"
        wrapper.write_text("#!" + sys.executable + "\n" +
            "import json, os, sys\nfrom pathlib import Path\n" +
            "with Path(os.environ['AXIOM_TEST_RUSTC_TRACE']).open('a') as output:\n" +
            "    output.write(json.dumps(sys.argv[2:]) + '\\n')\n" +
            "os.execv(sys.executable, [sys.executable, str(Path(__file__).parent / " +
            "'tools/bench/rustc_repro.py'), *sys.argv[1:]])\n")
        wrapper.chmod(0o755)
        (self.checkout / ".cargo/config.toml").write_text('[build]\nrustc-wrapper=' + json.dumps(str(wrapper)) +
            '\n[env]\nAXIOM_SMT_WORKSPACE_ROOT={value=".",relative=true}\n')
        def library_compiles():
            calls = [json.loads(line) for line in trace.read_text().splitlines()]
            return sum('--crate-name' in args and args[args.index('--crate-name') + 1] == 'axiom_smt'
                       and '--test' not in args and '--crate-type' in args
                       and args[args.index('--crate-type') + 1] == 'lib' for args in calls)
        observed = []
        payloads = {}
        modes = {}
        original_run = ci_checks.run
        def observe_doc(command, **kwargs):
            if command[:3] == ["cargo", "nextest", "list"]:
                original_run(command, **kwargs)
                extraction = Path(command[command.index("--extract-to") + 1])
                members = {path.relative_to(extraction): path.read_bytes()
                           for path in extraction.rglob("*") if path.is_file() and not path.is_symlink()}
                listing = ci_checks.read_json(Path(kwargs["stdout"].name))
                for suite in listing["rust-suites"].values():
                    self.assertIn(Path(suite["binary-path"]).relative_to(extraction), members)
                name = Path(command[command.index("--archive-file") + 1]).name
                payloads[name] = members
                modes[name] = {path: (extraction / path).stat().st_mode & 0o777 for path in members}
                return
            if command[:2] != ["cargo", "test"] or "--doc" not in command:
                return original_run(command, **kwargs)
            before = library_compiles()
            frozen = {path: ci_checks.digest(path) for path in archive.rglob("*") if path.is_file()}
            reused = subprocess.run(command, cwd=package, **kwargs, capture_output=True, text=True)
            self.assert_ok(reused)
            self.assertIn("1 passed", reused.stdout)
            observed.extend([before, library_compiles() - before])
            self.assertEqual({path: ci_checks.digest(path) for path in frozen}, frozen)
            baseline = subprocess.run(command, cwd=package,
                env=dict(kwargs["env"], CARGO_TARGET_DIR=str(self.root / "fresh-doc-target")),
                capture_output=True, text=True)
            self.assert_ok(baseline)
            self.assertIn("1 passed", baseline.stdout)
            observed.append(library_compiles() - before)
        environment = dict(self.env, PATH=os.environ["PATH"], CARGO_TARGET_DIR=str(self.root / "real-target"),
                           AXIOM_TEST_RUSTC_TRACE=str(trace))
        for name in ci_checks.ci_test_source.AMBIENT_COMPILER:
            environment.pop(name, None)
        archive = self.root / "real-archive"
        with patch.dict(os.environ, environment, clear=True):
            snapshots = []
            for attempt in range(2):
                with patch.object(ci_checks, "run", side_effect=observe_doc):
                    ci_checks.archive("plain", archive)
                self.assertEqual(observed, [1, 0, 1])
                ci_checks.feature_inventory(archive, "plain", archives=True)
                snapshots.append({"payloads": dict(payloads), "modes": dict(modes), "listings": {
                    path.name: path.read_bytes() for path in (archive / "listings").glob("*.json")}})
                if attempt == 0:
                    shutil.rmtree(archive)
                    shutil.rmtree(self.root / "fresh-doc-target")
                    trace.unlink()
                    observed.clear()
                    payloads.clear()
                    modes.clear()
            self.assertEqual(snapshots[0]["listings"].keys(), snapshots[1]["listings"].keys())
            for name, data in snapshots[0]["listings"].items():
                self.assertTrue(data == snapshots[1]["listings"][name], "raw listing differs: " + name)
            self.assertEqual(snapshots[0]["modes"], snapshots[1]["modes"])
            first, second = snapshots[0]["payloads"], snapshots[1]["payloads"]
            self.assertEqual(first.keys(), second.keys())
            for role, members in first.items():
                self.assertEqual(members.keys(), second[role].keys())
                for path, data in members.items():
                    other = second[role][path]
                    self.assertTrue(data == other, "raw member differs: " + role + "/" + str(path))
                    self.assertEqual(hashlib.sha256(data).hexdigest(), hashlib.sha256(other).hexdigest())
            self.assertFalse(ci_checks.other_directory("plain").exists())
            for role in (*ci_checks.ci_test_source.ROLES, "doc"):
                self.assertFalse((Path(environment["CARGO_TARGET_DIR"]) / "ci-parts/plain" / role).exists())
            failure = subprocess.run(["cargo", "nextest", "run", "--archive-file",
                str(archive / "archives/other.tar.zst"), "--workspace-remap", str(self.checkout)],
                cwd=self.checkout, env=environment, capture_output=True, text=True)
            self.assertNotEqual(failure.returncode, 0)
            self.assertIn("No such file or directory", failure.stdout + failure.stderr)
            results = []
            for index in ci_checks.SHARDS:
                result = self.root / ("real-shard-" + str(index))
                ci_checks.shard("plain", archive, index, result)
                self.assertFalse(ci_checks.other_directory("plain").exists())
                results.append(result)
            inventory = self.inventory(archive, self.root / "real-inventory")
            ci_checks.account("plain", inventory, results)

    def test_complete_cli_shards_and_account_use_every_part(self):
        archive = self.build()
        results = self.results(archive)
        inventory = self.inventory(archive, self.root / "inventory")
        completed = self.cli("account", "plain", inventory, *results)
        self.assert_ok(completed)
        self.assertIn('"passed": 20', completed.stdout)
        self.assertIn('"ignored": 3', completed.stdout)
        runs = [row for row in self.calls() if row["args"][:2] == ["nextest", "run"]]
        self.assertEqual(len(runs), 12)
        for index in range(1, 5):
            for row in runs[(index - 1) * 3:index * 3]:
                args = row["args"]
                self.assertEqual(args[args.index("--partition") + 1], f"slice:{index}/4")
                self.assertEqual(args[args.index("--test-threads") + 1], "2")
                self.assertEqual(args[args.index("--profile") + 1], "gate")
                if Path(args[args.index("--archive-file") + 1]).name == "other.tar.zst":
                    self.assertEqual(args[args.index("--extract-to") + 1], str(ci_checks.other_directory("plain")))
                    self.assertNotIn("--extract-overwrite", args)
                else:
                    self.assertNotIn("--extract-to", args)
        self.assertFalse(ci_checks.other_directory("plain").exists())

    def test_nonzero_and_missing_junit_never_complete_even_with_other_valid_results(self):
        archive = self.build()
        for variable in ("AXIOM_CARGO_PROBE_RUN_FAIL", "AXIOM_CARGO_PROBE_NO_JUNIT"):
            for role in ci_checks.PARTS:
                directory = self.root / (variable + role)
                completed = self.cli("shard", "plain", "--archive", archive, "--index", 1,
                                     "--out", directory, **{variable: role})
                self.assertNotEqual(completed.returncode, 0)
                self.assertFalse((directory / "complete.json").exists())
                if variable.endswith("RUN_FAIL"):
                    self.assertTrue((directory / "parts" / role / "junit.xml").exists())

    def test_logical_timeout_budget_is_shared_across_parts(self):
        archive = self.build()
        output = self.root / "timeout-shard"
        with patch.dict(os.environ, self.env, clear=True):
            with patch.object(ci_checks.time, "monotonic", side_effect=[0, 0, 1800]):
                with self.assertRaisesRegex(ValueError, "logical shard exceeded"):
                    ci_checks.shard("plain", archive, 1, output)
        self.assertTrue((output / "parts/a/junit.xml").exists())
        self.assertFalse((output / "complete.json").exists())
        runs = [row for row in self.calls() if row["args"][:2] == ["nextest", "run"]]
        self.assertEqual(len(runs), 1)
        self.log.unlink()
        output = self.root / "preflight-timeout-shard"
        elapsed = [0]
        validate = ci_checks.feature_inventory

        def slow_preflight(*args, **kwargs):
            inventory = validate(*args, **kwargs)
            elapsed[0] = 1800
            return inventory

        with patch.dict(os.environ, self.env, clear=True):
            with patch.object(ci_checks.time, "monotonic", side_effect=lambda: elapsed[0]):
                with patch.object(ci_checks, "feature_inventory", side_effect=slow_preflight):
                    with self.assertRaisesRegex(ValueError, "logical shard exceeded"):
                        ci_checks.shard("plain", archive, 1, output)
        self.assertEqual(self.calls(), [])
        self.assertFalse((output / "complete.json").exists())

    def test_archive_validation_plants_reach_real_shard_cli(self):
        original = self.build()
        plants = ("missing-part", "extra-part", "duplicate-role", "wrong-feature", "wrong-digest",
                  "unsafe-path", "malformed-json", "duplicate-json", "duplicate-case", "wrong-kind",
                  "missing-empty-bin")
        for plant in plants:
            with self.subTest(plant=plant):
                archive = self.root / plant
                shutil.copytree(original, archive)
                manifest = json.loads((archive / "manifest.json").read_text())
                if plant == "missing-part": (archive / "archives/b.tar.zst").unlink()
                elif plant == "extra-part": (archive / "archives/d.tar.zst").write_text("d")
                elif plant == "duplicate-role": manifest["parts"][1]["role"] = "a"
                elif plant == "wrong-feature": manifest["feature"] = "proofs"
                elif plant == "wrong-digest": manifest["parts"][0]["archive_sha256"] = "0" * 64
                elif plant == "unsafe-path": manifest["parts"][0]["archive"] = "../archive-plain/archives/a.tar.zst"
                elif plant in ("malformed-json", "duplicate-json"):
                    (archive / "listings/a.json").write_text("{" if plant == "malformed-json" else '{"x":1,"x":2}')
                else:
                    listing = json.loads((archive / "listings/b.json").read_text())
                    if plant == "duplicate-case":
                        cases = listing["rust-suites"]["axiom-smt"]["testcases"]
                        cases["a-test-0"] = cases.pop("b-test-0")
                    elif plant == "wrong-kind": listing["rust-suites"]["axiom-smt"]["kind"] = "test"
                    else:
                        listing = json.loads((archive / "listings/other.json").read_text())
                        del listing["rust-suites"]["axiom-smt::bin/axiom-sat"]
                    target = "other" if plant == "missing-empty-bin" else "b"
                    (archive / f"listings/{target}.json").write_text(json.dumps(listing))
                ci_checks.atomic_json(archive / "manifest.json", manifest)
                if plant in ("malformed-json", "duplicate-json", "duplicate-case", "wrong-kind", "missing-empty-bin"):
                    self.reseal(archive)
                completed = self.cli("shard", "plain", "--archive", archive, "--index", 1,
                                     "--out", self.root / (plant + "-out"))
                self.assertNotEqual(completed.returncode, 0, plant)

    def test_accounting_plants_reject_missing_duplicate_unexpected_ignored_and_partial_results(self):
        archive = self.build()
        original_results = self.results(archive)
        plants = ("missing-case", "duplicate-case", "unexpected-case", "changed-ignored", "failed-case",
                  "skipped-case", "malformed-xml", "missing-junit", "nonzero-completion", "missing-part",
                  "extra-part", "duplicate-part", "wrong-feature", "wrong-index", "wrong-inventory",
                  "wrong-digest", "extra-inventory-archive")
        for plant in plants:
            with self.subTest(plant=plant):
                base = self.root / plant
                inventory = self.inventory(archive, base / "inventory")
                results = []
                for index, original in enumerate(original_results):
                    target = base / f"result-{index}"
                    shutil.copytree(original, target)
                    results.append(target)
                junit = results[0] / "parts/a/junit.xml"
                receipt_path = results[0] / "complete.json"
                receipt = json.loads(receipt_path.read_text())
                if plant == "missing-case": junit.write_text("<testsuites/>")
                elif plant == "duplicate-case": junit.write_text((results[1] / "parts/a/junit.xml").read_text())
                elif plant == "unexpected-case": junit.write_text(junit.read_text().replace("a-test-0", "plant"))
                elif plant == "changed-ignored":
                    path = inventory / "listings/a.json"
                    listing = json.loads(path.read_text())
                    listing["rust-suites"]["axiom-smt"]["testcases"]["a-test-0"]["ignored"] = True
                    path.write_text(json.dumps(listing))
                    self.seal_results(results, self.reseal(inventory))
                elif plant in ("failed-case", "skipped-case"):
                    junit.write_text(junit.read_text().replace("/>", "><" +
                        ("failure" if plant == "failed-case" else "skipped") + "/></testcase>"))
                elif plant == "malformed-xml": junit.write_text("<")
                elif plant == "missing-junit": junit.unlink()
                elif plant == "nonzero-completion": receipt_path.unlink()
                elif plant == "missing-part": shutil.rmtree(results[0] / "parts/a")
                elif plant == "extra-part": (results[0] / "parts/d").mkdir()
                elif plant == "duplicate-part": receipt["parts"][1] = receipt["parts"][0]
                elif plant == "wrong-feature": receipt["feature"] = "proofs"
                elif plant == "wrong-index": receipt["index"] = 2
                elif plant == "wrong-inventory": receipt["inventory_sha256"] = "0" * 64
                elif plant == "wrong-digest": receipt["parts"][0]["junit_sha256"] = "0" * 64
                else: (inventory / "archives").mkdir()
                if plant in ("duplicate-part", "wrong-feature", "wrong-index", "wrong-inventory", "wrong-digest"):
                    ci_checks.atomic_json(receipt_path, receipt)
                if plant in ("missing-case", "duplicate-case", "unexpected-case", "failed-case", "skipped-case", "malformed-xml"):
                    self.seal_results(results)
                completed = self.cli("account", "plain", inventory, *results)
                self.assertNotEqual(completed.returncode, 0, plant)

    def test_exact_matrix_names_include_proofs_and_proofs_certify(self):
        inventories = self.root / "inventories"
        results = self.root / "matrix-results"
        for feature in ci_checks.MATRIX_FEATURES:
            archive = self.build(feature)
            self.inventory(archive, inventories / ("inventory-" + feature))
            self.results(archive, feature, results)
        completed = self.cli("account-all", "--inventories", inventories, "--results", results)
        self.assert_ok(completed)
        self.assertEqual(completed.stdout.count('"passed": 20'), 4)
        for root, name in ((results, "shard-proofs-4"), (inventories, "inventory-proofs")):
            target = root / name
            moved = root / (name + "-plant")
            target.rename(moved)
            self.assertNotEqual(self.cli("account-all", "--inventories", inventories, "--results", results).returncode, 0)
            moved.rename(target)
        extra = results / "shard-proofs-5"
        extra.mkdir()
        self.assertNotEqual(self.cli("account-all", "--inventories", inventories, "--results", results).returncode, 0)
