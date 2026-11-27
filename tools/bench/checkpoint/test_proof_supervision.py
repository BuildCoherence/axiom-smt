import concurrent.futures
from contextlib import nullcontext
from dataclasses import replace
import errno
import hashlib
import json
import os
from pathlib import Path
import locations
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import proof_supervision as proof
import proof_scratch_limit as scratch
from integration_support import requires_private_mounts, requires_proof_cgroups


def setUpModule():
    # Reservations require the configured jobs root to exist as an owned directory; a fresh state has none yet.
    state = os.environ.get("AXIOM_SMT_STATE")
    if state:
        os.makedirs(Path(state) / "jobs", mode=0o700, exist_ok=True)


class ConfiguredLedgerTests(unittest.TestCase):
    def test_ledger_uses_required_state_root(self):
        with patch.dict(os.environ, {}, clear=True):
            with self.assertRaisesRegex(SystemExit, "AXIOM_SMT_STATE"):
                proof.ledger_root()
        with tempfile.TemporaryDirectory() as directory:
            with patch.dict(os.environ, {"AXIOM_SMT_STATE": directory}):
                self.assertEqual(proof.ledger_root(),
                                 Path(directory) / "jobs/.proof-supervision-attempts")

    def test_explicit_ledger_root_wins_without_state(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with patch.dict(os.environ, {}, clear=True), patch.dict(proof.__dict__, {"LEDGER_ROOT": root}):
                self.assertEqual(proof.ledger_root(), root)


class ScratchCleanupTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="proof-scratch-cleanup-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.name = ".axiom-proof-producer-" + "a" * 24

    def marker(self, candidate):
        identity = candidate.lstat()
        return {"host_mountpoint": {"path": str(candidate),
                                    "device": identity.st_dev, "inode": identity.st_ino}}

    def test_live_inventory_survives_claimed_mountpoint_removal_during_scan(self):
        candidate = self.root / self.name
        (self.root / "retained").write_bytes(b"x")
        real_scandir = os.scandir

        def remove_during_scan(directory):
            if Path(directory) == self.root:
                with real_scandir(directory) as entries:
                    snapshot = list(entries)
                candidate.rmdir()
                return nullcontext(iter(snapshot))
            return real_scandir(directory)

        candidate.mkdir(mode=0o700)
        with patch.object(proof.os, "scandir", side_effect=remove_during_scan):
            with self.assertRaises(FileNotFoundError):
                proof.secure_tree(self.root)

        candidate.mkdir(mode=0o700)
        claim = {**self.marker(candidate), "stage": "producer"}
        with patch.object(proof.os, "scandir", side_effect=remove_during_scan):
            self.assertEqual(proof.secure_tree(self.root,
                             transient_scratch=(claim, 4096, 16)),
                             {"retained": 1})

    def test_live_inventory_rejects_changed_claimed_mountpoint(self):
        candidate = self.root / self.name
        candidate.mkdir(mode=0o700)
        claim = {**self.marker(candidate), "stage": "producer"}
        claim["host_mountpoint"]["inode"] += 1
        with self.assertRaisesRegex(ValueError, "scratch mountpoint"):
            proof.secure_tree(self.root, transient_scratch=(claim, 4096, 16))

    def test_live_inventory_treats_only_claimed_mountpoint_as_opaque(self):
        candidate = self.root / self.name
        candidate.mkdir(mode=0o700)
        os.mkfifo(candidate / "attest")
        claim = {**self.marker(candidate), "stage": "producer"}
        with self.assertRaisesRegex(ValueError, "special tree entry"):
            proof.secure_tree(self.root)
        self.assertEqual(proof.secure_tree(self.root,
                         transient_scratch=(claim, 4096, 16)), {})
        (self.root / "unrelated").mkdir()
        os.mkfifo(self.root / "unrelated" / "special")
        with self.assertRaisesRegex(ValueError, "special tree entry"):
            proof.secure_tree(self.root, transient_scratch=(claim, 4096, 16))

    def test_live_inventory_survives_atomic_output_marker_rename(self):
        temporary = self.root / (".proof-output-" + "a" * 32 + ".tmp")
        published = self.root / "checker.output-result"
        real_scandir = os.scandir

        def publish_during_scan(directory):
            if Path(directory) == self.root:
                with real_scandir(directory) as entries:
                    snapshot = list(entries)
                temporary.replace(published)
                return nullcontext(iter(snapshot))
            return real_scandir(directory)

        temporary.write_bytes(b"{}")
        temporary.chmod(0o600)
        with patch.object(proof.os, "scandir", side_effect=publish_during_scan):
            with self.assertRaises(FileNotFoundError):
                proof.secure_tree(self.root)

        published.unlink()
        temporary.write_bytes(b"{}")
        temporary.chmod(0o600)
        with patch.object(proof.os, "scandir", side_effect=publish_during_scan):
            self.assertEqual(proof.secure_tree(self.root, transient_output_marker=True), {})
        self.assertEqual(proof.secure_tree(self.root), {"checker.output-result": 2})

    def test_live_inventory_rejects_unbounded_or_unrelated_output_temporaries(self):
        temporary = self.root / (".proof-output-" + "a" * 32 + ".tmp")
        temporary.write_bytes(b"x")
        with self.assertRaisesRegex(ValueError, "unsafe counted output temporary"):
            proof.secure_tree(self.root, transient_output_marker=True)
        temporary.chmod(0o600)
        temporary.write_bytes(b"x" * (proof.METADATA_FILE_BYTES + 1))
        with self.assertRaisesRegex(ValueError, "unsafe counted output temporary"):
            proof.secure_tree(self.root, transient_output_marker=True)
        temporary.unlink()

        unrelated = self.root / (".proof-output-" + "a" * 31 + ".tmp")
        unrelated.write_bytes(b"x")
        real_scandir = os.scandir

        def remove_during_scan(directory):
            if Path(directory) == self.root:
                with real_scandir(directory) as entries:
                    snapshot = list(entries)
                unrelated.unlink()
                return nullcontext(iter(snapshot))
            return real_scandir(directory)

        with patch.object(proof.os, "scandir", side_effect=remove_during_scan):
            with self.assertRaises(FileNotFoundError):
                proof.secure_tree(self.root, transient_output_marker=True)

    def test_exclusive_metadata_rollback_preserves_replacement_inode(self):
        path = self.root / "marker.json"
        original_fsync = os.fsync
        moved = self.root / "moved-original.json"

        def replace_before_failure(fd):
            if os.readlink(f"/proc/self/fd/{fd}") == str(path):
                path.rename(moved)
                path.write_text("replacement")
                raise OSError("injected file sync failure")
            return original_fsync(fd)

        with patch.object(proof.os, "fsync", side_effect=replace_before_failure):
            with self.assertRaisesRegex(RuntimeError, "inode changed"):
                proof.durable_json(path, {"value": "original"})
        self.assertEqual(path.read_text(), "replacement")
        self.assertIn("original", moved.read_text())

    def test_empty_exact_mountpoint_is_removed(self):
        candidate = self.root / self.name
        candidate.mkdir(mode=0o700)
        proof._remove_empty_scratch_mountpoint(self.root, "producer", self.marker(candidate))
        self.assertFalse(candidate.exists())

    def test_reservation_rolls_back_failed_claim_write(self):
        original_fsync = os.fsync
        root_info = self.root.stat()
        failed = False

        def fail_claim_directory_sync(fd):
            nonlocal failed
            info = os.fstat(fd)
            if (not failed and (info.st_dev, info.st_ino) ==
                    (root_info.st_dev, root_info.st_ino)):
                failed = True
                raise OSError("injected claim directory fsync failure")
            return original_fsync(fd)

        with patch.object(proof.os, "fsync", side_effect=fail_claim_directory_sync):
            with self.assertRaisesRegex(OSError, "claim directory fsync failure"):
                proof._reserve_scratch_mountpoint(self.root, "test", "tool",
                                                   "producer", "0" * 64)
        self.assertTrue(failed)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_reservation_rolls_back_transient_identity_read_failure(self):
        original_stat = os.stat
        failed = False

        def fail_first_mountpoint_stat(path, *args, **kwargs):
            nonlocal failed
            if (not failed and isinstance(path, str) and
                    path.startswith(".axiom-proof-producer-") and
                    kwargs.get("dir_fd") is not None):
                failed = True
                raise OSError("injected mountpoint stat failure")
            return original_stat(path, *args, **kwargs)

        with patch.object(proof.os, "stat", side_effect=fail_first_mountpoint_stat):
            with self.assertRaisesRegex(OSError, "mountpoint stat failure"):
                proof._reserve_scratch_mountpoint(self.root, "test", "tool",
                                                   "producer", "0" * 64)
        self.assertTrue(failed)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_untrusted_scratch_entries_remain(self):
        cases = ("nonempty", "symlink", "wrong_mode", "wrong_owner", "mounted", "multiple")
        for case in cases:
            with self.subTest(case=case):
                with tempfile.TemporaryDirectory(prefix="proof-scratch-case-") as temporary:
                    root = Path(temporary)
                    candidate = root / self.name
                    if case == "symlink":
                        target = root / "target"
                        target.mkdir()
                        candidate.symlink_to(target, target_is_directory=True)
                    else:
                        candidate.mkdir(mode=0o700)
                    if case == "nonempty":
                        (candidate / "file").write_bytes(b"x")
                    elif case == "wrong_mode":
                        candidate.chmod(0o755)
                    elif case == "multiple":
                        (root / (".axiom-proof-producer-" + "b" * 24)).mkdir(mode=0o700)
                    marker = self.marker(candidate)
                    if case == "wrong_owner":
                        real_stat = os.stat

                        def unowned(path, *args, **kwargs):
                            value = real_stat(path, *args, **kwargs)
                            if path == self.name and kwargs.get("dir_fd") is not None:
                                return SimpleNamespace(st_mode=value.st_mode,
                                    st_uid=os.getuid() + 1, st_dev=value.st_dev,
                                    st_ino=value.st_ino)
                            return value

                        context = patch.object(proof.os, "stat", side_effect=unowned)
                    elif case == "mounted":
                        mountinfo = f"1 0 0:0 / {candidate} rw - tmpfs tmpfs rw\n"
                        context = patch.object(proof.Path, "read_text", return_value=mountinfo)
                    else:
                        context = nullcontext()
                    with context, self.assertRaises((ValueError, OSError)):
                        proof._remove_empty_scratch_mountpoint(root, "producer", marker)
                    self.assertTrue(candidate.is_symlink() or candidate.exists())
                    with self.assertRaises((ValueError, OSError)):
                        proof._closed_inventory(root, "scratch-tamper", {})

    def test_unregistered_extra_remains_invalid(self):
        (self.root / "work").mkdir()
        candidate = self.root / self.name
        candidate.mkdir(mode=0o700)
        (self.root / "extra").mkdir()
        proof._remove_empty_scratch_mountpoint(self.root, "producer", self.marker(candidate))
        with self.assertRaisesRegex(ValueError, "unregistered retained directory"):
            proof._closed_inventory(self.root, "scratch-extra", {})

    def test_unrelated_matching_directory_and_missing_marker_remain(self):
        original = self.root / self.name
        original.mkdir(mode=0o700)
        marker = self.marker(original)
        original.rmdir()
        unrelated = self.root / (".axiom-proof-producer-" + "b" * 24)
        unrelated.mkdir(mode=0o700)
        with self.assertRaisesRegex(ValueError, "differs from setup marker"):
            proof._remove_empty_scratch_mountpoint(self.root, "producer", marker)
        with self.assertRaisesRegex(ValueError, "identity missing"):
            proof._remove_empty_scratch_mountpoint(self.root, "producer", {})
        self.assertTrue(unrelated.is_dir())

    def test_absent_mountpoint_after_launcher_cleanup_is_noop(self):
        original = self.root / self.name
        original.mkdir(mode=0o700)
        marker = self.marker(original)
        original.rmdir()
        proof._remove_empty_scratch_mountpoint(self.root, "producer", marker)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_name_swap_during_quarantine_does_not_delete_either_inode(self):
        original = self.root / self.name
        original.mkdir(mode=0o700)
        marker = self.marker(original)
        real_rename = os.rename

        def swap_before_rename(source, target, *, src_dir_fd, dst_dir_fd):
            real_rename(source, "preserved-original", src_dir_fd=src_dir_fd,
                        dst_dir_fd=src_dir_fd)
            os.mkdir(source, 0o700, dir_fd=src_dir_fd)
            return real_rename(source, target, src_dir_fd=src_dir_fd,
                               dst_dir_fd=dst_dir_fd)

        with patch.object(proof.os, "rename", side_effect=swap_before_rename):
            with self.assertRaisesRegex(ValueError, "changed during quarantine"):
                proof._remove_empty_scratch_mountpoint(self.root, "producer", marker)
        self.assertTrue((self.root / "preserved-original").is_dir())
        quarantines = list(self.root.glob(".axiom-proof-quarantine-*"))
        self.assertEqual(len(quarantines), 1)
        self.assertTrue((quarantines[0] / "candidate").is_dir())
        with self.assertRaisesRegex(ValueError, "unregistered retained directory"):
            proof._closed_inventory(self.root, "scratch-race", {})


class ProofSupervisionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="proof-supervision-test-")
        self.addCleanup(self.temporary.cleanup)
        self.parent = Path(self.temporary.name)
        self.limits = proof.Limits(wall_seconds=8, cpu_seconds=12, memory_bytes=512_000_000,
                                   total_seconds=20)

    def identity(self, name):
        return f"{self.parent.name}-{name}"

    def reserve(self, name="job", limits=None):
        root = self.parent / name
        reservation = proof.reserve(self.identity(name), root, limits or self.limits)
        root.mkdir()
        (root / "work").mkdir()
        return reservation

    def launcher(self, reservation, code, stage="producer", *, scratch_bytes=1024 * 1024,
                 metadata_ceiling=None):
        return scratch.argv_for_stage(stage, tool_argv=[sys.executable, "-c", code],
                                      readonly_inputs=[], job_root=reservation.job_root,
                                      setup_marker=reservation.job_root / f"{stage}.setup.json",
                                      scratch_bytes=scratch_bytes, inode_limit=128,
                                      metadata_ceiling_bytes=metadata_ceiling or
                                      proof.METADATA_CEILING_BYTES,
                                      writable_proof=(reservation.writable_proof
                                          if stage == "producer" else None))

    @requires_proof_cgroups
    def test_confined_writable_proof_and_negative_evidence(self):
        destination = str(scratch.PROOF_DESTINATION)
        good = self.reserve("file-proof-good")
        binding = proof.predeclare_writable_proof(good, 4096)
        self.assertEqual(binding.source.stat().st_size, 0)
        code = (f"from pathlib import Path; Path('{destination}').write_bytes(b'proof\\n'); "
                "assert not [fd for fd in range(3, 128) "
                "if Path(f'/proc/self/fd/{fd}').exists()]; print('unsat')")
        record = self.execute(good, code, output_cap=4096)
        self.assertIsNone(record["failure_category"], record)
        self.assertEqual(binding.source.read_bytes(), b"proof\n")
        self.assertTrue(proof.audit(good.job_root / "tool.record", good.record_path)["valid"])
        self.assertEqual(record["writable_proof"]["inode"], binding.inode)

        missing = self.reserve("file-proof-missing")
        proof.predeclare_writable_proof(missing, 4096)
        record = self.execute(missing, "print('unsat')", output_cap=4096)
        self.assertEqual(record["failure_category"], "missing_proof")
        self.assertFalse(proof.audit(missing.job_root / "tool.record", missing.record_path)["valid"])

        fallback = self.reserve("file-proof-fallback")
        proof.predeclare_writable_proof(fallback, 4096)
        record = self.execute(fallback,
            "from pathlib import Path\n"
            "try: Path('/var/tmp/other-proof').write_bytes(b'proof')\n"
            "except OSError: print('unsat\\n(fallback proof)')\n",
            output_cap=4096)
        self.assertEqual(record["failure_category"], "missing_proof")
        self.assertFalse(proof.audit(fallback.job_root / "tool.record",
                                     fallback.record_path)["valid"])

        oversized = self.reserve("file-proof-oversized")
        proof.predeclare_writable_proof(oversized, 4096)
        record = self.execute(oversized,
            f"open('{destination}', 'wb').write(b'x' * 8192)", output_cap=4096)
        self.assertIsNotNone(record["failure_category"])
        self.assertFalse(proof.audit(oversized.job_root / "tool.record",
                                     oversized.record_path)["valid"])

        linked = good.job_root / "linked-proof"
        os.link(binding.source, linked)
        self.assertFalse(proof.audit(good.job_root / "tool.record", good.record_path)["valid"])
        linked.unlink()
        original = good.job_root / "original-proof"
        binding.source.rename(original)
        binding.source.write_bytes(b"proof\n")
        self.assertFalse(proof.audit(good.job_root / "tool.record", good.record_path)["valid"])

    @requires_proof_cgroups
    def test_writable_proof_rejects_extra_write_and_killed_child(self):
        blocked = self.reserve("file-proof-blocked")
        proof.predeclare_writable_proof(blocked, 4096)
        code = ("import errno; from pathlib import Path; "
                "Path('/var/tmp/.axiom-proof-output').write_bytes(b'p'); "
                "\ntry: Path('/var/tmp/proof-extra').write_bytes(b'x')\n"
                "except OSError as e: assert e.errno in (errno.EACCES, errno.EPERM)\n"
                "else: raise AssertionError('outside write allowed')\n")
        record = self.execute(blocked, code, output_cap=4096)
        self.assertIsNone(record["failure_category"], record)
        self.assertTrue(proof.audit(blocked.job_root / "tool.record", blocked.record_path)["valid"])
        (blocked.job_root / "extra").write_bytes(b"x")
        self.assertFalse(proof.audit(blocked.job_root / "tool.record", blocked.record_path)["valid"])

        killed = self.reserve("file-proof-killed")
        proof.predeclare_writable_proof(killed, 4096)
        record = self.execute(killed, "import os, signal; os.kill(os.getpid(), signal.SIGKILL)",
                              output_cap=4096)
        self.assertIsNotNone(record["failure_category"])
        self.assertFalse(proof.audit(killed.job_root / "tool.record", killed.record_path)["valid"])

    @requires_proof_cgroups
    def test_writable_proof_budget_and_inode_gate(self):
        reservation = self.reserve("file-proof-budget")
        binding = proof.predeclare_writable_proof(reservation, 4096)
        with self.assertRaisesRegex(ValueError, "raw plus proof limits"):
            proof.execute_tool(reservation, "tool", self.launcher(reservation, "pass"),
                proof.PROOF_PACKET_ENV.copy(), reservation.job_root / "work", self.limits,
                output_cap=proof.PRODUCER_RAW_PROOF_BYTES)
        binding.source.unlink()
        binding.source.write_bytes(b"replacement")
        with self.assertRaisesRegex(ValueError, "proof inode"):
            self.execute(reservation, "pass", output_cap=4096)

    def execute(self, reservation, code, *, limits=None, output_cap=1_000_000,
                label="tool", stage="producer"):
        return proof.execute_tool(reservation, label, self.launcher(reservation, code, stage),
                                  proof.PROOF_PACKET_ENV.copy(),
                                  reservation.job_root / "work", limits or self.limits,
                                  output_cap=output_cap)

    @requires_proof_cgroups
    def test_preflight_does_not_reserve_and_rejects_disk_shortfall(self):
        root = self.parent / "unused"
        result = proof.preflight(root, self.limits)
        self.assertEqual(result["benchexec"], "runexec 3.27")
        self.assertFalse(root.exists())
        self.assertFalse((proof.LEDGER_ROOT / f"{self.identity('unused')}.json").exists())
        with patch.object(proof.shutil, "disk_usage", return_value=type("Disk", (), {"free": 0})()):
            with self.assertRaisesRegex(RuntimeError, "disk headroom"):
                proof.preflight(root, self.limits)
        self.assertFalse((proof.LEDGER_ROOT / f"{self.identity('unused')}.json").exists())

    def test_approved_resource_ceilings_cannot_be_raised(self):
        for field in ("wall_seconds", "cpu_seconds", "memory_bytes", "output_ceiling_bytes",
                      "tree_bytes", "total_seconds"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "approved ceiling"):
                ceiling = 3100 if field == "total_seconds" else getattr(proof.Limits(), field)
                replace(proof.Limits(), **{field: ceiling + 1}).validate()

    @requires_proof_cgroups
    def test_third_gate_stage_has_separate_owned_scope_and_limits(self):
        reservation = self.reserve("three-stages")
        producer = self.execute(reservation, "print('unsat')", label="producer")
        self.assertIsNone(producer["failure_category"], producer)
        gate = proof.execute_tool(reservation, "gate",
            self.launcher(reservation, "print('checked')", "gate"),
            proof.PROOF_PACKET_ENV.copy(), reservation.job_root / "work", self.limits,
            output_cap=4096, tool_limits={"wall_seconds": 4, "cpu_seconds": 8})
        self.assertIsNone(gate["failure_category"], gate)
        self.assertEqual(gate["tool_limits"], {"wall_seconds": 4, "cpu_seconds": 8})
        checker = self.execute(reservation, "print('valid')", label="checker",
                               stage="checker")
        self.assertIsNone(checker["failure_category"], checker)
        self.assertLess(producer["finished_monotonic"], gate["started_monotonic"])
        self.assertLess(gate["finished_monotonic"], checker["started_monotonic"])
        for label in ("producer", "gate", "checker"):
            self.assertTrue(proof.audit(reservation.job_root / f"{label}.record",
                                        reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_concurrent_reservation_and_crash_after_reservation(self):
        root = self.parent / "race"
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(lambda _: self._try_reserve(root), range(2)))
        self.assertEqual(sorted(results), ["reserved", "spent"])
        self.assertFalse(root.exists())
        record = locations.resolve_paths(json.loads((proof.LEDGER_ROOT / f"{self.identity('race')}.json").read_text()))
        self.assertEqual(record["identity"], self.identity("race"))
        with self.assertRaisesRegex(RuntimeError, "spent attempt"):
            proof.reserve(self.identity("race"), self.parent / "other-root", self.limits)
        with self.assertRaisesRegex(RuntimeError, "spent job root"):
            proof.reserve(self.identity("other"), root, self.limits)

    def _try_reserve(self, root):
        try:
            proof.reserve(self.identity("race"), root, self.limits)
            return "reserved"
        except RuntimeError as exc:
            if "spent attempt" not in str(exc):
                raise
            return "spent"

    def test_symlinked_parent_rejected_without_reservation(self):
        linked = self.parent / "link"
        linked.symlink_to(self.parent, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "linked"):
            proof.preflight(linked / "job", self.limits)
        self.assertFalse((proof.LEDGER_ROOT / f"{self.identity('job')}.json").exists())

    @requires_proof_cgroups
    def test_local_original_is_prebounded_and_audited(self):
        source = self.parent / "source.smt2"
        source.write_bytes(b"(set-logic QF_UF)\n")
        reservation = self.reserve()
        destination = reservation.job_root / "work" / "original.smt2"
        expected = hashlib.sha256(source.read_bytes()).hexdigest()
        evidence = proof.stage_original(reservation, source, destination,
                                        source.stat().st_size, expected)
        self.assertEqual(evidence["sha256"], expected)
        record = self.execute(reservation, "print('ok')")
        self.assertIsNone(record["failure_category"],
                          {key: record.get(key) for key in
                           ("worker_error", "tree_error", "tool", "worker_returncode",
                            "counted_output", "scratch_setup")})
        self.assertTrue(proof.audit(reservation.job_root / "tool.record",
                                    reservation.record_path)["valid"])
        destination.write_bytes(b"changed")
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_oversized_local_original_refused_before_write(self):
        source = self.parent / "source.smt2"
        source.write_bytes(b"x")
        reservation = self.reserve()
        destination = reservation.job_root / "work" / "original.smt2"
        with self.assertRaisesRegex(ValueError, "fixed metadata allowance"):
            proof.stage_original(reservation, source, destination,
                                 proof.MAX_LOCAL_ORIGINAL_BYTES + 1,
                                 hashlib.sha256(b"x").hexdigest())
        self.assertFalse(destination.exists())
        self.assertFalse(reservation.labels)

    @requires_proof_cgroups
    def test_root_original_is_prebounded_and_audited(self):
        source = self.parent / "root-source.smt2"
        source.write_bytes(b"(set-logic QF_UF)\n")
        reservation = self.reserve("root-original")
        destination = reservation.job_root / "original.smt2"
        expected = hashlib.sha256(source.read_bytes()).hexdigest()
        evidence = proof.stage_original(reservation, source, destination,
                                        source.stat().st_size, expected)
        self.assertEqual(evidence["sha256"], expected)
        record = self.execute(reservation, "print('ok')")
        self.assertIsNone(record["failure_category"])
        self.assertTrue(proof.audit(reservation.job_root / "tool.record",
                                    reservation.record_path)["valid"])
        destination.write_bytes(b"changed")
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_unregistered_root_original_destination_is_refused(self):
        source = self.parent / "root-source.smt2"
        source.write_bytes(b"x")
        reservation = self.reserve("root-invalid")
        destination = reservation.job_root / "other.smt2"
        with self.assertRaisesRegex(ValueError, "root/original.smt2"):
            proof.stage_original(reservation, source, destination, 1,
                                 hashlib.sha256(b"x").hexdigest())
        self.assertFalse(destination.exists())

    @requires_proof_cgroups
    def test_scratch_dispatch_requires_supervisor_budget_and_tree_room(self):
        reservation = self.reserve("metadata")
        argv = self.launcher(reservation, "print('never')",
                             metadata_ceiling=proof.METADATA_CEILING_BYTES + 1)
        with self.assertRaisesRegex(ValueError, "metadata/root mismatch"):
            proof.execute_tool(reservation, "tool", argv, proof.PROOF_PACKET_ENV.copy(),
                               reservation.job_root / "work", self.limits,
                               output_cap=1000)
        self.assertFalse(reservation.labels)

        limits = replace(self.limits, wall_seconds=2, cpu_seconds=4, memory_bytes=256_000_000,
                              tree_bytes=proof.PROOF_STAGE_BASE_BYTES + 1024 * 1024,
                              total_seconds=12)
        reservation = self.reserve("tree-room", limits)
        argv = self.launcher(reservation, "print('never')", scratch_bytes=2 * 1024 * 1024)
        with self.assertRaisesRegex(ValueError, "configured tree cap"):
            proof.execute_tool(reservation, "tool", argv, proof.PROOF_PACKET_ENV.copy(),
                               reservation.job_root / "work", limits, output_cap=1000)
        self.assertFalse(reservation.labels)

    @requires_proof_cgroups
    def test_python_startup_environment_injection_is_refused_before_launch(self):
        reservation = self.reserve("startup-env")
        argv = self.launcher(reservation, "print('never')")
        injected = {**proof.PROOF_PACKET_ENV, "PYTHONPATH": str(self.parent)}
        with self.assertRaisesRegex(ValueError, "frozen proof packet"):
            proof.execute_tool(reservation, "tool", argv, injected,
                               reservation.job_root / "work", self.limits,
                               output_cap=1000)
        self.assertFalse(reservation.labels)
        self.assertFalse((reservation.job_root / "tool.request").exists())

    @requires_proof_cgroups
    def test_counted_and_scratch_markers_are_audited(self):
        reservation = self.reserve()
        self.execute(reservation, "print('ok')")
        record = reservation.job_root / "tool.record"
        claim = reservation.job_root / "producer.scratch-claim.json"
        claim_original = claim.read_bytes()
        changed_claim = json.loads(claim_original)
        changed_claim["identity"] = "different-attempt"
        claim.write_text(json.dumps(changed_claim))
        self.assertTrue(any("scratch claim unverified" in failure for failure in
                            proof.audit(record, reservation.record_path)["failures"]))
        claim.write_bytes(claim_original)
        output = reservation.job_root / "tool.output-result"
        original = output.read_bytes()
        modified = json.loads(original)
        modified["success"] = False
        output.write_text(json.dumps(modified))
        self.assertFalse(proof.audit(record, reservation.record_path)["valid"])
        output.write_bytes(original)
        setup = reservation.job_root / "producer.setup.json"
        original = setup.read_bytes()
        modified = json.loads(original)
        modified["host_mountpoint"]["path"] = str(reservation.job_root / "unrelated")
        setup.write_text(json.dumps(modified))
        self.assertTrue(any("scratch setup unverified" in failure for failure in
                            proof.audit(record, reservation.record_path)["failures"]))
        setup.write_bytes(original)
        modified = json.loads(original)
        modified["scope"]["affinity"] = []
        setup.write_text(json.dumps(modified))
        self.assertFalse(proof.audit(record, reservation.record_path)["valid"])

    def test_worker_diagnostics_stop_writing_at_per_file_cap(self):
        process = subprocess.Popen([sys.executable, "-c",
                                    "import sys; sys.stdout.write('x'*100000)"],
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out = self.parent / "worker.stdout"
        err = self.parent / "worker.stderr"
        diagnostics = proof._WorkerDiagnostics(process, out, err)
        self.assertEqual(process.wait(timeout=3), 0)
        self.assertEqual(diagnostics.finish(), "worker_diagnostic_cap")
        self.assertEqual(out.stat().st_size, proof.WORKER_DIAGNOSTIC_BYTES)
        self.assertEqual(err.stat().st_size, 0)

    @requires_private_mounts
    def test_private_scratch_fifos_do_not_enter_host_tree_scan(self):
        root = self.parent / "namespace"
        root.mkdir()
        scratch_dir = root / ".axiom-proof-producer-held"
        code = ("import os,subprocess,time; from pathlib import Path; "
                f"p=Path({str(scratch_dir)!r}); p.mkdir(); "
                f"subprocess.run([{str(scratch.MOUNT)!r},'-t','tmpfs','-o',"
                "'size=1048576,nr_inodes=128,mode=0700','tmpfs',str(p)],check=True); "
                "os.mkfifo(p/'attest',0o600); os.mkfifo(p/'ack',0o600); "
                "print('READY',flush=True); time.sleep(0.5); "
                f"subprocess.run([{str(scratch.UMOUNT)!r},str(p)],check=True); p.rmdir()")
        process = subprocess.Popen([str(scratch.UNSHARE), "--user", "--map-root-user",
                                    "--mount", "--propagation", "private", "--fork",
                                    sys.executable, "-c", code],
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   start_new_session=True)
        try:
            ready, _, _ = select.select([process.stdout], [], [], 8)
            self.assertTrue(ready, "private mount did not reach FIFO hold")
            self.assertEqual(process.stdout.readline(), b"READY\n")
            self.assertTrue(scratch_dir.is_dir())
            self.assertEqual(list(scratch_dir.iterdir()), [])
            self.assertEqual(proof.secure_tree(root), {})
            self.assertEqual(process.wait(timeout=4), 0)
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait(timeout=4)
            process.stdout.close()
            process.stderr.close()

    @requires_proof_cgroups
    def test_real_tiny_run_audit_and_second_execute(self):
        reservation = self.reserve()
        record = self.execute(reservation, "import sys; print('hello'); print('err',file=sys.stderr)")
        self.assertIsNone(record["failure_category"])
        self.assertEqual(record["tool"]["exit"]["value"], 0)
        self.assertEqual((reservation.job_root / "tool.stdout").read_bytes(), b"hello\n")
        self.assertEqual((reservation.job_root / "tool.stderr").read_bytes(), b"err\n")
        self.assertFalse((reservation.job_root / "tool.bench-stdout").exists())
        self.assertFalse((reservation.job_root / "tool.bench-stderr").exists())
        self.assertFalse(record["cleanup"]["failed"])
        self.assertTrue(proof.audit(reservation.job_root / "tool.record", reservation.record_path)["valid"])
        with self.assertRaisesRegex(ValueError, "repeated tool label"):
            proof.execute_tool(reservation, "tool", record["argv"],
                               proof.PROOF_PACKET_ENV.copy(),
                               reservation.job_root / "work", self.limits,
                               output_cap=1_000_000)
        shutil.rmtree(reservation.job_root)
        with self.assertRaisesRegex(RuntimeError, "spent attempt"):
            proof.reserve(reservation.identity, reservation.job_root, self.limits)

    @requires_proof_cgroups
    def test_clean_success_does_not_run_orphan_cleanup(self):
        reservation = self.reserve("clean-no-cleanup")
        with patch.object(proof, "_remove_empty_scratch_mountpoint",
                          side_effect=AssertionError("cleanup ran on clean success")) as cleanup:
            record = self.execute(reservation, "print('ok')")
        cleanup.assert_not_called()
        self.assertIsNone(record["failure_category"])
        self.assertTrue(proof.audit(reservation.job_root / "tool.record",
                                    reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_nonzero_tool_with_clean_launcher_keeps_closed_negative_record(self):
        reservation = self.reserve("nonzero-clean-launcher")
        record = self.execute(reservation, "import sys; sys.exit(7)")
        self.assertEqual(record["failure_category"], "child_exit")
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in reservation.job_root.iterdir()))
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_worker_spawn_failure_cleans_parent_reserved_scratch(self):
        reservation = self.reserve("spawn-failed")
        argv = self.launcher(reservation, "print('never')")
        with patch.object(proof.subprocess, "Popen", side_effect=OSError("injected spawn failure")):
            record = proof.execute_tool(reservation, "tool", argv,
                proof.PROOF_PACKET_ENV.copy(), reservation.job_root / "work",
                self.limits, output_cap=1_000_000)
        self.assertIsNone(record["scratch_setup"])
        self.assertIsNone(record["counted_output"])
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in reservation.job_root.iterdir()))
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_request_ceiling_rejects_before_spending_stage_label(self):
        reservation = self.reserve("large-request")
        root = reservation.job_root
        paths = {name: root / f"tool.{name}" for name in
                 ("stdout", "stderr", "output-result", "scope", "tool",
                  "worker-result", "request")}
        base = self.launcher(reservation, "")
        stage_value = {"identity": reservation.identity, "label": "tool", "argv": base,
                       "env": proof.PROOF_PACKET_ENV, "cwd": str(root / "work"),
                       "proof_stage": "producer", "started_at": proof.now_utc()}
        request_value = {"argv": base, "env": proof.PROOF_PACKET_ENV,
                         "cwd": str(root / "work"),
                         "stdout": str(paths["stdout"]), "stderr": str(paths["stderr"]),
                         "output_result": str(paths["output-result"]),
                         "output_cap": 1_000_000, "scope_marker": str(paths["scope"]),
                         "tool_marker": str(paths["tool"]),
                         "result": str(paths["worker-result"]),
                         "cpu_seconds": self.limits.cpu_seconds,
                         "wall_seconds": self.limits.wall_seconds,
                         "memory_bytes": self.limits.memory_bytes}
        encoded = lambda value: len((json.dumps(value, sort_keys=True, indent=2) + "\n").encode())
        addition = proof.METADATA_FILE_BYTES - encoded(request_value) + 1
        self.assertGreater(addition, 0)
        self.assertLessEqual(encoded(stage_value) + addition, proof.METADATA_FILE_BYTES)
        argv = self.launcher(reservation, "x" * addition)
        with self.assertRaisesRegex(ValueError, "tool.request"):
            proof.execute_tool(reservation, "tool", argv, proof.PROOF_PACKET_ENV.copy(),
                               root / "work", self.limits, output_cap=1_000_000)
        self.assertFalse((reservation.ledger_dir /
                          f"{reservation.identity}.tool.json").exists())
        self.assertFalse(paths["request"].exists())
        self.assertFalse(reservation.labels)

        # A request just under its own cap can still make the full record too large.
        near_ceiling = self.launcher(reservation, "x" * (addition - 2))
        with patch.object(proof.subprocess, "Popen", side_effect=OSError("injected no launch")):
            record = proof.execute_tool(reservation, "tool", near_ceiling,
                proof.PROOF_PACKET_ENV.copy(), root / "work", self.limits,
                output_cap=1_000_000)
        self.assertEqual(record["schema"], "proof-supervision-negative/v1")
        self.assertEqual(record["failure_category"], "record_metadata_ceiling")
        self.assertTrue((root / "tool.record").is_file())
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in root.iterdir()))
        audit_path = root / "tool.record"
        self.assertEqual(proof.audit(audit_path, reservation.record_path)["failures"],
                         ["run failed: record_metadata_ceiling"])
        paths["request"].write_text("tampered")
        self.assertIn("negative request contradiction",
                      proof.audit(audit_path, reservation.record_path)["failures"])

    @requires_proof_cgroups
    def test_stage_write_or_sync_failure_rolls_back_for_clean_retry(self):
        for fault in ("write", "file_sync", "parent_sync"):
            with self.subTest(fault=fault):
                reservation = self.reserve(f"stage-{fault}")
                stage = reservation.ledger_dir / f"{reservation.identity}.tool.json"
                original_write = os.write
                original_fsync = os.fsync
                failed = False

                def write_once(fd, data):
                    nonlocal failed
                    if not failed and os.readlink(f"/proc/self/fd/{fd}") == str(stage):
                        failed = True
                        raise OSError("injected stage write failure")
                    return original_write(fd, data)

                def sync_once(fd):
                    nonlocal failed
                    target = stage if fault == "file_sync" else reservation.ledger_dir
                    if not failed and os.readlink(f"/proc/self/fd/{fd}") == str(target):
                        failed = True
                        raise OSError("injected stage sync failure")
                    return original_fsync(fd)

                method = "write" if fault == "write" else "fsync"
                side_effect = write_once if fault == "write" else sync_once
                with patch.object(proof.os, method, side_effect=side_effect):
                    with self.assertRaisesRegex(OSError, "injected stage"):
                        self.execute(reservation, "print('ok')")
                self.assertTrue(failed)
                self.assertFalse(stage.exists())
                self.assertFalse(reservation.labels)
                record = self.execute(reservation, "print('ok')")
                self.assertIsNone(record["failure_category"])
                self.assertTrue(proof.audit(reservation.job_root / "tool.record",
                                            reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_request_write_failure_retains_closed_negative_record(self):
        reservation = self.reserve("request-failed")
        original = proof.durable_json

        def fail_request(path, value, **kwargs):
            if path.name == "tool.request":
                raise OSError("injected request write failure")
            return original(path, value, **kwargs)

        with patch.object(proof, "durable_json", side_effect=fail_request):
            record = self.execute(reservation, "print('never')")
        self.assertIn("injected request write failure", record["worker_error"])
        self.assertIsNotNone(record["failure_category"])
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertTrue((reservation.job_root / "tool.record").is_file())
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_scratch_claim_failure_retains_closed_negative_record(self):
        reservation = self.reserve("claim-failed")
        original = scratch._publish_marker

        def fail_claim(path, value):
            if path.name == "producer.scratch-claim.json":
                raise OSError("injected scratch claim failure")
            return original(path, value)

        with patch.object(scratch, "_publish_marker", side_effect=fail_claim):
            record = self.execute(reservation, "print('never')")
        self.assertIn("injected scratch claim failure", record["worker_error"])
        self.assertIsNotNone(record["failure_category"])
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertTrue((reservation.job_root / "tool.record").is_file())
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in reservation.job_root.iterdir()))
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_worker_exit_before_go_cleans_parent_reserved_scratch(self):
        reservation = self.reserve("pre-go-failed")
        argv = self.launcher(reservation, "print('never')")
        original_popen = subprocess.Popen

        def exit_before_scope(command, *args, **kwargs):
            if "_worker" in command:
                command = [sys.executable, "-c", "pass"]
            return original_popen(command, *args, **kwargs)

        with patch.object(proof.subprocess, "Popen", side_effect=exit_before_scope):
            record = proof.execute_tool(reservation, "tool", argv,
                proof.PROOF_PACKET_ENV.copy(), reservation.job_root / "work",
                self.limits, output_cap=1_000_000)
        self.assertIsNone(record["scratch_setup"])
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in reservation.job_root.iterdir()))
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_two_stage_audits_cover_complete_retained_tree(self):
        reservation = self.reserve()
        first = self.execute(reservation, "print('first')")
        self.assertIsNone(first["failure_category"])
        self.assertEqual(proof.proof_room(reservation),
                         proof.PRODUCER_RAW_PROOF_BYTES - len(b"first\n"))
        certificate = reservation.job_root / "proof.cpc"
        certificate.write_bytes(b"(step c false :rule false)\n")
        proof.declare_proof(reservation, certificate)
        second = self.execute(reservation, "print('second')", label="checker", stage="checker")
        self.assertIsNone(second["failure_category"])
        for label in ("tool", "checker"):
            self.assertTrue(proof.audit(reservation.job_root / f"{label}.record",
                                        reservation.record_path)["valid"])
        (reservation.job_root / "unaccounted").write_bytes(b"extra")
        result = proof.audit(reservation.job_root / "checker.record", reservation.record_path)
        self.assertTrue(any("unregistered retained file" in item for item in result["failures"]))

    @requires_proof_cgroups
    def test_nonempty_producer_stderr_blocks_proof_extraction(self):
        reservation = self.reserve()
        record = self.execute(reservation, "import sys; print('error',file=sys.stderr)")
        self.assertIsNone(record["failure_category"])
        with self.assertRaisesRegex(ValueError, "stderr is nonempty"):
            proof.proof_room(reservation)

    @requires_proof_cgroups
    def test_audit_checks_independent_accounting_and_request_fields(self):
        reservation = self.reserve()
        self.execute(reservation, "print('ok')")
        record_path = reservation.job_root / "tool.record"
        original = locations.resolve_paths(json.loads(record_path.read_text()))
        modified = json.loads(json.dumps(original))
        modified["tool"]["memory"] = self.limits.memory_bytes + 1
        record_path.write_text(json.dumps(modified))
        self.assertIn("tool accounting exceeds limits",
                      proof.audit(record_path, reservation.record_path)["failures"])
        record_path.write_text(json.dumps(original))
        request_path = reservation.job_root / "tool.request"
        request = locations.resolve_paths(json.loads(request_path.read_text()))
        request["cwd"] = "/tmp"
        request_path.write_text(json.dumps(request))
        self.assertIn("worker request contradiction",
                      proof.audit(record_path, reservation.record_path)["failures"])

    @requires_proof_cgroups
    def test_live_output_and_tree_caps_stop_disposable_children(self):
        output = self.reserve("output")
        record = self.execute(output, "import sys,time; sys.stdout.buffer.write(b'x'*2_000_000); sys.stdout.flush(); time.sleep(3)",
                              output_cap=20_000)
        self.assertEqual(record["failure_category"], "output_cap")
        self.assertFalse(record["cleanup"]["failed"])
        self.assertFalse(proof.audit(output.job_root / "tool.record", output.record_path)["valid"])

        tree = self.reserve("tree")
        record = self.execute(tree, "from pathlib import Path; Path('/tmp/large').write_bytes(b'x'*2_000_000)")
        self.assertIn(record["failure_category"], ("child_exit", "tool_exit"))
        self.assertFalse(record["cleanup"]["failed"])

    @requires_proof_cgroups
    def test_wall_cpu_and_memory_caps_are_failed_evidence(self):
        cases = (
            ("wall", "import time; time.sleep(3)", 1, 4, 256_000_000, "walltime"),
            ("cpu", "while True: pass", 3, 1, 256_000_000, "cputime"),
            ("memory", "x=bytearray(128_000_000)", 3, 8, 40_000_000, "memory"),
        )
        for name, code, wall, cpu, memory, expected in cases:
            with self.subTest(name=name):
                limits = replace(self.limits, wall_seconds=wall, cpu_seconds=cpu,
                                      memory_bytes=memory,
                                      total_seconds=wall + 8)
                reservation = self.reserve(name, limits)
                record = self.execute(reservation, code, limits=limits)
                self.assertIn(expected, record["failure_category"] or "")
                self.assertFalse(record["cleanup"]["failed"])
                if name == "memory":
                    self.assertIsNotNone(record["metadata_inventory"])
                    self.assertFalse(any(path.name.startswith(".axiom-proof-")
                                         for path in reservation.job_root.iterdir()))
                    self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                                 reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_sigkill_of_owned_launcher_closes_negative_inventory(self):
        reservation = self.reserve("launcher-killed")
        killed = threading.Event()
        errors = []

        def kill_exact_owned_processes():
            setup_path = reservation.job_root / "producer.setup.json"
            tool_path = reservation.job_root / "tool.tool"
            deadline = time.monotonic() + 8
            while time.monotonic() < deadline and not killed.is_set():
                try:
                    setup = locations.resolve_paths(json.loads(setup_path.read_text()))
                    tool = locations.resolve_paths(json.loads(tool_path.read_text()))
                    launcher_pid = setup["scope"]["pid"]
                    tool_pid = tool["identity"]["pid"]
                    launcher = proof._proc_identity(launcher_pid)
                    live_tool = proof._proc_identity(tool_pid)
                    if (launcher is None or live_tool is None or
                            launcher["start_ticks"] != setup["scope"]["start_ticks"] or
                            live_tool != tool["identity"] or
                            Path(f"/proc/{launcher_pid}/cgroup").read_text().strip() !=
                            setup["scope"]["membership"] or
                            Path(f"/proc/{tool_pid}/cgroup").read_text().strip() !=
                            tool["membership"].strip() or
                            not any(path.name.startswith(".axiom-proof-producer-")
                                    for path in reservation.job_root.iterdir())):
                        time.sleep(0.01)
                        continue
                    os.kill(launcher_pid, signal.SIGSTOP)
                    try:
                        os.kill(tool_pid, signal.SIGKILL)
                    finally:
                        os.kill(launcher_pid, signal.SIGKILL)
                    killed.set()
                    return
                except (FileNotFoundError, ValueError, KeyError, OSError):
                    time.sleep(0.01)
            errors.append("owned launcher and tool were not identified")

        killer = threading.Thread(target=kill_exact_owned_processes, daemon=True)
        killer.start()
        try:
            record = self.execute(reservation, "import time; time.sleep(30)")
        finally:
            killer.join(timeout=9)
        self.assertFalse(errors)
        self.assertTrue(killed.is_set())
        self.assertIsNotNone(record["failure_category"])
        self.assertIsNone(record["counted_output"])
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertFalse(record["cleanup"]["failed"])
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in reservation.job_root.iterdir()))
        self.assertFalse((reservation.job_root / "checker.record").exists())
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_sigkill_before_setup_marker_uses_parent_scratch_claim(self):
        reservation = self.reserve("startup-killed")
        source = self.parent / "startup-readonly.bin"
        with source.open("wb") as output:
            output.truncate(64 * 1024**2)
        source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
        launcher = scratch.argv_for_stage("producer",
            tool_argv=[sys.executable, "-c", "import time; time.sleep(30)"],
            readonly_inputs=[scratch.ReadOnlyInput(
                source, Path("/tmp/startup-readonly.bin"), source.stat().st_size, source_hash)],
            job_root=reservation.job_root,
            setup_marker=reservation.job_root / "producer.setup.json",
            scratch_bytes=1024 * 1024, inode_limit=128,
            metadata_ceiling_bytes=proof.METADATA_CEILING_BYTES)
        killed = threading.Event()
        errors = []

        def kill_owned_namespaced_launcher():
            tool_path = reservation.job_root / "tool.tool"
            setup_path = reservation.job_root / "producer.setup.json"
            deadline = time.monotonic() + 8
            while time.monotonic() < deadline:
                try:
                    tool = locations.resolve_paths(json.loads(tool_path.read_text()))
                    tool_pid = tool["identity"]["pid"]
                    if (proof._proc_identity(tool_pid) != tool["identity"] or
                            Path(f"/proc/{tool_pid}/cgroup").read_text().strip() !=
                            tool["membership"].strip()):
                        time.sleep(0.001)
                        continue
                    scope = proof.run.scope_from_membership(tool["membership"])
                    for cgroup_file in scope.rglob("cgroup.procs"):
                        for raw_pid in cgroup_file.read_text().split():
                            pid = int(raw_pid)
                            command = Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0")
                            if (len(command) < 4 or command[1:3] !=
                                    [str(scratch.HERE).encode(), b"_namespaced"] or
                                    str(reservation.job_root).encode() not in command):
                                continue
                            before = proof._proc_identity(pid)
                            membership = Path(f"/proc/{pid}/cgroup").read_text()
                            if (before is None or
                                    proof.run.scope_from_membership(membership) != scope or
                                    before != proof._proc_identity(pid) or setup_path.exists()):
                                continue
                            os.kill(pid, signal.SIGKILL)
                            killed.set()
                            return
                except (FileNotFoundError, ValueError, KeyError, OSError):
                    pass
                time.sleep(0.001)
            errors.append("owned launcher not found before setup marker")

        killer = threading.Thread(target=kill_owned_namespaced_launcher, daemon=True)
        killer.start()
        try:
            record = proof.execute_tool(reservation, "tool", launcher,
                proof.PROOF_PACKET_ENV.copy(), reservation.job_root / "work",
                self.limits, output_cap=1_000_000)
        finally:
            killer.join(timeout=9)
        self.assertFalse(errors)
        self.assertTrue(killed.is_set())
        self.assertFalse((reservation.job_root / "producer.setup.json").exists())
        self.assertIsNone(record["scratch_setup"])
        self.assertIsNotNone(record["metadata_inventory"])
        self.assertIsNone(record["tree_error"])
        self.assertFalse(any(path.name.startswith(".axiom-proof-")
                             for path in reservation.job_root.iterdir()))
        self.assertFalse(proof.audit(reservation.job_root / "tool.record",
                                     reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_read_only_audit_rejects_missing_accounting_scope_and_cleanup(self):
        reservation = self.reserve()
        self.execute(reservation, "print('ok')")
        record_path = reservation.job_root / "tool.record"
        original = locations.resolve_paths(json.loads(record_path.read_text()))
        for change, expected in ((lambda row: row.update(tool=None), "accounting unverified"),
                                 (lambda row: row.update(scope="/outside"), "scope cleanup contradiction"),
                                 (lambda row: row["cleanup"].update(failed=True), "cleanup unverified")):
            with self.subTest(expected=expected):
                modified = json.loads(json.dumps(original))
                change(modified)
                record_path.write_text(json.dumps(modified))
                self.assertIn(expected, proof.audit(record_path, reservation.record_path)["failures"])
        record_path.write_text(json.dumps(original))
        (reservation.job_root / "tool.stdout").write_text("tampered\n")
        self.assertFalse(proof.audit(record_path, reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_same_byte_replacement_and_symlink_are_audit_failures(self):
        reservation = self.reserve()
        self.execute(reservation, "print('ok')")
        output = reservation.job_root / "tool.stdout"
        same = reservation.job_root / "same"
        same.write_bytes(output.read_bytes())
        same.replace(output)
        result = proof.audit(reservation.job_root / "tool.record", reservation.record_path)
        self.assertFalse(result["valid"])
        self.assertTrue(any("retained file drift" in item for item in result["failures"]))
        output.unlink()
        output.symlink_to(reservation.job_root / "tool.stderr")
        self.assertFalse(proof.audit(reservation.job_root / "tool.record", reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_unregistered_retained_file_refuses_launch(self):
        reservation = self.reserve()
        (reservation.job_root / "work" / "unregistered").write_bytes(b"x")
        with self.assertRaisesRegex(ValueError, "unregistered retained file"):
            self.execute(reservation, "print('never')")
        self.assertNotIn("tool", reservation.labels)

    @requires_proof_cgroups
    def test_outer_sigterm_cleans_only_its_owned_scope(self):
        root = self.parent / "interrupted"
        script = ("import sys; from pathlib import Path; "
                  f"sys.path.insert(0,{str(Path(proof.__file__).resolve().parent)!r}); "
                  "import proof_supervision as p; "
                  f"l=p.Limits(physical_cores={self.limits.physical_cores!r},wall_seconds=20,"
                  "cpu_seconds=40,memory_bytes=256_000_000,"
                  "total_seconds=30); "
                  f"r=p.reserve({self.identity('interrupted')!r},Path({str(root)!r}),l); "
                  "r.job_root.mkdir(); (r.job_root/'work').mkdir(); "
                  "import proof_scratch_limit as s; "
                  "a=s.argv_for_stage('producer',tool_argv=[sys.executable,'-c',"
                  "\"import time; print('READY',flush=True); time.sleep(30)\"],"
                  "readonly_inputs=[],setup_marker=r.job_root/'producer.setup.json',job_root=r.job_root,"
                  "scratch_bytes=1024*1024,inode_limit=128,metadata_ceiling_bytes=p.METADATA_CEILING_BYTES); "
                  "p.execute_tool(r,'tool',a,"
                  "p.PROOF_PACKET_ENV.copy(),r.job_root/'work',l,output_cap=1_000_000)")
        process = subprocess.Popen([sys.executable, "-c", script], stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, start_new_session=True)
        try:
            marker = root / "tool.tool"
            output = root / "tool.stdout"
            until = time.monotonic() + 8
            while (not marker.exists() or not output.exists() or
                   b"READY\n" not in output.read_bytes()) and time.monotonic() < until and process.poll() is None:
                time.sleep(0.02)
            self.assertTrue(marker.exists() and output.exists() and
                            b"READY\n" in output.read_bytes() and process.poll() is None,
                            process.stderr.read().decode() if process.poll() is not None else "")
            os.kill(process.pid, signal.SIGTERM)
            process.communicate(timeout=8)
            record = locations.resolve_paths(json.loads((root / "tool.record").read_text()))
            self.assertEqual(record["outer_signal"], "SIGTERM")
            self.assertEqual(record["failure_category"], "outer_interruption",
                             {key: record.get(key) for key in
                              ("worker_error", "tool", "counted_output", "cleanup",
                               "outer_signal", "tree_error")})
            self.assertFalse(record["cleanup"]["failed"])
            self.assertFalse(proof.audit(root / "tool.record", proof.LEDGER_ROOT /
                                         f"{self.identity('interrupted')}.json")["valid"])
        finally:
            if process.poll() is None:
                os.kill(process.pid, signal.SIGKILL)
                process.wait(timeout=3)

    @requires_proof_cgroups
    def test_sigterm_at_stage_and_finalization_boundaries_records_failure(self):
        for boundary in ("stage", "final_hash", "record_commit"):
            with self.subTest(boundary=boundary):
                root = self.parent / f"signal-{boundary}"
                identity = self.identity(f"signal-{boundary}")
                script = f"""
import os, signal, sys
from pathlib import Path
import locations
sys.path.insert(0, {str(Path(proof.__file__).resolve().parent)!r})
import proof_supervision as p
import proof_scratch_limit as s
root = Path({str(root)!r})
limits = p.Limits(physical_cores={self.limits.physical_cores!r}, wall_seconds=8, cpu_seconds=12,
                  memory_bytes=512_000_000, total_seconds=20)
r = p.reserve({identity!r}, root, limits)
root.mkdir()
(root / 'work').mkdir()
argv = s.argv_for_stage('producer', tool_argv=[sys.executable, '-c', "print('ok')"],
    readonly_inputs=[], setup_marker=root / 'producer.setup.json', job_root=root,
    scratch_bytes=1024*1024, inode_limit=128,
    metadata_ceiling_bytes=p.METADATA_CEILING_BYTES)
sent = False
original_durable = p.durable_json
original_fingerprint = p.fingerprint
original_fsync = p.os.fsync
def injected_durable(path, value, *, exclusive=True):
    global sent
    result = original_durable(path, value, exclusive=exclusive)
    if {boundary!r} == 'stage' and not sent and Path(path) == r.ledger_dir / (r.identity + '.tool.json'):
        sent = True
        os.kill(os.getpid(), signal.SIGTERM)
    return result
def injected_fingerprint(path):
    global sent
    if ({boundary!r} == 'final_hash' and not sent and Path(path) == root / 'tool.stdout'
            and (root / 'tool.worker-result').is_file()):
        sent = True
        os.kill(os.getpid(), signal.SIGTERM)
    return original_fingerprint(path)
def injected_fsync(fd):
    global sent
    if ({boundary!r} == 'record_commit' and not sent and
            os.readlink(f'/proc/self/fd/{{fd}}') == str(root / 'tool.record')):
        sent = True
        os.kill(os.getpid(), signal.SIGTERM)
    return original_fsync(fd)
p.durable_json = injected_durable
p.fingerprint = injected_fingerprint
p.os.fsync = injected_fsync
record = p.execute_tool(r, 'tool', argv, p.PROOF_PACKET_ENV.copy(), root / 'work',
                        limits, output_cap=4096)
assert sent
assert record['outer_signal'] == 'SIGTERM', record
assert record['failure_category'] == 'outer_interruption', record
assert not p.audit(root / 'tool.record', r.record_path)['valid']
"""
                process = subprocess.run([sys.executable, "-c", script], capture_output=True,
                                         timeout=18, start_new_session=True)
                self.assertEqual(process.returncode, 0, process.stderr.decode())
                record = locations.resolve_paths(json.loads((root / "tool.record").read_text()))
                if boundary != "stage":
                    self.assertFalse(record["cleanup"]["failed"])
                    self.assertIs(record["cleanup"]["state"]["populated"], False)
                    self.assertFalse(record["cleanup"]["state"]["pids"])
                else:
                    self.assertIsNone(record["worker_pid"])

    @requires_proof_cgroups
    def test_worker_death_kills_orphaned_child_scope(self):
        reservation = self.reserve()
        record = self.execute(reservation,
                              "import os,signal; os.kill(os.getppid(),signal.SIGKILL)")
        self.assertIsNotNone(record["failure_category"])
        self.assertFalse(record["cleanup"]["failed"])
        self.assertFalse(proof.audit(reservation.job_root / "tool.record", reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_scope_escape_stop_and_failed_cleanup_are_spent(self):
        escaped = self.reserve("escaped")
        with patch.object(proof, "_observe", return_value=("scope_escape", {}, [])):
            record = self.execute(escaped, "import time; time.sleep(3)")
        self.assertEqual(record["failure_category"], "scope_escape")
        self.assertFalse(record["cleanup"]["failed"])
        self.assertFalse(proof.audit(escaped.job_root / "tool.record", escaped.record_path)["valid"])

        failed = self.reserve("failed")
        stop = proof._stop_owned

        def reported_failure(*args):
            result = stop(*args)
            result["failed"] = True
            result["errors"].append("injected cleanup failure")
            return result

        with patch.object(proof, "_stop_owned", side_effect=reported_failure), \
             patch.object(proof, "_observe", return_value=("scope_escape", {}, [])), \
             patch.object(proof, "_remove_empty_scratch_mountpoint",
                          side_effect=AssertionError("cleanup ran with unverified scope")):
            record = self.execute(failed, "import time; time.sleep(3)", output_cap=1)
        self.assertTrue(record["cleanup"]["failed"])
        self.assertFalse(proof.audit(failed.job_root / "tool.record", failed.record_path)["valid"])


class EndOfRunRaceTests(unittest.TestCase):
    """A run that ends normally while the live loop reads its markers, its tool's /proc entry or its cgroups."""

    identity, reserve, launcher, execute = (ProofSupervisionTests.identity, ProofSupervisionTests.reserve,
                                            ProofSupervisionTests.launcher, ProofSupervisionTests.execute)

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="proof-supervision-race-")
        self.addCleanup(self.temporary.cleanup)
        self.parent = Path(self.temporary.name)
        self.limits = proof.Limits(physical_cores=tuple(sorted(os.sched_getaffinity(0))[:1]), wall_seconds=8,
                                   cpu_seconds=12, memory_bytes=512_000_000, total_seconds=20)
        self.runs = 0

    def reading(self, fail):
        """Run a short job with Path.read_text replaced by `fail(path, read, job_root)`."""
        self.runs += 1
        reservation = self.reserve(f"race-{self.runs}")
        read = Path.read_text

        def patched(path, *args, **kwargs):
            return fail(path, lambda: read(path, *args, **kwargs), reservation.job_root)

        with patch.object(Path, "read_text", patched):
            record = self.execute(reservation, "print('unsat')", output_cap=4096)
        return record, reservation

    def assert_clean(self, record, reservation):
        self.assertIsNone(record["worker_error"])
        self.assertIsNone(record["failure_category"])
        self.assertTrue(proof.audit(reservation.job_root / "tool.record", reservation.record_path)["valid"])

    @requires_proof_cgroups
    def test_a_tool_gone_between_its_identity_and_membership_reads_is_no_escape(self):
        for error in (FileNotFoundError, ProcessLookupError):
            with self.subTest(error=error.__name__):
                raised = []

                def fail(path, read, root):
                    marker = root / "tool.tool"
                    if str(path).startswith("/proc/") and str(path).endswith("/cgroup") and \
                            marker.is_file() and marker.stat().st_size:
                        if str(path) == f"/proc/{locations.resolve_paths(json.loads(marker.read_bytes()))['identity']['pid']}/cgroup":
                            raised.append(path)
                            raise error(2, "No such file or directory", str(path))
                    return read()

                self.assert_clean(*self.reading(fail))
                self.assertTrue(raised)

    @requires_proof_cgroups
    def test_a_marker_read_before_its_writer_finished_is_read_again(self):
        for name in ("tool.scope", "tool.tool"):
            with self.subTest(marker=name):
                seen = []

                def fail(path, read, root):
                    if path == root / name and not seen:
                        seen.append(path)
                        return ""
                    return read()

                self.assert_clean(*self.reading(fail))
                self.assertEqual(len(seen), 1)

    @requires_proof_cgroups
    def test_a_child_cgroup_removed_during_the_affinity_scan_is_skipped(self):
        seen = []

        def fail(path, read, root):
            if path.name == "cgroup.threads" and not seen:
                seen.append(path)
                raise OSError(errno.ENODEV, "No such device", str(path))
            return read()

        self.assert_clean(*self.reading(fail))
        self.assertEqual(len(seen), 1)

    @requires_proof_cgroups
    def test_a_scope_that_empties_before_the_worker_is_reaped_ends_cleanly(self):
        reservation = self.reserve("emptied")
        observe = proof._observe
        seen = []

        def emptied(scope, root, *args):
            observation = observe(scope, root, *args)
            if (root / "tool.output-result").is_file() and not seen:
                seen.append(scope)
                return "scope_missing", observation[1], []
            return observation

        with patch.object(proof, "_observe", side_effect=emptied):
            record = self.execute(reservation, "print('unsat')", output_cap=4096)
        self.assertEqual(len(seen), 1)
        self.assert_clean(record, reservation)


if __name__ == "__main__":
    unittest.main()
