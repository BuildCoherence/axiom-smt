from dataclasses import dataclass
import errno
import json
import os
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
from typing import Callable
import unittest
from unittest.mock import Mock, patch

import integration_support as support


class IntegrationSupportTests(unittest.TestCase):
    def setUp(self):
        self.environment = {
            "XDG_RUNTIME_DIR": "/tmp/integration-support-runtime",
            "DBUS_SESSION_BUS_ADDRESS": "unix:path=/tmp/integration-support-runtime/bus",
        }

    def exercise(self, body: Callable[[unittest.TestCase], None],
                 refusal: RuntimeError | OSError | None = None) -> unittest.TestResult:
        class GuardedCase(unittest.TestCase):
            CORES = (1,)

            @support.requires_user_cgroups
            def runTest(self):
                body(self)

        result = unittest.TestResult()
        with patch.object(support, "lease_environment", return_value=self.environment), \
                patch.object(support, "_require_user_bus"), \
                patch.object(support.run, "cgroup_preflight", side_effect=refusal):
            GuardedCase().run(result)
        self.assertEqual(result.testsRun, 1)
        return result

    def test_method_assertion_remains_failure_without_skip(self):
        result = self.exercise(lambda case: case.fail("retained contract assertion"))
        self.assertEqual(len(result.failures), 1)
        self.assertIn("retained contract assertion", result.failures[0][1])
        self.assertEqual(result.errors, [])
        self.assertEqual(result.skipped, [])

    def test_unknown_preflight_error_remains_error_without_skip(self):
        body = Mock()
        result = self.exercise(body, RuntimeError("unexpected preflight contract defect"))
        self.assertEqual(len(result.errors), 1)
        self.assertIn("unexpected preflight contract defect", result.errors[0][1])
        self.assertEqual(result.failures, [])
        self.assertEqual(result.skipped, [])
        body.assert_not_called()

    def test_known_capability_refusal_skips_before_body(self):
        body = Mock()
        result = self.exercise(body, RuntimeError("CPU/memory cgroup controllers unavailable"))
        self.assertEqual(len(result.skipped), 1)
        self.assertEqual(result.skipped[0][1],
                         "user cgroup integration unavailable: CPU/memory cgroup controllers unavailable")
        self.assertEqual(result.failures, [])
        self.assertEqual(result.errors, [])
        body.assert_not_called()

    def test_body_receives_temporary_standard_environment_then_restores_it(self):
        for original in ({"UNRELATED": "retained"},
                         {"UNRELATED": "retained", "XDG_RUNTIME_DIR": "/tmp/original-runtime",
                          "DBUS_SESSION_BUS_ADDRESS": "unix:path=/tmp/original-runtime/bus"}):
            with self.subTest(original=original), patch.dict(os.environ, original, clear=True):
                observed = []
                result = self.exercise(lambda case: observed.append(dict(os.environ)))
                self.assertTrue(result.wasSuccessful(), (result.failures, result.errors))
                self.assertEqual(result.skipped, [])
                self.assertEqual(observed, [original | self.environment])
                self.assertEqual(dict(os.environ), original)


    def test_unknown_cgroup_filesystem_error_remains_error(self):
        result = self.exercise(Mock(), OSError(errno.EIO, "fixture I/O error",
                                              "/sys/fs/cgroup/fixture/cgroup.controllers"))
        self.assertEqual(len(result.errors), 1)
        self.assertEqual(result.skipped, [])

    def test_unavailable_cgroup_filesystem_skips_before_body(self):
        body = Mock()
        result = self.exercise(body, PermissionError(errno.EACCES, "fixture permission",
                                                    "/sys/fs/cgroup/fixture/cgroup.controllers"))
        self.assertEqual(len(result.skipped), 1)
        self.assertEqual(result.errors, [])
        body.assert_not_called()

    def proof_case(self, allowed, topology, body):
        @dataclass(frozen=True)
        class Limits:
            physical_cores: tuple[int, ...] = (0, 1)
            retained_budget: int = 12

        class GuardedCase(unittest.TestCase):
            limits = Limits()

            @support.requires_proof_cgroups
            def runTest(self):
                body(self)

        case = GuardedCase()
        original = case.limits
        result = unittest.TestResult()
        groups = {cpu: group["cpus"] for group in topology.values() for cpu in group["cpus"]}
        real_read = Path.read_text

        def read(path, *args, **kwargs):
            if path.name == "thread_siblings_list":
                return ",".join(map(str, groups[int(path.parent.parent.name[3:])]))
            return real_read(path, *args, **kwargs)

        def preflight(cores, environment):
            with patch.object(Path, "read_text", read):
                return support.run.check_physical_cores(cores, allowed)

        with patch.object(support.os, "sched_getaffinity", return_value=allowed), \
                patch.object(support.core_lease, "read_topology", return_value=topology), \
                patch.object(support.os, "uname", return_value=SimpleNamespace(release="6.9.0")), \
                patch.object(support.os, "pidfd_open", create=True), \
                patch.object(support.signal, "pidfd_send_signal", create=True), \
                patch.object(support, "lease_environment", return_value=self.environment), \
                patch.object(support, "_require_user_bus"), \
                patch.object(support.run, "cgroup_preflight", side_effect=preflight):
            case.run(result)
        self.assertIs(case.limits, original)
        return result

    def test_sibling_only_affinity_skips_before_proof_body(self):
        body = Mock()
        result = self.proof_case({0, 1}, {0: {"cpus": [0, 1]}}, body)
        self.assertEqual(len(result.skipped), 1)
        self.assertEqual(result.skipped[0][1], "integration requires 2 distinct allowed physical cores")
        self.assertEqual(result.errors, [])
        body.assert_not_called()

    def test_supported_topology_selects_distinct_allowed_threads(self):
        observed = []
        result = self.proof_case({1, 3}, {0: {"cpus": [0, 1]}, 2: {"cpus": [2, 3]}},
                                 lambda case: observed.append(case.limits))
        self.assertTrue(result.wasSuccessful(), result.errors)
        self.assertEqual(result.skipped, [])
        self.assertEqual(observed[0].physical_cores, (1, 3))
        self.assertEqual(observed[0].retained_budget, 12)

    def test_proof_body_assertion_is_not_reclassified_as_capability(self):
        result = self.proof_case({1, 3}, {0: {"cpus": [0, 1]}, 2: {"cpus": [2, 3]}},
                                 lambda case: case.fail("retained proof assertion"))
        self.assertEqual(len(result.failures), 1)
        self.assertEqual(result.skipped, [])

    def private_mount_case(self, body, record=None, error=None):
        class GuardedCase(unittest.TestCase):
            @support.requires_private_mounts
            def runTest(self):
                body(self)

        result = unittest.TestResult()
        completed = subprocess.CompletedProcess([], 0, stdout=json.dumps(record), stderr="")
        with patch.object(support.sys, "platform", "linux"), \
                patch.object(support.subprocess, "run", return_value=completed, side_effect=error):
            GuardedCase().run(result)
        return result

    def test_private_mount_permission_refusal_skips_before_body(self):
        body = Mock()
        result = self.private_mount_case(body, {"available": False, "stage": "unshare", "errno": errno.EPERM})
        self.assertEqual(len(result.skipped), 1)
        self.assertEqual(result.skipped[0][1], "private mount integration unavailable: unshare permission denied")
        self.assertEqual(result.errors, [])
        body.assert_not_called()

    def test_private_mount_unknown_probe_error_remains_error(self):
        for record in ({"available": False, "stage": "tmpfs-mount", "errno": errno.EIO},
                       {"available": 1}, {"available": False, "stage": "unknown", "errno": errno.EPERM}):
            with self.subTest(record=record):
                body = Mock()
                result = self.private_mount_case(body, record)
                self.assertEqual(len(result.errors), 1)
                self.assertEqual(result.skipped, [])
                body.assert_not_called()
        result = self.private_mount_case(Mock(), error=RuntimeError("unexpected namespace probe defect"))
        self.assertEqual(len(result.errors), 1)
        self.assertEqual(result.skipped, [])

    def test_private_mount_body_assertion_and_oserror_are_not_skipped(self):
        result = self.private_mount_case(lambda case: case.fail("retained namespace assertion"),
                                         {"available": True})
        self.assertEqual(len(result.failures), 1)
        self.assertEqual(result.skipped, [])
        def fail(case):
            raise OSError(errno.EIO, "body I/O error")
        result = self.private_mount_case(fail, {"available": True})
        self.assertEqual(len(result.errors), 1)
        self.assertEqual(result.skipped, [])

    @unittest.skipUnless(sys.platform == "linux", "Linux namespace capability probe")
    def test_real_namespace_refusal_is_a_named_skip(self):
        checkpoint = Path(support.__file__).resolve().parent / "checkpoint"
        code = r"""
import ctypes, errno, json, sys, unittest
sys.path.insert(0, sys.argv[1])
import proof_scratch_limit as scratch
import integration_support as support
library = ctypes.CDLL(str(scratch.LIBSECCOMP))
library.seccomp_init.argtypes = [ctypes.c_uint32]
library.seccomp_init.restype = ctypes.c_void_p
library.seccomp_syscall_resolve_name.argtypes = [ctypes.c_char_p]
library.seccomp_syscall_resolve_name.restype = ctypes.c_int
library.seccomp_rule_add.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int, ctypes.c_uint]
library.seccomp_rule_add.restype = ctypes.c_int
library.seccomp_load.argtypes = [ctypes.c_void_p]
library.seccomp_load.restype = ctypes.c_int
library.seccomp_release.argtypes = [ctypes.c_void_p]
context = library.seccomp_init(0x7fff0000)
assert context
try:
    number = library.seccomp_syscall_resolve_name(b"unshare")
    assert number >= 0
    assert library.seccomp_rule_add(context, 0x00050000 | errno.EPERM, number, 0) == 0
    assert library.seccomp_load(context) == 0
finally:
    library.seccomp_release(context)
body = []
class NamespaceCase(unittest.TestCase):
    @support.requires_private_mounts
    def runTest(self):
        body.append(True)
result = unittest.TestResult()
NamespaceCase().run(result)
print(json.dumps({"body": body, "errors": len(result.errors), "failures": len(result.failures),
                  "skipped": [reason for _, reason in result.skipped]}))
"""
        result = subprocess.run([sys.executable, "-c", code, str(checkpoint)],
                                cwd=Path(support.__file__).resolve().parent, capture_output=True, text=True,
                                check=True)
        self.assertEqual(json.loads(result.stdout), {
            "body": [], "errors": 0, "failures": 0,
            "skipped": ["private mount integration unavailable: unshare permission denied"]})


if __name__ == "__main__":
    unittest.main()
