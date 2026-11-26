import os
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
                 refusal: RuntimeError | None = None) -> unittest.TestResult:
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


if __name__ == "__main__":
    unittest.main()
