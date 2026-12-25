"""Build and verify all eight release receipts. `ci_checks.py weekly` runs this; the usual suite builds three."""

import unittest

import test_build_receipt


class AllBuildsTests(test_build_receipt.BuildReceiptTests):
    combinations = test_build_receipt.ALL_BUILDS


def load_tests(loader, tests, pattern):
    return unittest.TestSuite(map(AllBuildsTests, (
        "test_builds_verify_from_fresh_checkout", "test_only_cli_binaries_are_linked_with_the_linker_script")))
