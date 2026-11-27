import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("dt_text", Path(__file__).with_name("dt_text.py"))
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class DatatypeEvidenceTests(unittest.TestCase):
    def test_generated_count_and_seed_are_reproducible(self):
        first = module.generated()
        self.assertEqual(first, module.generated())
        self.assertEqual(len(first[0]), 40)
        self.assertEqual(len(first[1]), 1500)
        self.assertEqual(len(set(first[0])), 40)
        self.assertEqual(sum(prefix.count("(declare-datatypes") for prefix in first[0]),280)

    def test_error_after_an_answer_is_not_agreement(self):
        self.assertEqual(module.solver_answer('sat\n(error "bad")', "", 0), "error")
        self.assertEqual(module.solver_answer("unsat\n", "", 0), "unsat")
        self.assertEqual(module.solver_answer("unsat\n", "error", 0), "error")
        self.assertEqual(module.solver_answer("", "", 137), "error")
        self.assertEqual(module.solver_answer("", "", 0), "no answer")
        self.assertEqual(module.solver_answer("sat\n(model (define-fun error () Bool true))", "", 0), "sat")


if __name__ == "__main__":
    unittest.main()
