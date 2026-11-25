"""Behavioral generation, lexical write-back and bounded reference checks."""

import argparse
import contextlib
import io
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import uf_bv_evidence as tool


class EvidenceTests(unittest.TestCase):
    def test_seeded_panel_covers_each_family_width_and_status(self):
        rows = tool.generate_problems(2000, seed=123)
        self.assertEqual(rows, tool.generate_problems(2000, seed=123))
        self.assertNotEqual(rows, tool.generate_problems(2000, seed=124))
        self.assertEqual(len(rows), 2000)
        self.assertEqual(len({row["script"] for row in rows}), 2000)
        self.assertEqual({row["width"] for row in rows}, set(tool.WIDTHS))
        self.assertEqual({row["family"] for row in rows}, set(tool.FAMILIES))
        for family in tool.FAMILIES:
            for width in tool.WIDTHS:
                selected = [row for row in rows if row["family"] == family and row["width"] == width]
                self.assertEqual({row["expected_hint"] for row in selected}, {"sat", "unsat"})
        for row in rows:
            parsed = tool.forms(row["script"])
            self.assertEqual(sum(tool.head(form) == "check-sat" for form in parsed), 1)
            self.assertTrue(any(tool.head(form) == "declare-fun" for form in parsed))
        self.assertTrue(any("(Bool (_ BitVec" in row["script"] for row in rows))
        self.assertTrue(any("(_ BitVec 1152)" in row["script"] for row in rows))

    def test_explicit_configuration_and_manifest_match_written_queries(self):
        with tempfile.TemporaryDirectory() as directory:
            args = argparse.Namespace(output=directory, count=7, seed=99, widths=[65])
            with contextlib.redirect_stdout(io.StringIO()):
                tool.generate(args)
            root = Path(directory)
            manifest = json.loads((root / "manifest.json").read_text())
            self.assertEqual((manifest["seed"], manifest["count"], manifest["widths"]), (99, 7, [65]))
            paths = (root / "problems.paths").read_text().splitlines()
            self.assertEqual(paths, [row["path"] for row in manifest["rows"]])
            for row in manifest["rows"]:
                data = Path(row["path"]).read_bytes()
                self.assertEqual(row["sha256"], tool.hashlib.sha256(data).hexdigest())
        for count, widths in [(0, [1]), (1, []), (1, [0])]:
            with self.assertRaises(ValueError):
                tool.generate_problems(count, widths=widths)

    def test_writeback_replaces_only_declarations_and_preserves_source_bytes(self):
        source = '; fake (declare-fun f () Bool) (check-sat)\n' \
                 '(set-info :source "fake (check-sat) ""(declare-const x Bool)""")\n' \
                 '(declare-const |x () ;| (_ BitVec 13))\n' \
                 '(declare-fun |f space| (Bool (_ BitVec 13)) Bool)\n' \
                 '(define-fun alias ((p (_ BitVec 13))) Bool (|f space| true p))\n' \
                 '(assert (alias |x () ;|)) ; keep assertion comment\n(check-sat\n)\n'
        model = '(define-fun |f space| ((b Bool) (n (_ BitVec 13))) Bool (ite b true false))\n' \
                '(define-fun |x () ;| () (_ BitVec 13) #b0000000000001)'
        expected = source.replace('(declare-const |x () ;| (_ BitVec 13))',
                                  '(define-fun |x () ;| () (_ BitVec 13) #b0000000000001)')
        expected = expected.replace('(declare-fun |f space| (Bool (_ BitVec 13)) Bool)',
                                    '(define-fun |f space| ((b Bool) (n (_ BitVec 13))) Bool (ite b true false))')
        self.assertEqual(tool.bind_model(source, model), expected)

    def test_comments_inside_replaced_declarations_survive(self):
        source = '(declare-fun f ; original declaration comment\n (Bool) Bool)(assert (f true))(check-sat)'
        model = '(define-fun f ((b Bool)) Bool true)'
        bound = tool.bind_model(source, model)
        self.assertIn('; original declaration comment\n', bound)
        self.assertEqual(bound, '; original declaration comment\n' + model + '(assert (f true))(check-sat)')

    def test_zero_arity_declared_function_and_quoted_simple_name_match(self):
        source = '(declare-fun |f| () Bool)(assert f)(check-sat)'
        model = '(define-fun f () Bool true)'
        self.assertEqual(tool.bind_model(source, model), model + '(assert f)(check-sat)')

    def test_both_common_model_wrappers_are_accepted(self):
        source = '(declare-const x Bool)(assert x)(check-sat)'
        definition = '(define-fun x () Bool true)'
        for model in [definition, '(model ' + definition + ')', '(' + definition + ')']:
            self.assertEqual(tool.bind_model(source, model), definition + '(assert x)(check-sat)')

    def test_missing_duplicate_extra_and_wrong_signature_definitions_are_rejected(self):
        source = '(declare-fun f (Bool (_ BitVec 65)) (_ BitVec 1))(check-sat)'
        valid = '(define-fun f ((b Bool) (x (_ BitVec 65))) (_ BitVec 1) #b0)'
        models = ['', valid + valid, '(define-fun other () Bool true)',
                  '(define-fun f ((b Bool)) (_ BitVec 1) #b0)',
                  '(define-fun f ((b Bool) (x (_ BitVec 64))) (_ BitVec 1) #b0)',
                  '(define-fun f ((b Bool) (x (_ BitVec 65))) (_ BitVec 2) #b00)',
                  '(define-fun f ((b Bool) (b (_ BitVec 65))) (_ BitVec 1) #b0)']
        for model in models:
            with self.subTest(model=model), self.assertRaises(ValueError):
                tool.bind_model(source, model)

    def test_only_live_checks_count_and_incremental_queries_are_rejected(self):
        for source in ['; (check-sat)\n', '(echo "(check-sat)")', '(check-sat)(check-sat)',
                       '(push 1)(check-sat)', '(check-sat-assuming ())(check-sat)']:
            with self.subTest(source=source), self.assertRaises(ValueError):
                tool.bind_model(source, '')
        source = '(declare-const |(check-sat)| Bool)(assert |(check-sat)|)(check-sat)'
        definition = '(define-fun |(check-sat)| () Bool true)'
        self.assertEqual(tool.bind_model(source, definition),
                         definition + '(assert |(check-sat)|)(check-sat)')

    def test_unterminated_and_unbalanced_syntax_is_rejected(self):
        for source in ['(check-sat', '(check-sat))', '(echo "unterminated)',
                       '(declare-const |unterminated Bool)', 'sat']:
            with self.subTest(source=source), self.assertRaises(ValueError):
                tool.forms(source)

    def test_declared_status_ignores_comment_and_string_decoys(self):
        script = '; (set-info :status unsat)\n(set-info :source "(set-info :status unsat)")\n(set-info :status sat)(check-sat)'
        self.assertEqual(tool.declared_status(script), 'sat')
        self.assertIsNone(tool.declared_status('; (set-info :status sat)\n(check-sat)'))
        self.assertEqual(tool.declared_status('(set-info :status unknown)(check-sat)'), 'unknown')

    def test_scanner_is_iterative_for_deep_terms(self):
        text = '(assert ' + '(not ' * 2500 + 'true' + ')' * 2500 + ')(check-sat)'
        self.assertEqual([tool.head(form) for form in tool.forms(text)], ['assert', 'check-sat'])

    def test_bounded_reference_keeps_literal_arguments(self):
        command = tool.bounded(['solver with spaces', 'value;$(literal)'], 120)
        self.assertEqual(command[-2:], ['solver with spaces', 'value;$(literal)'])
        self.assertEqual(command[4:8], ['timeout', '-s', '9', '120'])
        self.assertIn('ulimit -v 16000000', command[2])

    def test_solver_paths_use_explicit_flags_or_environment(self):
        args = argparse.Namespace(cvc5='explicit cvc5', z3=None)
        with mock.patch.dict(os.environ, {'AXIOM_BENCH_Z3': 'environment z3'}, clear=True):
            self.assertEqual(tool.solver_paths(args), {'cvc5': 'explicit cvc5', 'z3': 'environment z3'})
        with mock.patch.dict(os.environ, {}, clear=True), self.assertRaises(ValueError):
            tool.solver_paths(args)

    def test_confirmation_failure_retains_exact_bound_query_and_result(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            query, model = root / 'query.smt2', root / 'model.smt2'
            query.write_text('(declare-const x Bool)(assert x)(check-sat)')
            model.write_text('(define-fun x () Bool true)')
            args = argparse.Namespace(query=str(query), model=str(model), output=str(root / 'out'), cvc5='first', z3='second')
            with mock.patch.object(tool, 'reference', side_effect=[{'answer': 'sat'}, {'answer': 'unsat'}]), \
                 contextlib.redirect_stdout(io.StringIO()), self.assertRaises(RuntimeError):
                tool.confirm_model(args)
            self.assertEqual((root / 'out/bound.smt2').read_text(), '(define-fun x () Bool true)(assert x)(check-sat)')
            self.assertFalse(json.loads((root / 'out/model-results.json').read_text())['confirmed'])


if __name__ == '__main__':
    unittest.main()
