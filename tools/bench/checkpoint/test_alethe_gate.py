#!/usr/bin/env python3
"""Behavioral fixtures for the bounded Alethe gate."""

import hashlib
from dataclasses import replace
import os
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

import alethe_gate
from alethe_gate import GateLimits, SourcePin, gate, gate_file, verify_evidence


BOOL_SOURCE = b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n"
BOOL_PROOF = b"(\n(assume a0 p)\n(assume a1 (not p))\n(step t0 (cl) :rule resolution :premises (a0 a1))\n)\n"
UF_SOURCE = b"""(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun p (U) Bool)
(assert (= a b))
(assert (p a))
(assert (not (p b)))
(check-sat)
"""
UF_PROOF = b"""(
(assume a0 (= a b))
(assume a1 (p a))
(assume a2 (not (p b)))
(step t0 (cl (not (= (p a) (p b))) (not (p a)) (p b)) :rule equiv_pos2)
(step t1 (cl (= (p a) (p b))) :rule cong :premises (a0))
(step t2 (cl (p b)) :rule resolution :premises (t0 t1 a1))
(step t3 (cl) :rule resolution :premises (a2 t2))
)
"""


class AletheGateTest(unittest.TestCase):
    def run_gate(self, source=BOOL_SOURCE, proof=BOOL_PROOF, raw=None, pin=None, limits=None):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        root = Path(self.directory.name)
        source_path = root / "source.smt2"
        raw_path = root / "producer.stdout"
        proof_path = root / "proof.alethe"
        source_path.write_bytes(source)
        raw_path.write_bytes(raw if raw is not None else b"unsat\n" + proof)
        if pin is None:
            pin = SourcePin(hashlib.sha256(source).hexdigest(), len(source))
        return (gate(raw_path, source_path, proof_path, source_pin=pin,
                     limits=limits or GateLimits()), raw_path, source_path, proof_path)

    def test_valid_bool_and_uf(self):
        for source, proof, expected in ((BOOL_SOURCE, BOOL_PROOF, 3),
                                        (UF_SOURCE, UF_PROOF, 7)):
            with self.subTest(expected=expected):
                evidence, raw, original, checked = self.run_gate(source, proof)
                self.assertEqual(evidence.commands, expected)
                self.assertEqual(evidence.proof_sha256, hashlib.sha256(proof).hexdigest())
                self.assertEqual(checked.read_bytes(), proof)
                verify_evidence(raw, original, checked, evidence,
                                source_pin=SourcePin(evidence.source_sha256, evidence.source_bytes))

    def test_outer_proof_accepts_flipped_binary_equality(self):
        source = b"""(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(assert (= a b))
(assert (not (= a b)))
(check-sat)
"""
        proof = b"""(
(assume a0 (= b a))
(assume a1 (not (= a b)))
(step t0 (cl) :rule resolution :premises (a0 a1))
)
"""
        evidence, raw, original, checked = self.run_gate(source, proof)
        self.assertEqual(evidence.top_assumptions, 2)
        verify_evidence(raw, original, checked, evidence,
                        source_pin=SourcePin(evidence.source_sha256, evidence.source_bytes))
        for original_source, original_proof in (
            (source, proof.replace(b"(= b a)", b"(|=| b a)")),
            (source.replace(b"(= a b)", b"(|=| a b)"), proof),
        ):
            with self.subTest(quoted_equality=original_source != source):
                self.run_gate(original_source, original_proof)
        with self.assertRaisesRegex(ValueError, "top-level assumption"):
            self.run_gate(source, proof.replace(b"(= b a)", b"(= a a)"))

    def test_unique_named_sharing(self):
        source = b"(declare-fun p () Bool)\n(assert p)\n(assert (and p p))\n(assert (not p))\n"
        proof = b"""(
(assume a0 (! p :named @p_1))
(assume a1 (and @p_1 @p_1))
(assume a2 (not p))
(step t0 (cl) :rule resolution :premises (a0 a2))
)
"""
        evidence, _, _, _ = self.run_gate(source, proof)
        self.assertEqual(evidence.top_assumptions, 3)
        for bad in (
            proof.replace(b"(assume a0 (! p :named @p_1))\n", b"(assume a0 p)\n"),
            proof.replace(b"(and @p_1 @p_1)", b"(and (! p :named @p_1) p)"),
            proof.replace(b":named @p_1)", b":named @p_1 :ignored x)"),
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    self.run_gate(source, bad)

    def test_quoted_named_term_alias_must_be_defined(self):
        source = b"(declare-fun p () Bool)\n(assert p)\n(assert (not p))\n"
        proof = b"""(
(assume a0 p)
(assume a1 (not p))
(step bogus (cl |@p_999|) :rule true)
(step t0 (cl) :rule resolution :premises (a0 a1))
)
"""
        with self.assertRaisesRegex(ValueError, "undefined named term"):
            self.run_gate(source, proof)
        defined = proof.replace(b"(assume a0 p)", b"(assume a0 (! p :named |@p_999|))")
        evidence, _, _, _ = self.run_gate(source, defined)
        self.assertEqual(evidence.steps, 2)

    def test_source_binding_and_lexical_let(self):
        source = b"(declare-fun p () Bool)\n(assert p)\n(assert (let ((?x p)) (let ((?x (not ?x))) ?x)))\n"
        evidence, _, _, _ = self.run_gate(source, BOOL_PROOF)
        self.assertEqual(evidence.top_assumptions, 2)
        with self.assertRaisesRegex(ValueError, "top-level assumption"):
            self.run_gate(source.replace(b"(assert p)", b"(assert true)"), BOOL_PROOF)
        with self.assertRaisesRegex(ValueError, "source SHA-256 pin"):
            self.run_gate(source, BOOL_PROOF, pin=SourcePin("0" * 64, len(source)))

    def test_rejected_rules_and_attributes(self):
        for rule in (b"hole", b"lia_generic", b"rare_rewrite", b"trust", b"unknown_rule"):
            with self.subTest(rule=rule):
                with self.assertRaisesRegex(ValueError, "unapproved Alethe rule"):
                    self.run_gate(proof=BOOL_PROOF.replace(b":rule resolution", b":rule " + rule))
        variants = (
            BOOL_PROOF.replace(b":premises (a0 a1)", b":premises (a0 a1) :mystery (p)"),
            BOOL_PROOF.replace(b":premises (a0 a1)", b":premises (a0 a1) :premises (a0)"),
            BOOL_PROOF.replace(b"(assume a0 p)", b"(assume a0 p :secret true)"),
            BOOL_PROOF.replace(b"(assume a0 p)", b"(assume a0 (! p :secret true))"),
            BOOL_PROOF.replace(b"(assume a0 p)", b"(assume a0 p) (set-option :x true)"),
        )
        for proof in variants:
            with self.subTest(proof=proof):
                with self.assertRaises(ValueError):
                    self.run_gate(proof=proof)

    def test_final_command_and_scope(self):
        earlier_empty = BOOL_PROOF.replace(
            b"(step t0 (cl) :rule resolution :premises (a0 a1))",
            b"(step t0 (cl) :rule resolution :premises (a0 a1))\n"
            b"(step t1 (cl p) :rule true)")
        with self.assertRaisesRegex(ValueError, "final top-level"):
            self.run_gate(proof=earlier_empty)
        local = b"""(
(assume a0 p)
(anchor :step t0)
(assume h0 q)
(step t0 (cl q) :rule subproof :discharge (h0))
(step t1 (cl) :rule resolution :premises (a0 t0))
)
"""
        evidence, _, _, _ = self.run_gate(proof=local)
        self.assertEqual(evidence.top_assumptions, 1)
        for proof in (
            local.replace(b":premises (a0 t0)", b":premises (h0 t0)"),
            local.replace(b":discharge (h0)", b":discharge (a0)"),
            local.replace(b"(step t0 (cl q)", b"(step tX (cl q)"),
        ):
            with self.subTest(proof=proof):
                with self.assertRaises(ValueError):
                    self.run_gate(proof=proof)
        with self.assertRaisesRegex(ValueError, "final top-level"):
            self.run_gate(proof=local.replace(b"(step t1 (cl) :rule resolution :premises (a0 t0))\n", b""))

    def test_malformed_output_and_comments(self):
        for raw in (
            b"sat\n" + BOOL_PROOF,
            b"unsat\nunsat\n" + BOOL_PROOF,
            b"unsat\n" + BOOL_PROOF + b"(step x (cl) :rule true)",
            b"unsat\n" + BOOL_PROOF[:-2],
            b"unsat\n( (assume a0 \"unclosed) )",
            b"unsat\n" + BOOL_PROOF + b"sat\n",
        ):
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError):
                    self.run_gate(raw=raw)
        proof = BOOL_PROOF.replace(b"(assume a0 p)", b"; hole lia_generic rare_rewrite :rule\n(assume a0 p)")
        evidence, _, _, checked = self.run_gate(proof=proof)
        self.assertEqual(checked.read_bytes(), proof)
        self.assertEqual(evidence.steps, 1)

    def test_tamper_and_caps(self):
        evidence, raw, original, checked = self.run_gate()
        checked.write_bytes(checked.read_bytes().replace(b"resolution", b"resolutioX"))
        with self.assertRaisesRegex(ValueError, "evidence changed"):
            verify_evidence(raw, original, checked, evidence,
                            source_pin=SourcePin(evidence.source_sha256, evidence.source_bytes))
        fabricated = replace(evidence, proof_sha256=hashlib.sha256(checked.read_bytes()).hexdigest())
        with self.assertRaisesRegex(ValueError, "evidence changed"):
            verify_evidence(raw, original, checked, fabricated,
                            source_pin=SourcePin(evidence.source_sha256, evidence.source_bytes))
        evidence, raw, original, checked = self.run_gate()
        original.write_bytes(original.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "evidence changed"):
            verify_evidence(raw, original, checked, evidence,
                            source_pin=SourcePin(evidence.source_sha256, evidence.source_bytes))
        combined = len(b"unsat\n" + BOOL_PROOF) + len(BOOL_PROOF) - 1
        for limits in (GateLimits(raw_bytes=20), GateLimits(proof_bytes=20),
                       GateLimits(raw_and_proof_bytes=combined),
                       GateLimits(command_bytes=20), GateLimits(commands=2),
                       GateLimits(nodes=5), GateLimits(source_dag_nodes=2),
                       GateLimits(source_bytes=20), GateLimits(depth=1)):
            with self.subTest(limits=limits):
                with self.assertRaises(ValueError):
                    self.run_gate(limits=limits)

    def test_absolute_deadline_on_extraction_and_replay(self):
        evidence, raw, original, checked = self.run_gate()
        pin = SourcePin(evidence.source_sha256, evidence.source_bytes)
        with patch.object(alethe_gate.time, "monotonic", return_value=2500.5):
            verify_evidence(raw, original, checked, evidence,
                            source_pin=pin, deadline=2501)
        with patch.object(alethe_gate.time, "monotonic", return_value=2501):
            with self.assertRaises(TimeoutError):
                verify_evidence(raw, original, checked, evidence,
                                source_pin=pin, deadline=2501)
            late_proof = checked.with_name("late.alethe")
            with self.assertRaises(TimeoutError):
                gate(raw, original, late_proof, source_pin=pin, deadline=2501)
            self.assertFalse(late_proof.exists())

    def test_source_path_swap_during_replay(self):
        evidence, raw, original, checked = self.run_gate()
        replacement = original.with_name("replacement.smt2")
        replacement.write_bytes(original.read_bytes())
        scan = alethe_gate._scan_raw

        def swap_after_source_read(*args):
            os.replace(replacement, original)
            return scan(*args)

        with patch.object(alethe_gate, "_scan_raw", side_effect=swap_after_source_read):
            with self.assertRaisesRegex(ValueError, "evidence changed"):
                verify_evidence(raw, original, checked, evidence,
                                source_pin=SourcePin(evidence.source_sha256, evidence.source_bytes))

    def test_raw_and_proof_path_swap_during_replay(self):
        bad = BOOL_PROOF.replace(b":rule resolution", b":rule hole")
        for target_name in ("raw", "proof"):
            with self.subTest(target=target_name):
                evidence, raw, original, checked = self.run_gate()
                target = raw if target_name == "raw" else checked
                replacement = target.with_name("replacement")
                replacement.write_bytes(b"unsat\n" + bad if target_name == "raw" else bad)
                scan = alethe_gate._scan_raw

                def swap_after_open(*args):
                    os.replace(replacement, target)
                    return scan(*args)

                with patch.object(alethe_gate, "_scan_raw", side_effect=swap_after_open):
                    with self.assertRaisesRegex(ValueError, "evidence changed"):
                        verify_evidence(raw, original, checked, evidence,
                                        source_pin=SourcePin(evidence.source_sha256,
                                                             evidence.source_bytes))

    def test_forged_replay_still_rejects_bad_proof(self):
        variants = (
            BOOL_PROOF.replace(b":rule resolution", b":rule hole"),
            BOOL_PROOF.replace(b"(step t0 (cl)", b"(step t0 (cl p)"),
        )
        for bad in variants:
            with self.subTest(bad=bad):
                evidence, raw, original, checked = self.run_gate()
                changed_raw = b"unsat\n" + bad
                raw.write_bytes(changed_raw)
                checked.write_bytes(bad)
                forged = replace(evidence,
                                 raw_sha256=hashlib.sha256(changed_raw).hexdigest(),
                                 raw_bytes=len(changed_raw),
                                 proof_sha256=hashlib.sha256(bad).hexdigest(),
                                 proof_bytes=len(bad))
                with self.assertRaises(ValueError):
                    verify_evidence(raw, original, checked, forged,
                                    source_pin=SourcePin(evidence.source_sha256,
                                                         evidence.source_bytes))

    def test_named_source_and_quoted_alias_in_flat_gate(self):
        source = b"""(set-logic QF_UF)
(declare-fun |p| () Bool)
(assert (! |p| :named |hyp1|))
(assert (! (not p) :named hyp2))
(check-sat)
"""
        proof = b"""(assume hyp1 p)
(assume |hyp2| (not |p|))
(step t0 (cl) :rule resolution :premises (|hyp1| hyp2))
"""
        with tempfile.TemporaryDirectory() as directory:
            original = Path(directory) / "original.smt2"
            checked = Path(directory) / "proof.alethe"
            original.write_bytes(source)
            pin = SourcePin(hashlib.sha256(source).hexdigest(), len(source))
            checked.write_bytes(proof)
            self.assertEqual(gate_file(checked, original, source_pin=pin).top_assumptions, 2)
            for bad in (
                proof.replace(b"(assume hyp1 p)", b"(assume other p)"),
                proof.replace(b"(assume hyp1 p)", b"(assume hyp1 (not p))"),
                proof.replace(b"(step t0", b"(step hyp1"),
                proof.replace(b"(assume |hyp2|", b"(assume hyp1"),
            ):
                with self.subTest(proof=bad):
                    checked.write_bytes(bad)
                    with self.assertRaises(ValueError):
                        gate_file(checked, original, source_pin=pin)

    def test_source_names_parallel_let_and_rejections(self):
        def parse(raw, limits=GateLimits(), deadline=None):
            pin = SourcePin(hashlib.sha256(raw).hexdigest(), len(raw))
            return alethe_gate._parse_source(raw, pin, limits,
                                             time.monotonic() + 5 if deadline is None else deadline)

        named = b"(declare-fun p () Bool)(assert (! p :named foo))(assert (! foo :named bar))"
        premises, dag = parse(named)
        self.assertEqual(premises.named["foo"], premises.named["bar"])
        self.assertEqual(len(premises), 2)
        parallel = b"(declare-fun x () Bool)(declare-fun y () Bool)(assert (let ((x y) (z x)) z))"
        premises, dag = parse(parallel)
        self.assertIn(dag.ids[("atom", "x")], premises.unnamed)
        for raw in (
            b"(assert (! true :named foo))(assert (! false :named |foo|))",
            b"(declare-fun foo () Bool)(assert (! true :named |foo|))",
            b"(assert (! true :named foo))(declare-fun |foo| () Bool)",
            b"(assert foo)(assert (! true :named foo))",
            b"(assert (! ?open :named foo))",
            b"(assert (! true :named foo :weight 1))",
            b"(assert (not (! true :named foo)))",
            b"(assert (! true :named |unclosed))",
            b"(assert (! true :named |bad\\escape|))",
            b"(assert true); comment\n)",
            b"(assert true ; unfinished",
        ):
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError):
                    parse(raw)
        self.assertEqual(len(parse(b"; (ignored\n(assert true) ; )\n")[0]), 1)
        self.assertEqual(len(parse(b"(assert true)",
                                   GateLimits(dag_nodes=1, dag_visits=1))[0]), 1)
        nested = b"(assert " + b"(not " * 12 + b"true" + b")" * 12 + b")"
        for limits in (
            GateLimits(source_bytes=len(nested) - 1),
            GateLimits(source_depth=8),
            GateLimits(source_command_nodes=8),
            GateLimits(source_command_bytes=len(nested) - 1),
            GateLimits(source_dag_nodes=3),
            GateLimits(source_dag_visits=3),
        ):
            with self.subTest(limits=limits):
                with self.assertRaises(ValueError):
                    parse(nested, limits)
        with self.assertRaises(TimeoutError):
            parse(nested, deadline=time.monotonic() - 1)
        deep = b"(assert " + b"(not " * 4300 + b"true" + b")" * 4300 + b")"
        self.assertEqual(len(parse(deep)[0]), 1)
        for raw in (deep[:-1], deep + b")"):
            with self.subTest(tail=raw[-12:]):
                with self.assertRaises(ValueError):
                    parse(raw)


if __name__ == "__main__":
    unittest.main()
