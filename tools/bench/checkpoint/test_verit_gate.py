#!/usr/bin/env python3
"""Behavioral fixtures for veriT's flat Alethe file gate."""

from dataclasses import replace
import hashlib
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import alethe_gate
from alethe_gate import GateLimits, SourcePin, gate_file, verify_file_evidence


DIRECT_SOURCE = b"""(set-logic QF_UF)
(declare-sort U 0)
(declare-fun c () U)
(declare-fun p (U) Bool)
(assert (p c))
(assert (not (p c)))
(check-sat)
(exit)
"""
DIRECT_PROOF = b"""(assume h1 (not (! (p c) :named @p_1)))
(assume h2 @p_1)
(step t3 (cl) :rule th_resolution :premises (h1 h2))
"""
LET_SOURCE = b"""(set-logic QF_UF)
(declare-sort U 0)
(declare-fun c () U)
(declare-fun p (U) Bool)
(assert (let ((?v_0 (p c))) (and ?v_0 (not ?v_0))))
(check-sat)
(exit)
"""
LET_PROOF = b"""(assume h1 (! (let ((?v_0 (! (p c) :named @p_2))) (! (and ?v_0 (! (not ?v_0) :named @p_4)) :named @p_6)) :named @p_1))
(anchor :step t2 :args ((:= (?v_0 Bool) @p_2)))
(step t2.t1 (cl (! (= ?v_0 @p_2) :named @p_3)) :rule refl)
(step t2.t2 (cl @p_3) :rule refl)
(step t2.t3 (cl (= @p_4 (! (not @p_2) :named @p_5))) :rule cong :premises (t2.t2))
(step t2.t4 (cl (= @p_6 (! (and @p_2 @p_5) :named @p_7))) :rule cong :premises (t2.t1 t2.t3))
(step t2 (cl (! (= @p_1 @p_7) :named @p_8)) :rule let)
(step t3 (cl (not @p_8) (not @p_1) @p_7) :rule equiv_pos2)
(step t4 (cl @p_7) :rule th_resolution :premises (h1 t2 t3))
(step t5 (cl (! (= @p_7 false) :named @p_9)) :rule and_simplify)
(step t6 (cl (not @p_9) (not @p_7) false) :rule equiv_pos2)
(step t7 (cl false) :rule th_resolution :premises (t4 t5 t6))
(step t8 (cl (not false)) :rule false)
(step t9 (cl) :rule resolution :premises (t7 t8))
"""
EQUALITY_SOURCE = b"""(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun d () U)
(declare-fun f (U U) U)
(assert (let ((?ab (= a b)) (?cd (= c d)))
  (and ?ab (= (= a b) (= c d)) (= (f a b) (f c d)) ?cd)))
(check-sat)
(exit)
"""
EQUALITY_PROOF = b"""(assume h1 (let ((?ab (= b a)) (?cd (= d c))) (and ?ab (= (= d c) (= b a)) (= (f c d) (f a b)) ?cd)))
(step t0 (cl) :rule th_resolution :premises (h1))
"""


class VeriTGateTest(unittest.TestCase):
    def files(self, source=DIRECT_SOURCE, proof=DIRECT_PROOF):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        source_path = Path(directory.name) / "original.smt2"
        proof_path = Path(directory.name) / "proof.alethe"
        source_path.write_bytes(source)
        proof_path.write_bytes(proof)
        pin = SourcePin(hashlib.sha256(source).hexdigest(), len(source))
        return source_path, proof_path, pin

    def test_pinned_producer_proofs_and_replay(self):
        for source, proof, counts in ((DIRECT_SOURCE, DIRECT_PROOF, (3, 1, 2)),
                                      (LET_SOURCE, LET_PROOF, (14, 12, 1))):
            with self.subTest(source=source):
                original, checked, pin = self.files(source, proof)
                evidence = gate_file(checked, original, source_pin=pin)
                self.assertEqual(evidence.schema, "axiom-verit-alethe-gate-v1")
                self.assertEqual((evidence.commands, evidence.steps, evidence.top_assumptions),
                                 counts)
                self.assertEqual(evidence.proof_sha256, hashlib.sha256(proof).hexdigest())
                verify_file_evidence(checked, original, evidence, source_pin=pin)

    def test_equality_orientation_and_structural_source_binding(self):
        original, checked, pin = self.files(EQUALITY_SOURCE, EQUALITY_PROOF)
        evidence = gate_file(checked, original, source_pin=pin)
        self.assertEqual((evidence.commands, evidence.steps, evidence.top_assumptions),
                         (2, 1, 1))
        verify_file_evidence(checked, original, evidence, source_pin=pin)

        changed_assumptions = (
            (EQUALITY_PROOF.replace(b"(= b a)", b"(= c a)"), "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(= b a)", b"(= a a)"), "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(f c d) (f a b)", b"(f c d) (f b a)"),
             "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(and ?ab (= (= d c) (= b a))",
                                    b"(and (= (= d c) (= b a)) ?ab"),
             "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(and ?ab", b"(and"), "top-level assumption"),
            (EQUALITY_PROOF.replace(b"?cd)))", b"?cd ?cd)))"), "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(= b a)", b"(= b a c)"), "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(assume h1", b"(assume h0 true)\n(assume h1"),
             "top-level assumption"),
            (EQUALITY_PROOF.replace(b"(and ?ab", b"(! (and ?ab").replace(
                b"?cd)))", b"?cd) :unreviewed x)))"), "unreviewed term annotation"),
        )
        for proof, error in changed_assumptions:
            with self.subTest(proof=proof):
                checked.write_bytes(proof)
                with self.assertRaisesRegex(ValueError, error):
                    gate_file(checked, original, source_pin=pin)

        checked.write_bytes(EQUALITY_PROOF)
        with self.assertRaisesRegex(ValueError, "source SHA-256 pin"):
            gate_file(checked, original,
                      source_pin=SourcePin("0" * 64, len(EQUALITY_SOURCE)))

    def test_nary_equality_retains_operand_order(self):
        source = EQUALITY_SOURCE.replace(b"(assert (let", b"(assert (= a b c))\n(assert (let")
        proof = b"""(assume h1 (= a b c))
(step t0 (cl) :rule th_resolution :premises (h1))
"""
        original, checked, pin = self.files(source, proof)
        gate_file(checked, original, source_pin=pin)
        checked.write_bytes(proof.replace(b"(= a b c)", b"(= c b a)"))
        with self.assertRaisesRegex(ValueError, "top-level assumption"):
            gate_file(checked, original, source_pin=pin)

    def test_rejects_invalid_commands_and_framing(self):
        variants = (
            DIRECT_PROOF.replace(b":rule th_resolution", b":rule hole"),
            DIRECT_PROOF.replace(b":rule th_resolution", b":rule unknown_rule"),
            DIRECT_PROOF.replace(b"(assume h2 @p_1)", b"(assume h2 @p_2)"),
            DIRECT_PROOF.replace(b"(assume h2 @p_1)", b"(assume h2 (! (p c) :named @p_1))"),
            DIRECT_PROOF.replace(b"(assume h2 @p_1)", b"(assume h1 @p_1)"),
            DIRECT_PROOF.replace(b":premises (h1 h2)", b":premises (h1 missing)"),
            DIRECT_PROOF.replace(b"(step t3 (cl)", b"(step t3 (cl (p c))"),
            DIRECT_PROOF[:-2],
            DIRECT_PROOF + b"sat\n",
            DIRECT_PROOF + b"(step x (cl) :rule true)\n",
            DIRECT_PROOF + b"(set-option :produce-proofs true)\n",
            DIRECT_PROOF.replace(b"(assume h2 @p_1)", b"(declare-fun h2 () Bool)"),
            DIRECT_PROOF.replace(b"(assume h2 @p_1)", b"(assume h2\n @p_1)"),
            DIRECT_PROOF.replace(b"(assume h2 @p_1)",
                                 b"(assume h2 @p_1) (assume h3 @p_1)"),
            DIRECT_PROOF.replace(b"(assume h2 @p_1)\n", b"(assume h2 @p_1)"),
            DIRECT_PROOF.rstrip(b"\n"),
            b"(\n" + DIRECT_PROOF + b")\n",
        )
        for proof in variants:
            with self.subTest(proof=proof):
                original, checked, pin = self.files(proof=proof)
                with self.assertRaises(ValueError):
                    gate_file(checked, original, source_pin=pin)

    def test_rejects_late_malformed_command(self):
        prefix = DIRECT_PROOF.split(b"(step t3", 1)[0]
        middle = b"".join(
            f"(step t{number} (cl @p_1) :rule true)\n".encode()
            for number in range(1000)
        )
        for suffix in (b"(step bad (cl) :rule hole)\n",
                       b"(step bad (cl) :rule th_resolution :premises (missing))\n",
                       b"(step bad (cl) :rule th_resolution :premises (h1 h2)\n"):
            with self.subTest(suffix=suffix):
                original, checked, pin = self.files(proof=prefix + middle + suffix)
                with self.assertRaises(ValueError):
                    gate_file(checked, original, source_pin=pin)

    def test_source_binding_anchor_and_caps(self):
        original, checked, pin = self.files(LET_SOURCE, LET_PROOF)
        for proof in (
            LET_PROOF.replace(b"(step t2 (cl", b"(step other (cl"),
            LET_PROOF.replace(b":rule let)", b":rule hole)"),
            LET_PROOF.replace(b"(step t9 (cl)", b"(step t9 (cl @p_7)"),
            LET_PROOF.replace(b":premises (t7 t8)", b":premises (t2.t1 t8)"),
        ):
            with self.subTest(proof=proof):
                checked.write_bytes(proof)
                with self.assertRaises(ValueError):
                    gate_file(checked, original, source_pin=pin)
        checked.write_bytes(LET_PROOF)
        original.write_bytes(LET_SOURCE.replace(b"(and ?v_0 (not ?v_0))", b"(and ?v_0 ?v_0)"))
        with self.assertRaises(ValueError):
            gate_file(checked, original, source_pin=pin)
        original.write_bytes(LET_SOURCE)
        altered = LET_SOURCE.replace(b"(and ?v_0 (not ?v_0))", b"(and ?v_0 ?v_0)")
        original.write_bytes(altered)
        changed_pin = SourcePin(hashlib.sha256(altered).hexdigest(), len(altered))
        with self.assertRaisesRegex(ValueError, "top-level assumption"):
            gate_file(checked, original, source_pin=changed_pin)
        original.write_bytes(LET_SOURCE)
        for limits in (GateLimits(proof_bytes=100), GateLimits(raw_and_proof_bytes=100),
                       GateLimits(command_bytes=30), GateLimits(commands=3),
                       GateLimits(nodes=10), GateLimits(dag_nodes=5),
                       GateLimits(dag_visits=5),
                       GateLimits(source_bytes=100), GateLimits(depth=2)):
            with self.subTest(limits=limits):
                with self.assertRaises(ValueError):
                    gate_file(checked, original, source_pin=pin, limits=limits)

    def test_tamper_replay_and_path_races(self):
        original, checked, pin = self.files()
        evidence = gate_file(checked, original, source_pin=pin)
        checked.write_bytes(DIRECT_PROOF.replace(b"th_resolution", b"hole"))
        with self.assertRaises(ValueError):
            verify_file_evidence(checked, original, evidence, source_pin=pin)
        checked.write_bytes(DIRECT_PROOF)
        with self.assertRaises(ValueError):
            verify_file_evidence(checked, original, replace(evidence, commands=4), source_pin=pin)
        for target in (original, checked):
            replacement = target.with_name(target.name + ".replacement")
            replacement.write_bytes(target.read_bytes())
            validate = alethe_gate._validate_proof

            def swap_after_open(*args, **kwargs):
                os.replace(replacement, target)
                return validate(*args, **kwargs)

            with patch.object(alethe_gate, "_validate_proof", side_effect=swap_after_open):
                with self.assertRaisesRegex(ValueError, "changed"):
                    gate_file(checked, original, source_pin=pin)

    def test_hardlink_symlink_path_swaps(self):
        for target_name in ("source", "proof"):
            with self.subTest(target=target_name):
                original, checked, pin = self.files()
                target = original if target_name == "source" else checked
                original_inode = target.stat().st_ino
                hardlink = target.with_name(target.name + ".hardlink")
                symlink = target.with_name(target.name + ".symlink")
                os.link(target, hardlink)
                symlink.symlink_to(hardlink)
                validate = alethe_gate._validate_proof

                def swap_after_open(*args, **kwargs):
                    os.replace(symlink, target)
                    self.assertTrue(target.is_symlink())
                    self.assertEqual(target.stat().st_ino, original_inode)
                    return validate(*args, **kwargs)

                with patch.object(alethe_gate, "_validate_proof", side_effect=swap_after_open):
                    with self.assertRaisesRegex(ValueError, "changed"):
                        gate_file(checked, original, source_pin=pin)

    def test_absolute_deadline(self):
        original, checked, pin = self.files()
        with patch.object(alethe_gate.time, "monotonic", return_value=2501):
            with self.assertRaises(TimeoutError):
                gate_file(checked, original, source_pin=pin, deadline=2501)

    def test_nonregular_inputs(self):
        original, checked, pin = self.files()
        special = original.with_name("special")
        os.mkfifo(special)
        for source, proof in ((original, special), (special, checked)):
            with self.subTest(source=source, proof=proof):
                with self.assertRaisesRegex(ValueError, "regular file"):
                    gate_file(proof, source, source_pin=pin)
        symlink = original.with_name("symlink")
        symlink.symlink_to(original)
        for source, proof in ((original, symlink), (symlink, checked)):
            with self.subTest(source=source, proof=proof):
                with self.assertRaises(OSError):
                    gate_file(proof, source, source_pin=pin)


if __name__ == "__main__":
    unittest.main()
