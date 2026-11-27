(set-logic QF_UF)
(declare-sort U0 0)(declare-sort U1 0)(declare-const a1 U0)(declare-const a2 U0)(declare-const b4 U1)(declare-fun f9 (U1) U0)(declare-fun f10 (Bool U0) U1)(assert (or (= (f9 b4) a1) (= (f9 b4) a2)))(assert (not (= (f10 false a2) (f10 (not true) a2))))(check-sat)
