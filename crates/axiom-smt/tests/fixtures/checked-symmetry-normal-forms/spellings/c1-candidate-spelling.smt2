(declare-sort U0 0)(declare-const a1 U0)(declare-const a2 U0)(declare-const a3 U0)(declare-const p10 Bool)(declare-const q Bool)(declare-fun f11 (Bool U0) U0)(declare-fun g (U0) U0)(declare-fun P (U0) Bool)
(assert (or (= (g (g a1)) a3) (= (g (g a1)) a2)))
(assert (or (= (f11 (not (not p10)) a1) a3) (= (f11 p10 a1) a2)))
(check-sat)
