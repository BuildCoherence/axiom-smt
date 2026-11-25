(set-logic QF_UFBV)
(declare-fun f (Bool Bool) Bool)(declare-const p Bool)(declare-const q Bool)(assert (= p (not q)))(assert (not (= (f p q) (f (not q) (not p)))))
(check-sat)
