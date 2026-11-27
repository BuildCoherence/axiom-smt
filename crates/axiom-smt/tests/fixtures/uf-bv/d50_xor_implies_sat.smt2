(set-logic QF_UFBV)
(declare-fun f (Bool) Bool)(declare-const p Bool)(declare-const q Bool)(assert (xor (f p) (f q)))(assert (=> (f p) (f (not q))))
(check-sat)
