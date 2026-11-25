(set-logic QF_UFBV)
(declare-fun f (Bool) (_ BitVec 1))(declare-const p Bool)(declare-const q Bool)(assert (= p q))(assert (distinct (f p) (f q)))
(check-sat)
