(set-logic QF_UFBV)
(declare-fun f (Bool) (_ BitVec 2))(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (distinct (f p) (f q) (f r)))
(check-sat)
