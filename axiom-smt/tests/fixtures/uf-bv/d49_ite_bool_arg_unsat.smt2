(set-logic QF_UFBV)
(declare-fun f (Bool (_ BitVec 2)) (_ BitVec 2))(declare-const p Bool)(declare-const q Bool)(declare-const a (_ BitVec 2))(assert (= p q))(assert (distinct (f (ite p q (not q)) a) (f true a)))
(check-sat)
