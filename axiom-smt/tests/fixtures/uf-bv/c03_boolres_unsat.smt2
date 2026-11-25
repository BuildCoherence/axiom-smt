(set-logic QF_UFBV)
(declare-fun P ((_ BitVec 4)) Bool)(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (and (P x) (not (P y)) (= x y)))
(check-sat)
