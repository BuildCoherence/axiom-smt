(set-logic QF_UFBV)
(declare-fun P ((_ BitVec 2)) Bool)(declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))(assert (distinct (P x) (P y)))
(check-sat)
