(set-logic QF_UFBV)
(declare-fun P ((_ BitVec 1)) Bool)(declare-const x (_ BitVec 1))(declare-const y (_ BitVec 1))(declare-const z (_ BitVec 1))(assert (P x))(assert (not (P y)))(assert (distinct (P z) (P x)))(assert (distinct (P z) (P y)))
(check-sat)
