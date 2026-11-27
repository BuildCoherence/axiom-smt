(set-logic QF_UFBV)
(declare-fun P ((_ BitVec 1)) Bool)(declare-fun Q (Bool) (_ BitVec 1))(declare-const p Bool)(assert (P (Q p)))(assert (not (P (Q (not p)))))(assert (= (Q true) (Q false)))
(check-sat)
