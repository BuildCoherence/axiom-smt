(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(define-fun g ((a (_ BitVec 4))) (_ BitVec 4) (f (bvadd a #x1)))(declare-const x (_ BitVec 4))(assert (distinct (g x) (f (bvadd #x1 x))))
(check-sat)
