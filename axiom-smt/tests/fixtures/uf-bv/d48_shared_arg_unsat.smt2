(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4) (_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (distinct (f x x) (f y y)))(assert (= x y))
(check-sat)
