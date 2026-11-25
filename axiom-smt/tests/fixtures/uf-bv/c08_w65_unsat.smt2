(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 65)) (_ BitVec 65))(declare-const x (_ BitVec 65))(declare-const y (_ BitVec 65))(assert (= (bvsub x y) (_ bv0 65)))(assert (distinct (f x) (f y)))
(check-sat)
