(set-logic QF_UFBV)
(declare-fun f (Bool) (_ BitVec 2))(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (distinct (f (bvult x y)) (f (bvugt y x))))
(check-sat)
