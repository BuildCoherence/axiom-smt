(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const x (_ BitVec 8))(assert (distinct (f ((_ rotate_left 3) x)) (f ((_ rotate_right 5) x))))
(check-sat)
