(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 65)) (_ BitVec 65))(declare-const x (_ BitVec 65))(assert (= (f x) (bvnot (_ bv0 65))))(assert (= (f (bvadd x (_ bv1 65))) (_ bv18446744073709551616 65)))
(check-sat)
