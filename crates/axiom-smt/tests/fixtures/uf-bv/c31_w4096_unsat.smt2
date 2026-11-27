(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4096)) (_ BitVec 1))(declare-const x (_ BitVec 4096))(declare-const y (_ BitVec 4096))(assert (= x (bvnot (bvnot y))))(assert (distinct (f x) (f y)))
(check-sat)
