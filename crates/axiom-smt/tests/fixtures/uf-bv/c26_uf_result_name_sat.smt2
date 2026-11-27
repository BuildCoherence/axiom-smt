(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const uf-result (_ BitVec 4))(assert (distinct (f uf-result) uf-result))(assert (= (f uf-result) (bvadd uf-result #x1)))
(check-sat)
