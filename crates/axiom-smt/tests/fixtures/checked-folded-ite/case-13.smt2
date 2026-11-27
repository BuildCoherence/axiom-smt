(declare-sort U1 0)
(declare-const b6 U1)
(assert (not (not (= b6 (ite false b6 b6)))))
(check-sat)
