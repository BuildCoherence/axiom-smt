(declare-sort U0 0)
(declare-const a1 U0)
(assert (and (= (ite false a1 a1) a1) false))
(check-sat)
