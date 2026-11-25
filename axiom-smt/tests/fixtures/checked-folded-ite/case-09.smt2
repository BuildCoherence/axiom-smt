(declare-sort U0 0)
(declare-const a1 U0)
(assert (and false (= a1 (ite false a1 a1))))
(check-sat)
