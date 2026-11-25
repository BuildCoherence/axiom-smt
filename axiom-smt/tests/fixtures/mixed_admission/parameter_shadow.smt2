(set-logic QF_UFBVLIA)
(define-fun g ((false Bool)) Bool false)
(assert (g true))
(check-sat)
