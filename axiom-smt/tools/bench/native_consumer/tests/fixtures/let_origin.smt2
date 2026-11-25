(declare-const p Bool)
(define-fun twin ((x Bool)) Bool (let ((a x)) (and a a)))
(assert (! (let ((q (twin p))) (or q (not q))) :named taut))
(check-sat)
