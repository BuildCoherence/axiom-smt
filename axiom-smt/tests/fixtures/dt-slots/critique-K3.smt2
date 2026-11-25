; Hole K, counterexample K3: an enumeration field of a record constructor hides list selectors
; outside step leaves. tl(nil) is unconstrained in SMT-LIB, but the reduction gives it N = 1 slots,
; so hd(nil), hd(tl(nil)) and hd(tl(tl(nil))) take at most two values there.
; Expected: sat (tl(nil) = [B, C], hd(nil) = A).
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B) (C))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (e E)))))
(declare-fun s0 () R)
(declare-fun s1 () R)
(declare-fun s2 () R)
(declare-fun s3 () R)
(assert (= (p s0) (cons A nil)))
(assert (= s1 (mk (p s0) (hd (tl (p s0))))))
(assert (= s2 (mk (p s0) (hd (tl (tl (p s0)))))))
(assert (= s3 (mk (p s0) (hd (tl (tl (tl (p s0))))))))
(assert (distinct (e s1) (e s2) (e s3)))
(check-sat)
(exit)
