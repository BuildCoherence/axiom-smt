; DT-SLOTS-1 critique, counterexample H.
; Hole 2 (S6): a step reads its own next state through an alias. s1 = step(u) and (= u s1), so the guard and leaves
; of s1's step read s1 itself; acyclicity is checked on record variables only. The separate chain t0 -> t1 supplies
; N = 1. An idle step lets u hold any value.
; Expected answer: sat ((q u) = [A, A]). Census: admitted, N = 1.
; The reduced query is unsat.
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (q L)))))
(declare-datatypes ((Act 0)) (((mv) (idle))))
(declare-fun t0 () R)
(declare-fun c0 () Act)
(declare-fun c1 () Act)
(declare-fun u () R)
(declare-fun b () Bool)
(assert (= (p t0) (cons A nil)))
(assert (= (q t0) nil))
(declare-fun t1 () R)
(assert (ite (and (= c0 mv) ((_ is cons) (p t0))) (= (p t1) (tl (p t0))) (= (p t1) (p t0))))
(assert (ite (and (= c0 mv) ((_ is cons) (p t0))) (= (q t1) (cons (hd (p t0)) (q t0))) (= (q t1) (q t0))))
(declare-fun s1 () R)
(assert (ite (and (= c1 mv) ((_ is cons) (p u))) (= (p s1) (tl (p u))) (= (p s1) (p u))))
(assert (ite (and (= c1 mv) ((_ is cons) (p u))) (= (q s1) (cons (hd (p u)) (q u))) (= (q s1) (q u))))
(assert (= u s1))
(assert (or b (= (q u) (cons A (cons A nil)))))
(assert (not b))
(check-sat)
(exit)
