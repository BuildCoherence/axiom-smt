; DT-SLOTS-1 critique, counterexample D (blocksworld-shaped, so dtbw2-logs/rewrite.py accepts it).
; Hole 2 (S6): a step reads its own next state through a copy. s1 = step(s0) and (= s1 s0) put each field of s0 in
; the class s1's step defines, so s0 counts as defined although nothing bounds it; acyclicity is checked on record
; variables only. The separate chain t0 -> t1 supplies N = 1. An idle step lets s0 hold any tower.
; Expected answer: sat (left s0 = [A, A]). Census: admitted, N = 1.
; The reduced query (rewrite.py, uf arm, N = 1) is unsat under z3.
(set-logic QF_DT)
(declare-datatypes ((Blk 0)) (((A))))
(declare-datatypes ((Tower 0)) (((stack (top Blk) (rest Tower)) (empty))))
(declare-datatypes ((Record_left_center_right 0)) (((Record_left_center_right (left Tower) (center Tower) (right Tower)))))
(declare-datatypes ((Act 0)) (((go) (stay))))
(declare-fun t0 () Record_left_center_right)
(declare-fun c0 () Act)
(assert (= (left t0) (stack A empty)))
(assert (= (center t0) empty))
(assert (= (right t0) empty))
(declare-fun t1 () Record_left_center_right)
(assert (ite (and (= c0 go) ((_ is stack) (left t0))) (= (left t1) (rest (left t0))) (= (left t1) (left t0))))
(assert (ite (and (= c0 go) ((_ is stack) (left t0))) (= (center t1) (stack (top (left t0)) (center t0))) (= (center t1) (center t0))))
(assert (ite (and (= c0 go) ((_ is stack) (left t0))) (= (right t1) (right t0)) (= (right t1) (right t0))))
(declare-fun s0 () Record_left_center_right)
(declare-fun c1 () Act)
(declare-fun s1 () Record_left_center_right)
(assert (ite (and (= c1 go) ((_ is stack) (left s0))) (= (left s1) (rest (left s0))) (= (left s1) (left s0))))
(assert (ite (and (= c1 go) ((_ is stack) (left s0))) (= (center s1) (stack (top (left s0)) (center s0))) (= (center s1) (center s0))))
(assert (ite (and (= c1 go) ((_ is stack) (left s0))) (= (right s1) (right s0)) (= (right s1) (right s0))))
(assert (= s1 s0))
(assert (not (= (left s0) empty)))
(assert (not (= (left s0) (stack A empty))))
(check-sat)
(exit)
