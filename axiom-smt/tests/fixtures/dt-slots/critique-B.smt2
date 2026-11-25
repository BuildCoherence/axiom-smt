; DT-SLOTS-1 critique, counterexample B (blocksworld-shaped, so dtbw2-logs/rewrite.py accepts it).
; Hole 3 (S7): a cons outside a step leaf overflows the slots. cons shifts right and drops the last cell, so with
; N = 1 (stack A (left s)) truncates to [A] and equals (left s) in the reduced query.
; Expected answer: sat. Census: admitted, N = 1.
; The reduced query (rewrite.py, uf arm, N = 1) is unsat under z3.
(set-logic QF_DT)
(declare-datatypes ((Blk 0)) (((A))))
(declare-datatypes ((Tower 0)) (((stack (top Blk) (rest Tower)) (empty))))
(declare-datatypes ((Record_left_center_right 0)) (((Record_left_center_right (left Tower) (center Tower) (right Tower)))))
(declare-datatypes ((Act 0)) (((go) (stay))))
(declare-fun s () Record_left_center_right)
(assert (= (left s) (stack A empty)))
(assert (= (center s) empty))
(assert (= (right s) empty))
(assert (not (= (left s) (stack A (left s)))))
(check-sat)
(exit)
