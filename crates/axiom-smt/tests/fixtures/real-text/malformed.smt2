; Malformed forms the linear-Real reader refuses. The preamble declares the same
; symbols the reader test uses. Each form is listed with the reader's typed error
; kind in the trailing comment. A solver that accepts a form is a finding (see
; solver-notes.md).
(set-logic QF_UFLRA)
(declare-fun x () Real)
(declare-fun y () Real)
(declare-fun b () Bool)
(declare-fun f (Real) Real)
(declare-sort S 0)
(declare-fun s () S)

; unknown symbol
(q x) ; unknown
(z) ; unknown
(w y) ; unknown
(q b) ; unknown

; arity
(not) ; arity
(not b b) ; arity
(not b b b) ; arity
(=>) ; arity
(=> b) ; arity
(=> b b b) ; arity
(/) ; arity
(/ x) ; arity
(/ x x x) ; arity
(ite) ; arity
(ite b) ; arity
(ite b x) ; arity
(ite b x x x) ; arity
(+ ) ; arity
(+ x) ; arity
(* ) ; arity
(* x) ; arity
(-) ; arity
(<) ; arity
(< x) ; arity
(<= x) ; arity
(>) ; arity
(>= x) ; arity
(=) ; arity
(= x) ; arity
(distinct) ; arity
(and) ; arity
(and b) ; arity
(or) ; arity
(or b) ; arity
(xor b) ; arity
(f x y) ; arity

; sort mismatch
(and x b) ; sort
(or x x) ; sort
(not x) ; sort
(= b x) ; sort
(distinct b x) ; sort
(< b x) ; sort
(ite b x b) ; sort
(and s b) ; sort
(= s x) ; sort
(< s x) ; sort
(or x b) ; sort
(= b s) ; sort

; linearity
(* x y) ; linear-product
(* x y 2) ; linear-product
(/ x y) ; linear-divisor
(/ x 0) ; zero-divisor
(/ x (- 2 2)) ; zero-divisor

; outside the logic
(to_int x) ; outside
(abs x) ; outside
(div x y) ; outside
(mod x y) ; outside
(Int) ; outside
(forall (x Real) x) ; outside

; binder / let
(let ((a x) (a y)) a) ; duplicate-binder
(let a) ; malformed-let
