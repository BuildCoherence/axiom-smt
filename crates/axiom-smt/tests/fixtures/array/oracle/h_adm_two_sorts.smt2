(set-logic QF_UF)
(set-info
 :smt-lib-version
 2.6)
(set-info
 :status
 sat)
(declare-sort Idx 0)
(declare-sort Idx2 0)
(declare-sort Elem 0)
(declare-sort __Ary0 0)
(declare-sort __Ary1 0)
(declare-fun i () Idx)
(declare-fun j () Idx2)
(declare-fun e1 () Elem)
(declare-fun e2 () Elem)
(declare-fun a () __Ary0)
(declare-fun b () __Ary1)
(declare-fun sel_0 (__Ary0 Idx) Elem)
(declare-fun sto_0 (__Ary0 Idx Elem) __Ary0)
(declare-fun sel_1 (__Ary1 Idx2) Elem)
(declare-fun sto_1 (__Ary1 Idx2 Elem) __Ary1)
(assert
 (and
 (=
 (sel_0
 a
 i)
 e1)
 (=
 (sel_1
 b
 j)
 e2)
 (not
 (=
 e1
 e2))))
(check-sat)
(exit)
