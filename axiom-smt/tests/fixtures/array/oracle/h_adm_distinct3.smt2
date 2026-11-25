(set-logic QF_UF)
(set-info
 :smt-lib-version
 2.6)
(set-info
 :status
 sat)
(declare-sort Idx 0)
(declare-sort Elem 0)
(declare-sort __Ary0 0)
(declare-fun __w0 () Idx)
(declare-fun __w1 () Idx)
(declare-fun __w2 () Idx)
(declare-fun i () Idx)
(declare-fun e1 () Elem)
(declare-fun a () __Ary0)
(declare-fun b () __Ary0)
(declare-fun c () __Ary0)
(declare-fun sel_0 (__Ary0 Idx) Elem)
(declare-fun sto_0 (__Ary0 Idx Elem) __Ary0)
(assert
 (and
 (distinct
 a
 b
 c)
 (=
 (sel_0
 a
 i)
 e1)
 (=
 (sel_0
 b
 i)
 e1)
 (=
 (sel_0
 c
 i)
 e1)))
(assert
 (or
 (=
 a
 b)
 (not
 (=
 (sel_0
 a
 __w0)
 (sel_0
 b
 __w0)))))
(assert
 (or
 (=
 a
 c)
 (not
 (=
 (sel_0
 a
 __w1)
 (sel_0
 c
 __w1)))))
(assert
 (or
 (=
 b
 c)
 (not
 (=
 (sel_0
 b
 __w2)
 (sel_0
 c
 __w2)))))
(check-sat)
(exit)
