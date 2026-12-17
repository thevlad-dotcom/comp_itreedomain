From General Require Export StateProbPrec.
From Stdlib Require Import Lra.

Local Open Scope R_scope.

Section Derived.

Variable S : Type.

(* basic properties of prec and pequiv *)

Lemma prec_eq (X : Type) (m m' : T S X) : m = m' -> prec m m'.
Proof.
intros ->.
apply prec_refl.
Qed.

Lemma pequiv_refl (X : Type) (m : T S X) : pequiv m m.
Proof.
split; apply prec_refl.
Qed.

Lemma pequiv_eq (X : Type) (m m' : T S X) : m = m' -> pequiv m m'.
Proof.
intros ->.
apply pequiv_refl.
Qed.

Lemma pequiv_sym (X : Type) (m m' : T S X) : pequiv m m' -> pequiv m' m.
Proof.
intros [H1 H2].
split; assumption.
Qed.

Lemma pequiv_trans (X : Type) (m1 m2 m3 : T S X) :
pequiv m1 m2 -> pequiv m2 m3 -> pequiv m1 m3.
Proof.
intros [H12 H21] [H23 H32].
split; eapply prec_trans; eassumption.
Qed.

Lemma pequiv_prec (X : Type) (m m' : T S X) : pequiv m m' -> prec m m'.
Proof.
intros [H _].
exact H.
Qed.

Lemma ax_pequiv (X : Type) (m m' : T S X) : ax m m' -> pequiv m m'.
Proof.
intro H.
split; [apply prec_ax | apply prec_ax_rev]; exact H.
Qed.

Lemma pequiv_bind (X Y : Type) (m m' : T S Y) (f f' : Y -> T S X) :
pequiv m m' -> (forall y, pequiv (f y) (f' y)) ->
pequiv (do y <- m; f y) (do y <- m'; f' y).
Proof.
intros [Hm Hm'] Hf.
split; apply prec_bind; try assumption; intro y; apply (Hf y).
Qed.

Lemma choice_prec (X : Type) (p : Bounded 0 1) (x x' y y' : T S X) :
prec x x' -> prec y y' -> prec (choice p x y) (choice p x' y').
Proof.
intros Hx Hy.
apply prec_bind; [apply prec_refl | ].
intros [ | ]; assumption.
Qed.

Lemma choice_pequiv (X : Type) (p : Bounded 0 1) (x x' y y' : T S X) :
pequiv x x' -> pequiv y y' -> pequiv (choice p x y) (choice p x' y').
Proof.
intros [Hx Hx'] [Hy Hy'].
split; apply choice_prec; assumption.
Qed.

Lemma choice_val (X : Type) (p p' : Bounded 0 1) (x y : T S X) :
bounded_val p = bounded_val p' -> choice p x y = choice p' x y.
Proof.
intro H.
apply bounded_equal in H.
now subst.
Qed.

(* the pairs of the barycentric algebra, with real side conditions *)

Lemma B1 (X : Type) (p : Bounded 0 1) (x y : T S X) :
bounded_val p = 1 -> pequiv (choice p x y) x.
Proof.
intro H.
rewrite (choice_val X p pr_1 x y) by (cbn [pr_1 bounded_val]; exact H).
apply ax_pequiv, ax_B1.
Qed.

Lemma B2 (X : Type) (p : Bounded 0 1) (x : T S X) : pequiv (choice p x x) x.
Proof.
apply ax_pequiv, ax_B2.
Qed.

Lemma SC (X : Type) (p p' : Bounded 0 1) (x y : T S X) :
bounded_val p' = 1 - p -> pequiv (choice p x y) (choice p' y x).
Proof.
intro H.
rewrite (choice_val X p' (pr_opp p) y x)
 by (cbn [pr_opp bounded_val]; exact H).
apply ax_pequiv, ax_SC.
Qed.

Lemma C0 (X : Type) (p : Bounded 0 1) (x y : T S X) :
bounded_val p = 0 -> pequiv (choice p x y) y.
Proof.
intro H.
eapply pequiv_trans.
- apply SC with (p' := pr_opp p).
  reflexivity.
- apply B1.
  cbn [pr_opp bounded_val].
  lra.
Qed.

Lemma SA (X : Type) (p r q w : Bounded 0 1) (x y z : T S X) :
p < 1 -> r < 1 -> bounded_val w = p * r -> q * (1 - w) = r - w ->
pequiv (choice r (choice p x y) z) (choice w x (choice q y z)).
Proof.
intros Hp Hr Hw Hq.
rewrite (choice_val X w (pr_mult p r) x (choice q y z))
 by (cbn [pr_mult bounded_val]; exact Hw).
apply ax_pequiv, ax_SA; [exact Hp | exact Hr | ].
rewrite <- Hw.
exact Hq.
Qed.

Lemma div_bounds (x y : R) : 0 <= x -> x <= y -> 0 < y -> 0 <= x / y <= 1.
Proof.
intros Hx Hxy Hy.
split.
- unfold Rdiv.
  apply Rmult_le_pos; [exact Hx | ].
  left.
  apply Rinv_0_lt_compat, Hy.
- apply Rmult_le_reg_r with (r := y); [exact Hy | ].
  unfold Rdiv.
  rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l; [exact Hxy | lra].
Qed.

(* the first identity of the proof of Lemma 4 *)
Lemma I1 (X : Type) (a b w : Bounded 0 1) (c R : T S X) :
a < 1 -> bounded_val w = a + (1 - a) * b ->
pequiv (choice a c (choice b c R)) (choice w c R).
Proof.
intros Ha Hw.
destruct a as [a [Ha0 Ha1]], b as [b [Hb0 Hb1]], w as [w [Hw0 Hw1]].
cbn [bounded_val] in *.
destruct (Req_EM_T b 0) as [Hb | Hb].
- (* b = 0 *)
  eapply pequiv_trans.
  + apply choice_pequiv; [apply pequiv_refl | ].
    apply C0.
    cbn [bounded_val].
    exact Hb.
  + apply pequiv_eq, choice_val.
    cbn [bounded_val].
    subst b.
    lra.
- destruct (Req_EM_T b 1) as [Hb' | Hb'].
  + (* b = 1 *)
    eapply pequiv_trans.
    * apply choice_pequiv; [apply pequiv_refl | ].
      apply B1.
      cbn [bounded_val].
      exact Hb'.
    * eapply pequiv_trans; [apply B2 | ].
      apply pequiv_sym, B1.
      cbn [bounded_val].
      subst b.
      lra.
  + (* 0 < b < 1 *)
    assert (Hwpos : 0 < w) by nra.
    assert (Hwlt : w < 1) by nra.
    assert (Hp : 0 <= a / w <= 1) by (apply div_bounds; nra).
    set (p := {| bounded_val := a / w; bounded_prop := Hp |} : Bounded 0 1).
    eapply pequiv_trans.
    * apply pequiv_sym.
      apply SA with (p := p) (r := {| bounded_val := w; bounded_prop := conj Hw0 Hw1 |}).
      -- cbn [p bounded_val].
         apply Rmult_lt_reg_r with (r := w); [exact Hwpos | ].
         field_simplify; [nra | lra].
      -- cbn [bounded_val].
         exact Hwlt.
      -- cbn [p bounded_val].
         field.
         lra.
      -- cbn [bounded_val].
         lra.
    * apply choice_pequiv; [ | apply pequiv_refl].
      apply B2.
Qed.

(* the second identity of the proof of Lemma 4 *)
Lemma I2 (X : Type) (p w1 w2 w p' : Bounded 0 1) (c r1 r2 : T S X) :
0 < p < 1 -> w1 < 1 -> w2 < 1 ->
bounded_val w = p * w1 + (1 - p) * w2 ->
p' * (1 - w) = p * (1 - w1) ->
pequiv (choice p (choice w1 c r1) (choice w2 c r2))
       (choice w c (choice p' r1 r2)).
Proof.
intros Hp Hw1 Hw2 Hw Hp'.
destruct p as [p [Hp0 Hp1]], w1 as [w1 [Hw10 Hw11]],
 w2 as [w2 [Hw20 Hw21]], w as [w [Hw0 Hw1']], p' as [p' [Hp'0 Hp'1]].
cbn [bounded_val] in *.
(* a = w1 p *)
assert (Ha : 0 <= w1 * p <= 1) by nra.
set (a := {| bounded_val := w1 * p; bounded_prop := Ha |} : Bounded 0 1).
assert (Ha1 : w1 * p < 1) by nra.
(* q1 = p (1 - w1) / (1 - a) *)
assert (Hq1 : 0 <= p * (1 - w1) / (1 - w1 * p) <= 1)
 by (apply div_bounds; nra).
set (q1 := {| bounded_val := _; bounded_prop := Hq1 |} : Bounded 0 1).
(* nq1 = 1 - q1 *)
set (nq1 := pr_opp q1).
assert (Hnq1 : bounded_val nq1 = (1 - p) / (1 - w1 * p)).
{ cbn [nq1 q1 pr_opp bounded_val].
  field.
  lra. }
assert (Hnq1lt : bounded_val nq1 < 1).
{ rewrite Hnq1.
  apply Rmult_lt_reg_r with (r := 1 - w1 * p); [lra | ].
  field_simplify; nra. }
(* b2 = w2 nq1 *)
assert (Hb2 : 0 <= w2 * nq1 <= 1).
{ destruct nq1 as [v Hv].
  cbn [bounded_val].
  nra. }
set (b2 := {| bounded_val := _; bounded_prop := Hb2 |} : Bounded 0 1).
(* the chain *)
eapply pequiv_trans.
{ apply SA with (p := {| bounded_val := w1; bounded_prop := conj Hw10 Hw11 |})
            (r := {| bounded_val := p; bounded_prop := conj Hp0 Hp1 |})
            (q := q1) (w := a);
   cbn [a q1 bounded_val].
  - exact Hw1.
  - lra.
  - reflexivity.
  - field.
    lra. }
eapply pequiv_trans.
{ apply choice_pequiv; [apply pequiv_refl | ].
  apply SC with (p' := nq1).
  reflexivity. }
eapply pequiv_trans.
{ apply choice_pequiv; [apply pequiv_refl | ].
  apply SA with (p := {| bounded_val := w2; bounded_prop := conj Hw20 Hw21 |})
            (r := nq1)
            (q := pr_opp {| bounded_val := p'; bounded_prop := conj Hp'0 Hp'1 |})
            (w := b2);
   cbn [b2 pr_opp bounded_val].
  - exact Hw2.
  - exact Hnq1lt.
  - reflexivity.
  - assert (Hv : bounded_val nq1 * (1 - w1 * p) = 1 - p)
     by (rewrite Hnq1; field; lra).
    apply Rmult_eq_reg_r with (r := 1 - w1 * p); [ | lra].
    replace ((1 - p') * (1 - w2 * nq1) * (1 - w1 * p))
     with ((1 - p') * ((1 - w1 * p) - w2 * (nq1 * (1 - w1 * p)))) by ring.
    replace ((nq1 - w2 * nq1) * (1 - w1 * p))
     with (nq1 * (1 - w1 * p) - w2 * (nq1 * (1 - w1 * p))) by ring.
    rewrite Hv.
    rewrite Hw in Hp'.
    lra. }
eapply pequiv_trans.
{ apply I1 with (w := {| bounded_val := w; bounded_prop := conj Hw0 Hw1' |});
   cbn [a b2 bounded_val].
  - exact Ha1.
  - rewrite Hw, Hnq1.
    field.
    lra. }
apply choice_pequiv; [apply pequiv_refl | ].
apply SC.
cbn [pr_opp bounded_val].
ring.
Qed.

(* Lemma 2 *)

Lemma lemma2 (X : Type) (m : T S X) : pequiv m (do s <- pget; pput s;; m).
Proof.
apply pequiv_trans with (m2 := ret (itree_monad (E S)) tt;; m).
{ apply pequiv_eq.
  symmetry.
  apply (ret_left (itree_monad (E S))). }
apply pequiv_trans with (m2 := (do s <- pget; pput s);; m).
{ apply pequiv_bind; [ | intro; apply pequiv_refl].
  apply pequiv_sym, ax_pequiv, ax_S3. }
apply pequiv_eq.
apply (bind_assoc (itree_monad (E S))).
Qed.

Lemma lemma2_prec (X : Type) (m m' : T S X) :
(forall s, prec (pput s;; m) (pput s;; m')) -> prec m m'.
Proof.
intro H.
eapply prec_trans; [apply pequiv_prec, lemma2 | ].
eapply prec_trans; [ | apply pequiv_prec, pequiv_sym, lemma2].
apply prec_bind; [apply prec_refl | exact H].
Qed.

End Derived.
