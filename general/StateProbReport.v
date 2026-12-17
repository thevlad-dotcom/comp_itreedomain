From General Require Export StateProbDerived.
From Stdlib Require Import Lra.

Local Open Scope R_scope.

Section Report.

Variable S : Type.

(* derived rules *)

Lemma lub_congr (X : Type) (D1 D2 : Setof (T S X)) :
is_directed D1 -> is_directed D2 ->
(forall m1, member D1 m1 -> exists m2, member D2 m2 /\ pequiv m1 m2) ->
(forall m2, member D2 m2 -> exists m1, member D1 m1 /\ pequiv m2 m1) ->
pequiv (lub D1) (lub D2).
Proof.
intros Hd1 Hd2 H12 H21.
split.
- apply prec_lub; [exact Hd1 | ].
  intros m1 Hm1.
  destruct (H12 m1 Hm1) as (m2 & Hm2 & He).
  eapply prec_trans; [apply pequiv_prec; apply He | ].
  apply lemma1.
  apply (lub_is_lub _ Hd2).
  exact Hm2.
- apply prec_lub; [exact Hd2 | ].
  intros m2 Hm2.
  destruct (H21 m2 Hm2) as (m1 & Hm1 & He).
  eapply prec_trans; [apply pequiv_prec; apply He | ].
  apply lemma1.
  apply (lub_is_lub _ Hd1).
  exact Hm1.
Qed.

Lemma flip_choice (X : Type) (p : Bounded 0 1) (g : bool -> T S X) :
do b <- pflip p; g b = choice p (g true) (g false).
Proof.
unfold choice.
f_equal.
extensionality b.
now destruct b.
Qed.

Lemma pflip_choice (p : Bounded 0 1) :
pflip p = choice p (ret (itree_monad (E S)) true) (ret _ false).
Proof.
rewrite <- flip_choice.
symmetry.
apply (ret_right (itree_monad (E S))).
Qed.

Lemma flip_ignored (X : Type) (p : Bounded 0 1) (x : T S X) :
pequiv (pflip p;; x) x.
Proof.
rewrite (flip_choice X p (fun _ => x)).
apply B2.
Qed.

(* the associativity pair of the report *)
Lemma assoc_report (X : Type) (p q r s : Bounded 0 1) (x y z : T S X) :
bounded_val p = r * s -> 1 - s = (1 - p) * (1 - q) ->
pequiv (choice p x (choice q y z)) (choice s (choice r x y) z).
Proof.
intros Hp Hs.
assert (Hpb := bounded_prop p).
assert (Hqb := bounded_prop q).
assert (Hrb := bounded_prop r).
assert (Hsb := bounded_prop s).
destruct (Req_EM_T s 1) as [Hs1 | Hs1].
- (* s = 1 *)
  eapply pequiv_trans; [ | apply pequiv_sym; apply B1; apply Hs1].
  destruct (Req_EM_T p 1) as [Hp1 | Hp1].
  + eapply pequiv_trans; [apply B1; apply Hp1 | ].
    apply pequiv_sym; apply B1.
    rewrite Hs1 in Hp.
    lra.
  + assert (Hq1 : bounded_val q = 1).
    { rewrite Hs1 in Hs.
      assert (H : (1 - p) * (1 - q) = 0) by lra.
      apply Rmult_integral in H.
      lra. }
    eapply pequiv_trans.
    * apply choice_pequiv; [apply pequiv_refl | apply B1; apply Hq1].
    * apply pequiv_eq; apply choice_val.
      rewrite Hp, Hs1.
      ring.
- destruct (Req_EM_T r 1) as [Hr1 | Hr1].
  + (* r = 1 *)
    assert (Hq0 : bounded_val q = 0).
    { rewrite Hr1 in Hp.
      assert (H : (1 - s) * q = 0) by nra.
      apply Rmult_integral in H.
      lra. }
    eapply pequiv_trans.
    * apply choice_pequiv; [apply pequiv_refl | apply C0; apply Hq0].
    * eapply pequiv_trans; [ | apply choice_pequiv;
       [apply pequiv_sym; apply B1; apply Hr1 | apply pequiv_refl] ].
      apply pequiv_eq; apply choice_val.
      rewrite Hp, Hr1.
      ring.
  + (* r < 1 and s < 1 *)
    apply pequiv_sym; apply SA; lra.
Qed.

(* the commutation of two flips *)
Lemma entropic (X : Type) (p q : Bounded 0 1) (a b c d : T S X) :
pequiv (choice p (choice q a b) (choice q c d))
       (choice q (choice p a c) (choice p b d)).
Proof.
assert (Hpb := bounded_prop p).
assert (Hqb := bounded_prop q).
destruct (Req_EM_T p 1) as [Hp1 | Hp1].
{ eapply pequiv_trans; [apply B1; apply Hp1 | ].
  apply pequiv_sym; apply choice_pequiv; apply B1; apply Hp1. }
destruct (Req_EM_T p 0) as [Hp0 | Hp0].
{ eapply pequiv_trans; [apply C0; apply Hp0 | ].
  apply pequiv_sym; apply choice_pequiv; apply C0; apply Hp0. }
destruct (Req_EM_T q 1) as [Hq1 | Hq1].
{ eapply pequiv_trans; [apply choice_pequiv; apply B1; apply Hq1 | ].
  apply pequiv_sym; apply B1; apply Hq1. }
destruct (Req_EM_T q 0) as [Hq0 | Hq0].
{ eapply pequiv_trans; [apply choice_pequiv; apply C0; apply Hq0 | ].
  apply pequiv_sym; apply C0; apply Hq0. }
destruct p as [p Hp], q as [q Hq].
cbn [bounded_val] in *.
assert (Hp' : 0 < p < 1) by lra.
assert (Hq' : 0 < q < 1) by lra.
assert (Hpq : 0 < 1 - p * q) by nra.
(* w = p q *)
assert (Hw : 0 <= p * q <= 1) by nra.
set (w := {| bounded_val := _; bounded_prop := Hw |} : Bounded 0 1).
(* u = p (1 - q) / (1 - p q) and v = q (1 - p) / (1 - p q) *)
assert (Hu : 0 <= p * (1 - q) / (1 - p * q) <= 1)
 by (apply div_bounds; nra).
set (u := {| bounded_val := _; bounded_prop := Hu |} : Bounded 0 1).
assert (Hv : 0 <= q * (1 - p) / (1 - p * q) <= 1)
 by (apply div_bounds; nra).
set (v := {| bounded_val := _; bounded_prop := Hv |} : Bounded 0 1).
assert (Hu0 : 0 < bounded_val u < 1).
{ cbn [u bounded_val].
  split.
  - apply Rdiv_lt_0_compat; nra.
  - apply Rmult_lt_reg_r with (r := 1 - p * q); [lra | ].
    field_simplify; nra. }
(* beta = u + q (1 - u) and alpha = u / beta *)
assert (Hbeta : 0 <= u + q * (1 - u) <= 1) by nra.
set (beta := {| bounded_val := _; bounded_prop := Hbeta |} : Bounded 0 1).
assert (Hbeta0 : 0 < bounded_val beta < 1) by (cbn [beta bounded_val]; nra).
assert (Halpha : 0 <= u / beta <= 1)
 by (apply div_bounds; cbn [beta bounded_val]; nra).
set (alpha := {| bounded_val := _; bounded_prop := Halpha |} : Bounded 0 1).
assert (Halpha0 : 0 < bounded_val alpha < 1).
{ cbn [alpha bounded_val].
  split.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_lt_reg_r with (r := bounded_val beta); [lra | ].
    field_simplify; [ | lra].
    cbn [beta bounded_val].
    nra. }
assert (Huv : q * (1 - u) = v).
{ cbn [u v bounded_val].
  field.
  lra. }
(* L = choice p (choice q a b) (choice q c d) *)
eapply pequiv_trans.
{ apply SA with
   (p := {| bounded_val := q; bounded_prop := Hq |})
   (r := {| bounded_val := p; bounded_prop := Hp |}) (q := u) (w := w);
   cbn [u w bounded_val].
  - lra.
  - lra.
  - ring.
  - field.
    lra. }
eapply pequiv_trans; [ | apply pequiv_sym].
2:{ apply SA with
   (p := {| bounded_val := p; bounded_prop := Hp |})
   (r := {| bounded_val := q; bounded_prop := Hq |}) (q := v) (w := w);
   cbn [v w bounded_val].
  - lra.
  - lra.
  - ring.
  - field.
    lra. }
apply choice_pequiv; [apply pequiv_refl | ].
(* choice u b (choice q c d) to choice v c (choice p b d) *)
eapply pequiv_trans.
{ apply pequiv_sym.
  apply SA with (p := alpha) (r := beta)
   (q := {| bounded_val := q; bounded_prop := Hq |}) (w := u).
  - exact (proj2 Halpha0).
  - exact (proj2 Hbeta0).
  - cbn [alpha beta bounded_val].
    field.
    cbn [beta bounded_val] in Hbeta0.
    lra.
  - cbn [beta bounded_val].
    ring. }
eapply pequiv_trans.
{ apply choice_pequiv; [ | apply pequiv_refl].
  apply SC with (p' := pr_opp alpha).
  reflexivity. }
assert (Hab : bounded_val alpha * bounded_val beta = bounded_val u).
{ cbn [alpha bounded_val].
  field.
  lra. }
assert (Hbv : bounded_val beta = u + q * (1 - u)) by reflexivity.
assert (Hpv : p * (1 - v) = u).
{ cbn [u v bounded_val].
  field.
  lra. }
apply SA.
- cbn [pr_opp bounded_val].
  lra.
- exact (proj2 Hbeta0).
- cbn [pr_opp bounded_val].
  lra.
- cbn [bounded_val].
  lra.
Qed.

(* the steps of the report, through the injections *)

Lemma inl_bind (X Y : Type) (m : itree_monad (stateT_effect S) Y)
  (f : Y -> itree (stateT_effect S) X) :
itree_in_left prob_effect (do y <- m; f y) =
do y <- itree_in_left prob_effect m; itree_in_left prob_effect (f y).
Proof.
apply itree_in_left_fbind.
Qed.

Lemma inr_bind (X Y : Type) (m : itree_monad prob_effect Y)
  (f : Y -> itree prob_effect X) :
itree_in_right (stateT_effect S) (do y <- m; f y) =
do y <- itree_in_right (stateT_effect S) m;
itree_in_right (stateT_effect S) (f y).
Proof.
apply itree_in_right_fbind.
Qed.

Lemma inr_flip (X : Type) (p : Bounded 0 1) (g : bool -> itree prob_effect X) :
itree_in_right (stateT_effect S) (do b <- fflip p; g b) =
choice p (itree_in_right (stateT_effect S) (g true))
         (itree_in_right (stateT_effect S) (g false)).
Proof.
rewrite inr_bind.
change (itree_in_right (stateT_effect S) (fflip p)) with (pflip (S := S) p).
apply flip_choice.
Qed.

Lemma state_step_sound (X : Type) (m m' : itree (stateT_effect S) X) :
stateT_step S m m' ->
pequiv (itree_in_left prob_effect m) (itree_in_left prob_effect m').
Proof.
intro H.
destruct H as [s s' | s | | X f].
- rewrite inl_bind.
  apply ax_pequiv; apply ax_S1.
- rewrite !inl_bind.
  cbn [ret itree_monad].
  rewrite itree_in_left_fret.
  apply ax_pequiv; apply ax_S2.
- rewrite inl_bind.
  cbn [ret itree_monad].
  rewrite itree_in_left_fret.
  apply ax_pequiv; apply ax_S3.
- rewrite !inl_bind.
  eapply pequiv_trans;
   [ | apply ax_pequiv;
       exact (@ax_S4 S X (fun s t => itree_in_left prob_effect (f s t)))].
  apply pequiv_eq.
  assert (Hext :
   (fun y => itree_in_left prob_effect (do y0 <- fget; f y y0)) =
   (fun y => do y0 <- pget; itree_in_left prob_effect (f y y0)))
   by (extensionality y; apply inl_bind).
  rewrite Hext.
  reflexivity.
Qed.

Lemma inr_lub (X : Type) (D : Setof (itree prob_effect X)) :
is_directed D ->
is_directed (fmap D (@itree_in_right (stateT_effect S) prob_effect X)) /\
itree_in_right (stateT_effect S) (lub D) =
lub (fmap D (@itree_in_right (stateT_effect S) prob_effect X)).
Proof.
intro Hd.
apply (itree_in_right_is_continuous (stateT_effect S) prob_effect X Hd).
Qed.

Lemma prob_equiv_sound (X : Type) (m m' : itree prob_effect X) :
prob_equiv m m' ->
pequiv (itree_in_right (stateT_effect S) m)
       (itree_in_right (stateT_effect S) m').
Proof.
revert X m m'.
apply (@itree_equiv_ind' prob_effect prob_step
 (fun X m m' => pequiv (itree_in_right (stateT_effect S) m)
                       (itree_in_right (stateT_effect S) m'))).
- (* the steps *)
  intros X m m' H.
  destruct H as [p X m | | | p | p q r s X m1 m2 m3 Hp Hs | X p q f].
  + rewrite inr_bind.
    apply flip_ignored.
  + eapply pequiv_trans; [apply pequiv_eq; apply pflip_choice | ].
    cbn [ret itree_monad].
    rewrite itree_in_right_fret.
    apply C0.
    reflexivity.
  + eapply pequiv_trans; [apply pequiv_eq; apply pflip_choice | ].
    cbn [ret itree_monad].
    rewrite itree_in_right_fret.
    apply B1.
    reflexivity.
  + rewrite inr_flip.
    cbn beta iota.
    eapply pequiv_trans; [apply pequiv_eq; apply pflip_choice | ].
    cbn [ret itree_monad].
    rewrite !itree_in_right_fret.
    apply SC.
    cbn [pr_opp bounded_val].
    ring.
  + rewrite !inr_flip.
    cbn beta iota.
    eapply pequiv_trans.
    { apply choice_pequiv; [apply B2 | apply pequiv_refl]. }
    eapply pequiv_trans; [ | apply choice_pequiv;
     [apply pequiv_refl | apply pequiv_sym; apply B2] ].
    apply assoc_report.
    * rewrite Hp.
      reflexivity.
    * apply (f_equal (@bounded_val _ _)) in Hs.
      cbn [pr_opp pr_mult bounded_val] in Hs.
      lra.
  + rewrite !inr_flip.
    cbn beta iota.
    apply entropic.
- intros X m.
  apply pequiv_refl.
- intros X m1 m2 _ H.
  apply pequiv_sym; apply H.
- intros X m1 m2 m3 _ H12 _ H23.
  eapply pequiv_trans; eassumption.
- intros X Y m1 m2 f1 f2 _ Hm _ Hf.
  rewrite !inr_bind.
  apply pequiv_bind; assumption.
- intros X D1 D2 Hd1 Hd2 H12 H21.
  destruct (@inr_lub X D1 Hd1) as [Hd1' ->].
  destruct (@inr_lub X D2 Hd2) as [Hd2' ->].
  apply lub_congr; [exact Hd1' | exact Hd2' | | ].
  + intros y (m1 & Hm1 & ->).
    destruct (H12 m1 Hm1) as (m2 & Hm2 & _ & He).
    exists (itree_in_right (stateT_effect S) m2).
    split; [now exists m2 | exact He].
  + intros y (m2 & Hm2 & ->).
    destruct (H21 m2 Hm2) as (m1 & Hm1 & _ & He).
    exists (itree_in_right (stateT_effect S) m1).
    split; [now exists m1 | exact He].
Qed.

(* the swap steps of the report: get and put s with flip *)

Lemma swap_get (p : Bounded 0 1) :
pequiv (do x <- pget; do y <- pflip p; ret (itree_monad (E S)) (x, y))
       (do y <- pflip p; do x <- pget; ret (itree_monad (E S)) (x, y)).
Proof.
set (sw := fun bs : bool * S => ret (itree_monad (E S)) (snd bs, fst bs)).
apply pequiv_trans with
 (m2 := do bs <- (do s <- pget; do b <- pflip p; ret _ (b, s)); sw bs).
{ apply pequiv_eq.
  rewrite (bind_assoc (itree_monad (E S))).
  f_equal.
  extensionality s.
  rewrite (bind_assoc (itree_monad (E S))).
  f_equal.
  extensionality b.
  rewrite (ret_left (itree_monad (E S))).
  reflexivity. }
apply pequiv_trans with
 (m2 := do bs <- (do b <- pflip p; do s <- pget; ret _ (b, s)); sw bs).
{ apply pequiv_bind; [ | intro; apply pequiv_refl].
  apply pequiv_sym, ax_pequiv, ax_C1. }
apply pequiv_eq.
rewrite (bind_assoc (itree_monad (E S))).
f_equal.
extensionality b.
rewrite (bind_assoc (itree_monad (E S))).
f_equal.
extensionality s.
rewrite (ret_left (itree_monad (E S))).
reflexivity.
Qed.

Lemma swap_put (p : Bounded 0 1) (s : S) :
pequiv (do x <- pput s; do y <- pflip p; ret (itree_monad (E S)) (x, y))
       (do y <- pflip p; do x <- pput s; ret (itree_monad (E S)) (x, y)).
Proof.
set (k := fun b : bool => ret (itree_monad (E S)) (tt, b)).
apply pequiv_trans with (m2 := do b <- (pput s;; pflip p); k b).
{ apply pequiv_eq.
  rewrite (bind_assoc (itree_monad (E S))).
  f_equal.
  extensionality x.
  now destruct x. }
apply pequiv_trans with
 (m2 := do b <- (do b <- pflip p; pput s;; ret _ b); k b).
{ apply pequiv_bind; [ | intro; apply pequiv_refl].
  apply pequiv_sym, ax_pequiv, ax_C2. }
apply pequiv_eq.
rewrite (bind_assoc (itree_monad (E S))).
f_equal.
extensionality b.
rewrite (bind_assoc (itree_monad (E S))).
f_equal.
extensionality x.
destruct x.
rewrite (ret_left (itree_monad (E S))).
reflexivity.
Qed.

(* every derivation of the report's equivalence is one of pequiv *)
Theorem report_sound (X : Type)
  (m m' : itree (stateT_effect S + prob_effect)%monad X) :
itree_equiv _ (coprod_step (stateT_step S) prob_equiv) m m' ->
pequiv (S := S) m m'.
Proof.
revert X m m'.
apply (@itree_equiv_ind' _ (coprod_step (stateT_step S) prob_equiv)
 (fun X m m' => pequiv (S := S) m m')).
- intros X m m' H.
  destruct H as [X m m' H | X m m' H | X Y fx fy].
  + apply state_step_sound, H.
  + apply prob_equiv_sound, H.
  + destruct fy as [p].
    destruct fx as [ | s].
    * exact (swap_get p).
    * exact (swap_put p s).
- intros X m.
  apply pequiv_refl.
- intros X m1 m2 _ H.
  apply pequiv_sym, H.
- intros X m1 m2 m3 _ H12 _ H23.
  eapply pequiv_trans; eassumption.
- intros X Y m1 m2 f1 f2 _ Hm _ Hf.
  apply pequiv_bind; assumption.
- intros X D1 D2 Hd1 Hd2 H12 H21.
  apply lub_congr; [exact Hd1 | exact Hd2 | | ].
  + intros m1 Hm1.
    destruct (H12 m1 Hm1) as (m2 & Hm2 & _ & He).
    now exists m2.
  + intros m2 Hm2.
    destruct (H21 m2 Hm2) as (m1 & Hm1 & _ & He).
    now exists m1.
Qed.

End Report.
