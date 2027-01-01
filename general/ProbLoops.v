From Stdlib Require Import Lra.
From Stdlib Require Import Setoid Morphisms.
From General Require Export ProbDerived Rules Setoid.

Local Open Scope R_scope.

(* von Neumann's trick, in Probability alone *)

Lemma precP_lub (X : Type) (D : Setof (PT X)) (m : PT X) :
is_directed D -> (forall d, member D d -> precP d m) -> precP (lub D) m.
Proof.
apply gp_lub.
Qed.

Lemma precP_le (X : Type) (m m' : PT X) : ord m m' -> precP m m'.
Proof.
apply le_prec.
Qed.

Lemma flipP_bind (X : Type) (p : Bounded 0 1) (g : bool -> PT X) :
fbind (fflip p) g = choice p (g true) (g false).
Proof.
unfold choice.
f_equal.
extensionality b.
now destruct b.
Qed.

Lemma flipP_choice (p : Bounded 0 1) : fflip p = choice p (fret true) (fret false).
Proof.
unfold choice.
rewrite <- (fbind_fret_right (fflip p)) at 1.
f_equal.
extensionality b.
now destruct b.
Qed.

Lemma entropic (X : Type) (p q : Bounded 0 1) (a b c d : PT X) :
pequivP (choice p (choice q a b) (choice q c d))
       (choice q (choice p a c) (choice p b d)).
Proof.
assert (Hpb := bounded_prop p).
assert (Hqb := bounded_prop q).
destruct (Req_EM_T p 1) as [Hp1 | Hp1].
{ eapply pequivP_trans; [apply B1; apply Hp1 | ].
  apply pequivP_sym; apply choice_pequiv; apply B1; apply Hp1. }
destruct (Req_EM_T p 0) as [Hp0 | Hp0].
{ eapply pequivP_trans; [apply C0; apply Hp0 | ].
  apply pequivP_sym; apply choice_pequiv; apply C0; apply Hp0. }
destruct (Req_EM_T q 1) as [Hq1 | Hq1].
{ eapply pequivP_trans; [apply choice_pequiv; apply B1; apply Hq1 | ].
  apply pequivP_sym; apply B1; apply Hq1. }
destruct (Req_EM_T q 0) as [Hq0 | Hq0].
{ eapply pequivP_trans; [apply choice_pequiv; apply C0; apply Hq0 | ].
  apply pequivP_sym; apply C0; apply Hq0. }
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
eapply pequivP_trans.
{ apply SA with
   (p := {| bounded_val := q; bounded_prop := Hq |})
   (r := {| bounded_val := p; bounded_prop := Hp |}) (q := u) (w := w);
   cbn [u w bounded_val].
  - lra.
  - lra.
  - ring.
  - field.
    lra. }
eapply pequivP_trans; [ | apply pequivP_sym].
2:{ apply SA with
   (p := {| bounded_val := p; bounded_prop := Hp |})
   (r := {| bounded_val := q; bounded_prop := Hq |}) (q := v) (w := w);
   cbn [v w bounded_val].
  - lra.
  - lra.
  - ring.
  - field.
    lra. }
apply choice_pequiv; [apply pequivP_refl | ].
(* choice u b (choice q c d) to choice v c (choice p b d) *)
eapply pequivP_trans.
{ apply pequivP_sym.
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
eapply pequivP_trans.
{ apply choice_pequiv; [ | apply pequivP_refl].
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

Lemma choiceP_cont (P : DCPO) (X : Type) (p : Bounded 0 1) (u v : P -> PT X) :
is_continuous u -> is_continuous v ->
is_continuous (fun x => choice p (u x) (v x)).
Proof.
intros Hu Hv.
assert (H1 : @is_continuous (EXP_DCPO bool (PT X)) (PT X)
  (fun k : bool -> PT X => fbind (fflip p) k))
 by apply (bind_continuous_snd (itree_monad prob_effect)).
assert (H2 : @is_continuous P (EXP_DCPO bool (PT X))
  (fun x (b : bool) => if b then u x else v x))
 by (apply if_continuous; assumption).
exact (comp_is_continuous _ _ H1 H2).
Qed.

Definition TP (X : Type) : CPO := itree_monad prob_effect X.

Lemma iterateP_le_ffix (X : Type) (f : TP X -> TP X) (n : nat) :
is_monotonic f -> ord (iterate n bot f) (ffix f).
Proof.
intro Hm.
apply (lub_is_lub _ (iterate_directed f Hm)).
now exists n.
Qed.

Lemma precP_ffix (X : Type) (f : TP X -> TP X) (m : TP X) :
is_monotonic f -> (forall n, precP (iterate n bot f) m) -> precP (ffix f) m.
Proof.
intros Hm H.
apply precP_lub; [apply (iterate_directed f Hm) | ].
intros d [n ->].
apply H.
Qed.

Lemma weightP_mono (X : Type) (r w : Bounded 0 1) (x : PT X) :
r <= w -> precP (choice r x fbot) (choice w x fbot).
Proof.
intro Hrw.
assert (Hr := bounded_prop r).
assert (Hw := bounded_prop w).
destruct (Req_EM_T r w) as [Heq | Hne].
{ apply precP_eq, choice_val, Heq. }
destruct (Req_EM_T w 1) as [Hw1 | Hw1].
{ eapply precP_trans; [ | apply pequivP_prec, pequivP_sym, B1, Hw1].
  eapply precP_trans; [apply choice_prec; [apply precP_refl | apply precP_bot] | ].
  apply pequivP_prec, B2. }
(* 0 <= r < w < 1: x +_r fbot is (x +_w fbot) +_(r/w) fbot *)
assert (Hw0 : 0 < w) by lra.
assert (Ht : 0 <= r / w <= 1) by (apply div_bounds; lra).
set (t := {| bounded_val := _; bounded_prop := Ht |} : Bounded 0 1).
assert (Hrw' : r < w) by lra.
assert (Hiw : 0 < / w) by (apply Rinv_0_lt_compat; lra).
assert (Hww : w * / w = 1) by (field; lra).
assert (Hq : 0 <= (r / w - r) / (1 - r) <= 1)
 by (apply div_bounds; [unfold Rdiv; nra | unfold Rdiv; nra | lra]).
set (q0 := {| bounded_val := _; bounded_prop := Hq |} : Bounded 0 1).
eapply precP_trans.
{ apply pequivP_prec.
  eapply pequivP_trans; [ | apply pequivP_sym].
  2:{ apply SA with (p := w) (r := t) (q := q0) (w := r).
      - lra.
      - cbn [t bounded_val].
        apply Rmult_lt_reg_r with (r := w); [lra | ].
        field_simplify; lra.
      - cbn [t bounded_val].
        field.
        lra.
      - cbn [q0 t bounded_val].
        field.
        lra. }
  apply choice_pequiv; [apply pequivP_refl | ].
  apply pequivP_sym, B2. }
eapply precP_trans; [apply choice_prec; [apply precP_refl | apply precP_bot] | ].
apply pequivP_prec, B2.
Qed.

Lemma halfP_bounds : 0 <= 1 / 2 <= 1.
Proof.
lra.
Qed.

Definition halfP : Bounded 0 1 := {| bounded_val := _; bounded_prop := halfP_bounds |}.

Definition vNFP (x : TP bool) : TP bool :=
fbind (fflip halfP) (fun a => fbind (fflip halfP) (fun b =>
if negb (Bool.eqb a b) then fret a else x)).

Lemma vNFP_choice (x : PT bool) :
vNFP x = choice halfP (choice halfP x (fret true)) (choice halfP (fret false) x).
Proof.
unfold vNFP.
rewrite !flipP_bind.
reflexivity.
Qed.

#[export] Instance choice_pequivP_Proper (X : Type) (p : Bounded 0 1) :
Proper (@gequiv _ InstP X ==> @gequiv _ InstP X ==> @gequiv _ InstP X) (choice p).
Proof.
intros x x' Hx y y' Hy.
apply choice_pequiv; assumption.
Qed.

Lemma vNFP_cont : @is_continuous (TP bool) (TP bool) vNFP.
Proof.
replace vNFP with (fun x : PT bool => choice halfP (choice halfP x (fret true))
  (choice halfP (fret false) x))
 by (extensionality x; symmetry; apply vNFP_choice).
apply choiceP_cont; apply choiceP_cont;
 first [apply id_is_continuous | apply cst_is_continuous].
Qed.

(* the least tree with vN = vNF vN *)
Definition vNP : TP bool := ffix vNFP.

Lemma vNFP_mono : @is_monotonic (TP bool) (TP bool) vNFP.
Proof.
exact (continuous_implies_monotonic _ vNFP_cont).
Qed.

Lemma vNFP_prec (x y : PT bool) : precP x y -> precP (vNFP x) (vNFP y).
Proof.
intro H.
rewrite !vNFP_choice.
apply choice_prec; apply choice_prec; (exact H || apply precP_refl).
Qed.

Lemma vNFP_pequiv (x y : PT bool) : pequivP x y -> pequivP (vNFP x) (vNFP y).
Proof.
intros [H H'].
split; apply vNFP_prec; assumption.
Qed.

(* vNF y is y +_1/2 Flip 1/2 *)
Lemma vNFP_flip (y : PT bool) :
pequivP (vNFP y) (choice halfP y (fflip halfP)).
Proof.
rewrite vNFP_choice.
rewrite (SC bool halfP halfP (fret false) y)
 by (cbn [halfP bounded_val]; lra).
rewrite entropic, B2.
rewrite <- flipP_choice.
reflexivity.
Qed.

Lemma vNFP_fix : pequivP (vNFP (fflip halfP)) (fflip halfP).
Proof.
rewrite vNFP_flip.
apply B2.
Qed.

Lemma wvP_bounds (n : nat) : 0 <= 1 - (1 / 2) ^ n <= 1.
Proof.
assert (H : 0 <= (1 / 2) ^ n <= 1).
{ induction n as [ | n IH]; cbn [pow]; lra. }
lra.
Qed.

Definition wvP (n : nat) : Bounded 0 1 :=
{| bounded_val := _; bounded_prop := wvP_bounds n |}.

(* the approximations of vN *)
Lemma vNP_iterate (n : nat) :
pequivP (iterate n bot vNFP) (choice (wvP n) (fflip halfP) fbot).
Proof.
induction n as [ | n IH].
- apply pequivP_sym, C0.
  cbn [wvP bounded_val pow].
  ring.
- cbn [iterate].
  eapply pequivP_trans; [apply vNFP_pequiv, IH | ].
  eapply pequivP_trans; [apply vNFP_flip | ].
  eapply pequivP_trans; [apply SC with (p' := halfP); cbn [halfP bounded_val]; lra | ].
  apply I1.
  + cbn [halfP bounded_val].
    lra.
  + cbn [wvP halfP bounded_val pow].
    generalize ((1 / 2) ^ n).
    intro x.
    field.
Qed.

(* von Neumann's trick, in the precongruence of Probability *)
Theorem vN_prob : pequivP vNP (fflip halfP).
Proof.
split.
- apply precP_ffix; [exact vNFP_mono | ].
  induction n as [ | n IH].
  + apply precP_bot.
  + eapply precP_trans; [apply vNFP_prec, IH | ].
    apply pequivP_prec, vNFP_fix.
- apply cont_rule.
  intros r Hr.
  assert (Hr0 := bounded_prop r).
  destruct (pow_lt_1_zero (1 / 2) ltac:(rewrite Rabs_pos_eq; lra)
    (1 - r) ltac:(lra)) as [N HN].
  specialize (HN N (Nat.le_refl N)).
  rewrite Rabs_pos_eq in HN by (apply pow_le; lra).
  eapply precP_trans.
  { apply weightP_mono with (w := wvP N).
    cbn [wvP bounded_val].
    lra. }
  eapply precP_trans; [apply pequivP_prec, pequivP_sym, vNP_iterate | ].
  apply precP_le, iterateP_le_ffix, vNFP_mono.
Qed.
