From Stdlib Require Import Lra List FunctionalExtensionality.
From General Require Export ProbSimple.

Local Open Scope R_scope.

Section ProbComplete.

Variable X : Type.

Lemma P_bounds (u : PT X) (a : X) : 0 <= P u a <= 1.
Proof.
apply bounded_prop.
Qed.

Lemma semP_mono (u u' : PT X) : ord u u' -> ord (semP u) (semP u').
Proof.
intro H.
exact (continuous_implies_monotonic _ (mmor_continuous denote_prob_mmor X) _ _ H).
Qed.

Lemma P_mono (u u' : PT X) (a : X) : ord (semP u) (semP u') -> P u a <= P u' a.
Proof.
intro H.
exact (H (ind a)).
Qed.

Lemma P_cont (a : X) : is_continuous (fun u : PT X => fonc (semP u) (ind a)).
Proof.
assert (H1 : is_continuous (fun c : prob_monad X => fonc c (ind a)))
 by exact (eval_is_continuous_snd
  (A := EXP_DCPO X (Bounded_CPO Rle_0_1)) (B := Bounded_CPO Rle_0_1) (ind a)).
exact (comp_is_continuous _ _ H1 (mmor_continuous denote_prob_mmor X)).
Qed.

(* P u a is the sup of the P of the truncations of u *)
Lemma P_sup (u : PT X) (a : X) (x : R) :
x < P u a -> exists j, x < P (trunc j u) a.
Proof.
intro Hx.
rewrite (trunc_lub u) in Hx.
unfold P in Hx.
destruct (cont_approx (P_cont a) (truncs_directed u) Hx)
 as (d & [j ->] & Hd).
exists j.
exact Hd.
Qed.

(* a tree of finite depth is a simple tree *)
Lemma finite_simple (n : nat) (u : PT X) :
depth_le n u -> exists e : simple X, u = emb e.
Proof.
revert u.
induction n as [ | n IH]; intros u Hd.
- destruct Hd as [-> | [x ->]].
  + exists sbot.
    reflexivity.
  + exists (sleaf x).
    reflexivity.
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
  + exists sbot.
    reflexivity.
  + exists (sleaf x).
    reflexivity.
  + destruct fy as [p].
    destruct (IH (k true) (Hk true)) as [e1 He1].
    destruct (IH (k false) (Hk false)) as [e2 He2].
    exists (schoice p e1 e2).
    cbn [emb].
    rewrite <- He1, <- He2.
    rewrite impure_trigger.
    unfold choice, fflip.
    f_equal.
    extensionality b.
    now destruct b.
Qed.

(* completeness of Probability alone *)
Theorem precP_complete (u u' : PT X) : ord (semP u) (semP u') -> precP u u'.
Proof.
intro H.
(* step 1: (Lub) *)
rewrite (trunc_lub u).
apply gp_lub; [apply truncs_directed | ].
intros d [n ->].
(* step 2: the truncation is a simple tree *)
destruct (finite_simple n (trunc n u) (trunc_depth n u)) as [v Hv].
rewrite Hv.
(* step 3: (Cont) *)
apply cont_rule.
intros r Hr.
assert (Hr0 := bounded_prop r).
(* the probabilities of v *)
assert (HPv : forall a, weight v (Some a) <= P u' a).
{ intro a.
  rewrite <- (P_emb v a), <- Hv.
  eapply Rle_trans; [ | apply P_mono, H].
  apply P_mono, semP_mono, trunc_le. }
(* step 4: one truncation of u' for all the leaves of v *)
destruct (uniform_index (leaves v)
  (fun a j => r * weight v (Some a) <= P (trunc j u') a)) as [j Hj].
{ intros a j j' Hjj' Hq.
  eapply Rle_trans; [exact Hq | ].
  apply P_mono, semP_mono, trunc_mono, Hjj'. }
{ intros a _.
  assert (Hw := weight_bounds v (Some a)).
  destruct (Req_EM_T (weight v (Some a)) 0) as [H0 | H0].
  - exists 0%nat.
    rewrite H0, Rmult_0_r.
    apply P_bounds.
  - destruct (P_sup u' a (x := r * weight v (Some a))) as [j Hj].
    + specialize (HPv a).
      nra.
    + exists j.
      lra. }
(* step 5: Lemma 5 and Lemma 1 of [N] *)
destruct (finite_simple j (trunc j u') (trunc_depth j u')) as [v' Hv'].
eapply precP_trans.
{ change (choice r (emb v) fbot) with (emb (schoice r v sbot)).
  apply lemma5.
  intro a.
  rewrite !P_emb.
  cbn [weight].
  destruct (oracle (Some a = None)) as [Hn | _]; [discriminate | ].
  rewrite <- (P_emb v' a), <- Hv'.
  destruct (Rlt_le_dec 0 (weight v (Some a))) as [Hpos | Hle].
  - specialize (Hj a (weight_pos_leaves v a Hpos)).
    lra.
  - assert (Hw := weight_bounds v (Some a)).
    assert (Hz : weight v (Some a) = 0) by lra.
    rewrite Hz.
    assert (HP := P_bounds (trunc j u') a).
    lra. }
rewrite <- Hv'.
apply le_prec, trunc_le.
Qed.

End ProbComplete.

(* (A) for Probability *)
Theorem probability_complete : hyp_A AxP denote_prob_mmor.
Proof.
intros X u u'.
apply precP_complete.
Qed.

Theorem probability_iff (X : Type) (u u' : PT X) :
precP u u' <-> ord (semP u) (semP u').
Proof.
split; [apply precP_sound | apply precP_complete].
Qed.

Corollary pequivP_iff (X : Type) (u u' : PT X) : pequivP u u' <-> semP u = semP u'.
Proof.
split.
- apply pequivP_sem.
- intro H.
  split; apply precP_complete; rewrite H; apply refl.
Qed.
