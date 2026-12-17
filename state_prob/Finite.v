From StateProb Require Export Simple Trunc.
From Stdlib Require Import Lra.

Local Open Scope R_scope.

Section Finite.

Variable S : Type.

(* operation nodes as binds *)

Lemma impure_trigger (X Y : Type) (fy : E S Y) (k : Y -> T S X) :
impure fy k = do y <- (trigger fy : T S Y); k y.
Proof.
unfold trigger.
cbn [bind itree_monad].
rewrite fbind_impure.
f_equal.
extensionality y.
symmetry.
apply fbind_fret_left.
Qed.

Lemma pget_trigger : pget = trigger (@inl _ (prob_effect S) (Get S)).
Proof.
unfold pget, fget, trigger.
rewrite itree_in_left_impure.
f_equal.
extensionality y.
apply itree_in_left_fret.
Qed.

Lemma pput_trigger (t : S) :
pput t = trigger (@inl _ (prob_effect unit) (Put t)).
Proof.
unfold pput, fput, trigger.
rewrite itree_in_left_impure.
f_equal.
extensionality y.
apply itree_in_left_fret.
Qed.

Lemma pflip_trigger (p : Bounded 0 1) :
pflip p = trigger (@inr (stateT_effect S bool) _ (Flip p)).
Proof.
unfold pflip, fflip, trigger.
rewrite itree_in_right_impure.
f_equal.
extensionality y.
apply itree_in_right_fret.
Qed.

Lemma prec_impure (X Y : Type) (fy : E S Y) (k k' : Y -> T S X) :
(forall y, prec (k y) (k' y)) -> prec (impure fy k) (impure fy k').
Proof.
intro H.
rewrite !impure_trigger.
apply prec_bind; [apply prec_refl | exact H].
Qed.

(* Lemma 1 *)

Lemma lemma1_depth (n : nat) (X : Type) (m m' : T S X) :
depth_le n m -> ord m m' -> prec m m'.
Proof.
revert m m'.
induction n as [ | n IH]; intros m m' Hd Hle.
- destruct Hd as [-> | [x ->]].
  + apply prec_bot.
  + apply pure_le_inv in Hle.
    subst m'.
    apply prec_refl.
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
  + apply prec_bot.
  + apply pure_le_inv in Hle.
    subst m'.
    apply prec_refl.
  + apply impure_le_inv in Hle.
    destruct Hle as (k' & -> & Hkk').
    apply prec_impure.
    intro y.
    apply IH; [apply Hk | apply Hkk'].
Qed.

Lemma lemma1 (X : Type) (m m' : T S X) : ord m m' -> prec m m'.
Proof.
intro Hle.
rewrite (trunc_lub m).
apply prec_lub; [apply truncs_directed | ].
intros d [n ->].
apply (lemma1_depth n); [apply trunc_depth | ].
eapply trans; [apply trunc_le | exact Hle].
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

(* Lemma 3 *)

Lemma lemma3 (n : nat) (X : Type) (u : T S X) :
depth_le n u -> forall s, exists e : simple S X, pequiv (pput s;; u) (emb e).
Proof.
revert u.
induction n as [ | n IH]; intros u Hd s.
- destruct Hd as [-> | [x ->]].
  + exists (sbot S X).
    apply ax_pequiv, ax_S5.
  + exists (sleaf x s).
    apply pequiv_refl.
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
  + exists (sbot S X).
    apply ax_pequiv, ax_S5.
  + exists (sleaf x s).
    apply pequiv_refl.
  + destruct fy as [fy | fy]; [destruct fy as [ | t] | destruct fy as [p]].
    * (* get *)
      destruct (IH (k s) (Hk s) s) as [e He].
      exists e.
      eapply pequiv_trans; [ | exact He].
      rewrite impure_trigger, <- pget_trigger.
      apply pequiv_trans with (m2 := do y <- (pput s;; pget); k y).
      { apply pequiv_eq.
        symmetry.
        apply (bind_assoc (itree_monad (E S))). }
      apply pequiv_trans with (m2 := do y <- (pput s;; ret _ s); k y).
      { apply pequiv_bind; [ | intro; apply pequiv_refl].
        apply ax_pequiv, ax_S2. }
      apply pequiv_eq.
      rewrite (bind_assoc (itree_monad (E S))).
      f_equal.
      extensionality z.
      apply (ret_left (itree_monad (E S))).
    * (* put t *)
      destruct (IH (k tt) (Hk tt) t) as [e He].
      exists e.
      eapply pequiv_trans; [ | exact He].
      rewrite impure_trigger, <- pput_trigger.
      apply pequiv_trans with (m2 := do y <- (pput s;; pput t); k y).
      { apply pequiv_eq.
        symmetry.
        apply (bind_assoc (itree_monad (E S))). }
      apply pequiv_trans with (m2 := do y <- pput t; k y).
      { apply pequiv_bind; [ | intro; apply pequiv_refl].
        apply ax_pequiv, ax_S1. }
      apply pequiv_eq.
      f_equal.
      extensionality y.
      now destruct y.
    * (* flip p *)
      destruct (IH (k true) (Hk true) s) as [e1 He1].
      destruct (IH (k false) (Hk false) s) as [e2 He2].
      exists (schoice p e1 e2).
      cbn [emb].
      eapply pequiv_trans; [ | apply choice_pequiv; [exact He1 | exact He2] ].
      rewrite impure_trigger, <- pflip_trigger.
      apply pequiv_trans with (m2 := do b <- (pput s;; pflip p); k b).
      { apply pequiv_eq.
        symmetry.
        apply (bind_assoc (itree_monad (E S))). }
      apply pequiv_trans with
       (m2 := do b <- (do b <- pflip p; pput s;; ret _ b); k b).
      { apply pequiv_bind; [ | intro; apply pequiv_refl].
        apply pequiv_sym, ax_pequiv, ax_C2. }
      apply pequiv_eq.
      rewrite (bind_assoc (itree_monad (E S))).
      unfold choice.
      f_equal.
      extensionality b.
      rewrite (bind_assoc (itree_monad (E S))).
      transitivity (pput s;; k b).
      -- f_equal.
         extensionality z.
         apply (ret_left (itree_monad (E S))).
      -- now destruct b.
Qed.

End Finite.
