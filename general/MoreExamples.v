From Stdlib Require Import FunctionalExtensionality.
From General Require Export ProbLoops Lemma1 State.

(* Lemma 4 on von Neumann's trick: in every combination with Probability as second effect *)
Corollary vN_comb [F1 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax12 : axiom (F1 + prob_effect) -> Prop) :
pequiv Ax1 AxP Ax12 (inj2 F1 prob_effect bool vNP) (inj2 F1 prob_effect bool (fflip halfP)).
Proof.
destruct vN_prob as [H H'].
split; apply lemma1; assumption.
Qed.

(* Lemma 8 on State: the denotation is determined by get and put *)
Corollary state_den_unique (S : Type) (M : MONAD)
  (h : MONAD_MORPHISM (itree_monad (stateT_effect S)) (stateT_monad S M)) :
h S (trigger (@Get S)) = get -> (forall s, h unit (trigger (@Put S s)) = put s) ->
forall X (m : itree (stateT_effect S) X), h X m = denote_stateT_mmor S M X m.
Proof.
intros Hg Hp.
apply mmor_trigger_unique.
intros Y o.
destruct o.
- rewrite Hg.
  cbn [mmor denote_stateT_mmor denote_monad_mmor].
  unfold trigger.
  rewrite denote_monad_impure.
  extensionality s.
  cbn [denote_stateT_effect].
  rewrite denote_monad_fret.
  reflexivity.
- rewrite Hp.
  cbn [mmor denote_stateT_mmor denote_monad_mmor].
  unfold trigger.
  rewrite denote_monad_impure.
  extensionality s'.
  cbn [denote_stateT_effect].
  rewrite denote_monad_fret.
  reflexivity.
Qed.
