From General Require Export State.

(* the effect without operations: its trees are bot and ret x *)
Inductive no_effect : Type -> Type := .

(* no axioms *)
Definition Ax0 (a : axiom no_effect) : Prop := False.

(* its model: its own trees, with the identity as denotation *)
Definition den0 : MONAD_MORPHISM (itree_monad no_effect) (itree_monad no_effect) :=
mmor_id (itree_monad no_effect).

(* (A): the order of trees is included in the precongruence (Lemma 1 of [N]) *)
Theorem no_effect_A : hyp_A Ax0 den0.
Proof.
intros X u u' H.
exact (le_prec _ H).
Qed.

Theorem no_effect_sound (a : axiom no_effect) : Ax0 a -> axiom_sound den0 a.
Proof.
intros [].
Qed.

(* State alone is complete *)
Theorem state_alone_complete (S : Type) :
completeness (AxS (S:=S)) Ax0 (commuting (stateT_effect S) no_effect) (den_state S den0).
Proof.
apply state_complete.
- exact no_effect_A.
- exact no_effect_sound.
Qed.
