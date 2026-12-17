From General Require Export Setting Soundness.

Local Close Scope nat_scope.

(* a free effect: any operations, no axioms *)
Section Free.

Variable F : Type -> Type.

Definition AxF (a : axiom F) : Prop := False.

(* its model: its own trees, with the identity as denotation *)
Definition denF : MONAD_MORPHISM (itree_monad F) (itree_monad F) :=
mmor_id (itree_monad F).

(* (A): the order of trees is included in the precongruence (Lemma 1 of [N]) *)
Theorem free_A : hyp_A AxF denF.
Proof.
intros X u u' H.
exact (le_prec _ H).
Qed.

(* its axioms are sound, since there are none *)
Theorem free_sound (a : axiom F) : AxF a -> axiom_sound denF a.
Proof.
intros [].
Qed.

End Free.
