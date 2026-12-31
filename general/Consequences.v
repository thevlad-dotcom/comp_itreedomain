From Stdlib Require Import FunctionalExtensionality.
From General Require Export Freeness Lemma1.

Local Close Scope nat_scope.

(* a precongruence is complete for an interpretation when the order of the model implies it *)
Definition complete [G : Type -> Type] [M : MONAD] (Inst : forall X, clause G X -> Prop)
  (theta : MONAD_MORPHISM (itree_monad G) M) : Prop :=
forall X (m m' : itree G X), ord (theta X m) (theta X m') -> gprec Inst m m'.

(* G1: every interpretation is the denotation of its generic effects *)
Lemma mmor_is_gen [G : Type -> Type] [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad G) M) :
theta = @gen_mmor G M (fun Y (o : G Y) => theta Y (trigger o)).
Proof.
apply mmor_eq.
apply mmor_trigger_unique.
intros Y o.
symmetry.
apply (@gen_mmor_trigger G M (fun Y (o : G Y) => theta Y (trigger o))).
Qed.

(* G1: soundness for the denotation of every family of generic effects satisfying the axioms *)
Theorem gen_sound [G : Type -> Type] [M : MONAD] (Ax : axiom G -> Prop)
  (g : forall Y, G Y -> M Y) :
(forall a, Ax a -> axiom_sound (@gen_mmor G M g) a) ->
forall X (m m' : itree G X), gprec (instances (fun Y m => m) Ax) m m' ->
ord (@gen_mmor G M g X m) (@gen_mmor G M g X m').
Proof.
intros HAx X m m'.
apply (gprec_sound (@gen_mmor G M g)).
exact (instances_sound (@gen_mmor G M g) Ax HAx).
Qed.

(* G2: a model for which the precongruence is complete is the most discriminating model *)
Theorem most_discriminating [G : Type -> Type] [M0 M : MONAD]
  (Inst : forall X, clause G X -> Prop)
  (den : MONAD_MORPHISM (itree_monad G) M0) (theta : MONAD_MORPHISM (itree_monad G) M) :
complete Inst den -> inst_sound theta Inst ->
forall X (m m' : itree G X), ord (den X m) (den X m') -> ord (theta X m) (theta X m').
Proof.
intros Hc Hs X m m' H.
exact (gprec_sound theta Inst Hs (Hc X m m' H)).
Qed.

(* G3: soundness and completeness move along a morphism that reflects the order *)
Section Transfer.

Variable G : Type -> Type.

Variables M2 M : MONAD.

Variable den : MONAD_MORPHISM (itree_monad G) M2.

Variable phi : MONAD_MORPHISM M2 M.

Hypothesis phi_reflects : forall X (a b : M2 X), ord (phi X a) (phi X b) -> ord a b.

Lemma phi_mono (X : Type) (a b : M2 X) : ord a b -> ord (phi X a) (phi X b).
Proof.
exact (continuous_implies_monotonic _ (mmor_continuous phi X) a b).
Qed.

Theorem sound_transfer (Inst : forall X, clause G X -> Prop) :
inst_sound den Inst -> inst_sound (mmor_comp phi den) Inst.
Proof.
intros Hs X c Hc Hp.
apply phi_mono.
apply (Hs X c Hc).
intro j.
apply phi_reflects, (Hp j).
Qed.

Theorem complete_transfer (Inst : forall X, clause G X -> Prop) :
complete Inst den -> complete Inst (mmor_comp phi den).
Proof.
intros Hc X m m' H.
apply Hc, phi_reflects, H.
Qed.

End Transfer.

Arguments sound_transfer [G M2 M] den phi _ Inst _.
Arguments complete_transfer [G M2 M] den phi _ Inst _.

(* G4: the combination is conservative over each effect *)
Section Conservativity.

Variables F1 F2 : Type -> Type.

Variable Ax1 : axiom F1 -> Prop.

Variable Ax2 : axiom F2 -> Prop.

Variable Ax12 : axiom (F1 + F2) -> Prop.

Variable M : MONAD.

Variable theta : MONAD_MORPHISM (itree_monad (F1 + F2)) M.

Hypothesis theta_sound : hyp_S Ax1 Ax2 Ax12 theta.

(* the derivations of E1 carry over to the combination *)
Lemma lemma1_left (X : Type) (u u' : itree F1 X) :
gprec (instances (fun Y m => m) Ax1) u u' ->
prec Ax1 Ax2 Ax12 (inj1 F1 F2 X u) (inj1 F1 F2 X u').
Proof.
apply (@gprec_map F1 (F1 + F2) (itree_in_left_mmor F1 F2)).
intros Y c Hc.
left.
exact (@instances_map F1 (F1 + F2) (itree_in_left_mmor F1 F2) _
  (fun Y m => m) Ax1 Y c Hc).
Qed.

Theorem conservative1 :
complete (instances (fun Y m => m) Ax1) (mmor_comp theta (itree_in_left_mmor F1 F2)) ->
forall X (u u' : itree F1 X),
prec Ax1 Ax2 Ax12 (inj1 F1 F2 X u) (inj1 F1 F2 X u') <->
gprec (instances (fun Y m => m) Ax1) u u'.
Proof.
intros Hc X u u'.
split; [ | apply lemma1_left].
intro H.
apply Hc.
exact (theta_sound H).
Qed.

Theorem conservative2 :
complete (instances (fun Y m => m) Ax2) (mmor_comp theta (itree_in_right_mmor F1 F2)) ->
forall X (u u' : itree F2 X),
prec Ax1 Ax2 Ax12 (inj2 F1 F2 X u) (inj2 F1 F2 X u') <-> prec2 Ax2 u u'.
Proof.
intros Hc X u u'.
split; [ | apply lemma1].
intro H.
apply Hc.
exact (theta_sound H).
Qed.

End Conservativity.
