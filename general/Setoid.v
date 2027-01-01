From Stdlib Require Import Setoid Morphisms.
From General Require Export Rules.

(* the precongruence and its equivalence as relations for setoid rewriting *)
Section Setoid.

Variable G : Type -> Type.

Variable Inst : forall X, clause G X -> Prop.

#[export] Instance gprec_PreOrder (X : Type) : PreOrder (@gprec G Inst X).
Proof.
split.
- intro m.
  apply gp_refl.
- intros m1 m2 m3.
  apply gp_trans.
Qed.

#[export] Instance gequiv_Equivalence (X : Type) : Equivalence (@gequiv G Inst X).
Proof.
split.
- intro m.
  apply gequiv_refl.
- intros m m'.
  apply gequiv_sym.
- intros m1 m2 m3.
  apply gequiv_trans.
Qed.

#[export] Instance gequiv_gprec (X : Type) :
subrelation (@gequiv G Inst X) (@gprec G Inst X).
Proof.
intros m m'.
apply gequiv_prec.
Qed.

#[export] Instance gprec_gequiv_Proper (X : Type) :
Proper (@gequiv G Inst X ==> @gequiv G Inst X ==> iff) (@gprec G Inst X).
Proof.
intros m1 m1' [H1 H1'] m2 m2' [H2 H2'].
split; intro H.
- eapply gp_trans; [exact H1' | ].
  eapply gp_trans; [exact H | exact H2].
- eapply gp_trans; [exact H1 | ].
  eapply gp_trans; [exact H | exact H2'].
Qed.

#[export] Instance fbind_gprec_Proper (X Y : Type) :
Proper (@gprec G Inst Y ==> pointwise_relation Y (@gprec G Inst X) ==> @gprec G Inst X)
  (@fbind G Y X).
Proof.
intros m m' Hm f f' Hf.
apply gp_bind; assumption.
Qed.

#[export] Instance fbind_gequiv_Proper (X Y : Type) :
Proper (@gequiv G Inst Y ==> pointwise_relation Y (@gequiv G Inst X) ==> @gequiv G Inst X)
  (@fbind G Y X).
Proof.
intros m m' Hm f f' Hf.
apply gequiv_bind; assumption.
Qed.

End Setoid.
