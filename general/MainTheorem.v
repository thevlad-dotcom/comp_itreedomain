From General Require Import Setting Lemma1.

(* the general theorem: (S), (A), (B) and (C) give completeness *)
Theorem main_theorem [F1 F2 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2)
  [M : MONAD] (den : MONAD_MORPHISM (itree_monad (F1 + F2)) M) :
general_theorem Ax1 Ax2 Ax12 den2 den.
Proof.
intros HS HA nf HB HC X m m'.
split; [apply HS | ].
intro Hle.
destruct (HB X m) as [u [Hm1 Hm2]].
destruct (HB X m') as [u' [Hm1' Hm2']].
(* the normal forms compare in the model *)
assert (Hnf : ord (den X (nf_N F2 nf u)) (den X (nf_N F2 nf u'))).
{ eapply trans; [apply HS; exact Hm2 | ].
  eapply trans; [exact Hle | apply HS; exact Hm1']. }
(* their middles compare in the precongruence *)
assert (Hmid : forall c,
  prec Ax1 Ax2 Ax12 (inj2 F1 F2 _ (u c)) (inj2 F1 F2 _ (u' c))).
{ intro c.
  apply lemma1, HA.
  exact (HC X u u' Hnf c). }
eapply gp_trans; [exact Hm1 | ].
eapply gp_trans; [ | exact Hm2'].
unfold nf_N.
apply gp_bind; [apply gp_refl | intro c].
apply gp_bind; [apply Hmid | intro a; apply gp_refl].
Qed.
