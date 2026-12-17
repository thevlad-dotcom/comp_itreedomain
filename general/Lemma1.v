From Stdlib Require Import FunctionalExtensionality.
From General Require Import Setting.

(* a monad morphism between tree monads carries derivations *)
Section Transfer.

Variables G G' : Type -> Type.

Variable h : MONAD_MORPHISM (itree_monad G) (itree_monad G').

Lemma h_bind (X Y : Type) (m : itree G Y) (f : Y -> itree G X) :
h X (fbind m f) = fbind (h Y m) (fun y => h X (f y)).
Proof.
exact (mmor_bind h X m f).
Qed.

Lemma h_bot (X : Type) : h X fbot = fbot.
Proof.
exact (mmor_strict h X).
Qed.

Lemma h_lub (X : Type) (D : Setof (itree G X)) :
is_directed D -> is_directed (fmap D (h X)) /\ h X (lub D) = lub (fmap D (h X)).
Proof.
intro Hd.
exact (mmor_continuous h X Hd).
Qed.

(* the image of a clause *)
Definition map_clause [X : Type] (c : clause G X) : clause G' X := {|
  cl_index := cl_index c;
  cl_prem_l := fun j => h X (cl_prem_l c j);
  cl_prem_r := fun j => h X (cl_prem_r c j);
  cl_concl_l := h X (cl_concl_l c);
  cl_concl_r := h X (cl_concl_r c)
|}.

Variable Inst : forall X, clause G X -> Prop.

Variable Inst' : forall X, clause G' X -> Prop.

Hypothesis Hinst : forall X c, @Inst X c -> @Inst' X (map_clause c).

Lemma gprec_map (X : Type) (m m' : itree G X) :
gprec Inst m m' -> gprec Inst' (h X m) (h X m').
Proof.
induction 1 as [X c Hc Hp IHp | X m | X m1 m2 m3 H12 IH12 H23 IH23
  | X Y m m' f f' Hm IHm Hf IHf | X D m Hd HD IHD | X m].
- apply (@gp_inst G' Inst' X (map_clause c)).
  + apply Hinst; exact Hc.
  + exact IHp.
- apply gp_refl.
- apply gp_trans with (h X m2); assumption.
- rewrite !h_bind.
  apply gp_bind; assumption.
- destruct (h_lub X Hd) as [Hd' Heq].
  rewrite Heq.
  apply gp_lub; [exact Hd' | ].
  intros d Hmd.
  apply inv_member_fmap in Hmd.
  destruct Hmd as [d0 [-> Hd0]].
  apply IHD; exact Hd0.
- rewrite h_bot.
  apply gp_bot.
Qed.

(* the image of an instance is an instance *)
Lemma map_instance [F : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (a : axiom F) [X : Type] (sigma : ax_vars a -> itree G X) :
map_clause (instance inj a sigma) =
instance (fun Y m => h Y (inj Y m)) a (fun v => h X (sigma v)).
Proof.
unfold map_clause, instance; cbn.
f_equal.
- extensionality j; apply h_bind.
- extensionality j; apply h_bind.
- apply h_bind.
- apply h_bind.
Qed.

Lemma instances_map [F : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (Ax : axiom F -> Prop) (X : Type) (c : clause G X) :
instances inj Ax X c ->
instances (fun Y m => h Y (inj Y m)) Ax X (map_clause c).
Proof.
intros [a [sigma [Ha ->]]].
exists a, (fun v => h X (sigma v)).
split; [exact Ha | apply map_instance].
Qed.

End Transfer.

Arguments map_clause [G G'] h [X] c.

(* Lemma 1: the derivations of E2 carry over to the combination *)
Lemma lemma1 [F1 F2 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop)
  (X : Type) (u u' : itree F2 X) :
prec2 Ax2 u u' -> prec Ax1 Ax2 Ax12 (inj2 F1 F2 X u) (inj2 F1 F2 X u').
Proof.
apply (@gprec_map F2 (F1 + F2) (itree_in_right_mmor F1 F2)).
intros Y c Hc.
right; left.
exact (@instances_map F2 (F1 + F2) (itree_in_right_mmor F1 F2) _
  (fun Y m => m) Ax2 Y c Hc).
Qed.
