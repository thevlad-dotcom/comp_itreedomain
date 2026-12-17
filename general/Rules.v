From Stdlib Require Import FunctionalExtensionality.
From General Require Export Setting.
From General Require Export Trunc.

Local Close Scope nat_scope.

(* facts on the least precongruence closed under any set of clauses *)
Section Rules.

Variable G : Type -> Type.

Variable Inst : forall X, clause G X -> Prop.

Lemma gp_eq (X : Type) (m m' : itree G X) : m = m' -> gprec Inst m m'.
Proof.
intros ->.
apply gp_refl.
Qed.

Lemma gequiv_refl (X : Type) (m : itree G X) : gequiv Inst m m.
Proof.
split; apply gp_refl.
Qed.

Lemma gequiv_eq (X : Type) (m m' : itree G X) : m = m' -> gequiv Inst m m'.
Proof.
intros ->.
apply gequiv_refl.
Qed.

Lemma gequiv_sym (X : Type) (m m' : itree G X) :
gequiv Inst m m' -> gequiv Inst m' m.
Proof.
intros [H1 H2].
split; assumption.
Qed.

Lemma gequiv_trans (X : Type) (m1 m2 m3 : itree G X) :
gequiv Inst m1 m2 -> gequiv Inst m2 m3 -> gequiv Inst m1 m3.
Proof.
intros [H12 H21] [H23 H32].
split; eapply gp_trans; eassumption.
Qed.

Lemma gequiv_prec (X : Type) (m m' : itree G X) :
gequiv Inst m m' -> gprec Inst m m'.
Proof.
intros [H _].
exact H.
Qed.

Lemma gequiv_bind (X Y : Type) (m m' : itree G Y) (f f' : Y -> itree G X) :
gequiv Inst m m' -> (forall y, gequiv Inst (f y) (f' y)) ->
gequiv Inst (fbind m f) (fbind m' f').
Proof.
intros [Hm Hm'] Hf.
split; apply gp_bind; try assumption; intro y; apply (Hf y).
Qed.

(* operation nodes as binds *)
Lemma impure_trigger (X Y : Type) (fy : G Y) (k : Y -> itree G X) :
impure fy k = fbind (trigger fy) k.
Proof.
unfold trigger.
rewrite fbind_impure.
f_equal.
extensionality y.
symmetry.
apply fbind_fret_left.
Qed.

Lemma gp_impure (X Y : Type) (fy : G Y) (k k' : Y -> itree G X) :
(forall y, gprec Inst (k y) (k' y)) -> gprec Inst (impure fy k) (impure fy k').
Proof.
intro H.
rewrite !impure_trigger.
apply gp_bind; [apply gp_refl | exact H].
Qed.

(* the order of trees is included in the precongruence (Lemma 1 of [N]) *)
Lemma le_prec_depth (n : nat) (X : Type) (m m' : itree G X) :
depth_le n m -> ord m m' -> gprec Inst m m'.
Proof.
revert m m'.
induction n as [ | n IH]; intros m m' Hd Hle.
- destruct Hd as [-> | [x ->]].
  + apply gp_bot.
  + apply pure_le_inv in Hle.
    subst m'.
    apply gp_refl.
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
  + apply gp_bot.
  + apply pure_le_inv in Hle.
    subst m'.
    apply gp_refl.
  + apply impure_le_inv in Hle.
    destruct Hle as (k' & -> & Hkk').
    apply gp_impure.
    intro y.
    apply IH; [apply Hk | apply Hkk'].
Qed.

Lemma le_prec (X : Type) (m m' : itree G X) : ord m m' -> gprec Inst m m'.
Proof.
intro Hle.
rewrite (trunc_lub m).
apply gp_lub; [apply truncs_directed | ].
intros d [n ->].
apply (le_prec_depth n); [apply trunc_depth | ].
eapply trans; [apply trunc_le | exact Hle].
Qed.

End Rules.

Arguments gp_eq [G] Inst [X m m'] _.
Arguments gequiv_refl [G] Inst [X] m.
Arguments gequiv_eq [G] Inst [X m m'] _.
Arguments gequiv_sym [G Inst X m m'] _.
Arguments gequiv_trans [G Inst X m1 m2 m3] _ _.
Arguments gequiv_prec [G Inst X m m'] _.
Arguments gequiv_bind [G Inst X Y m m' f f'] _ _.
Arguments impure_trigger [G X Y] fy k.
Arguments gp_impure [G Inst X Y] fy [k k'] _.
Arguments le_prec [G] Inst [X m m'] _.

(* the instances of an axiom, used directly *)
Lemma inst_prec [F : Type -> Type] (Ax : axiom F -> Prop) (a : axiom F)
  (X : Type) (sigma : ax_vars a -> itree F X) :
Ax a ->
(forall j, gprec (instances (fun Y m => m) Ax)
  (fbind (ax_prem_l a j) sigma) (fbind (ax_prem_r a j) sigma)) ->
gprec (instances (fun Y m => m) Ax)
  (fbind (ax_concl_l a) sigma) (fbind (ax_concl_r a) sigma).
Proof.
intros Ha Hp.
apply (@gp_inst F (instances (fun Y m => m) Ax) X
  (instance (fun Y m => m) a sigma)).
- exists a, sigma.
  split; [exact Ha | reflexivity].
- exact Hp.
Qed.

Arguments inst_prec [F] Ax a [X] sigma _ _.

Lemma equation_gequiv [F : Type -> Type] (Ax : axiom F -> Prop) (V : Type)
  (l r : itree F V) (X : Type) (sigma : V -> itree F X) :
(forall a, equation V l r a -> Ax a) ->
gequiv (instances (fun Y m => m) Ax) (fbind l sigma) (fbind r sigma).
Proof.
intro H.
split.
- apply (inst_prec Ax (eq_axiom V l r) sigma).
  + apply H; left; reflexivity.
  + intros [].
- apply (inst_prec Ax (eq_axiom V r l) sigma).
  + apply H; right; reflexivity.
  + intros [].
Qed.

Arguments equation_gequiv [F] Ax V l r [X] sigma _.

(* the same, for instances through an injection, in any set of clauses *)
Lemma equation_gequiv_inj [F G : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (Inst : forall X, clause G X -> Prop) (Ax : axiom F -> Prop) (V : Type)
  (l r : itree F V) (X : Type) (sigma : V -> itree G X) :
(forall Y c, instances inj Ax Y c -> Inst Y c) ->
(forall a, equation V l r a -> Ax a) ->
gequiv Inst (fbind (inj V l) sigma) (fbind (inj V r) sigma).
Proof.
intros HI H.
split.
- apply (@gp_inst G Inst X (instance inj (eq_axiom V l r) sigma)).
  + apply HI.
    exists (eq_axiom V l r), sigma.
    split; [apply H; left; reflexivity | reflexivity].
  + intros [].
- apply (@gp_inst G Inst X (instance inj (eq_axiom V r l) sigma)).
  + apply HI.
    exists (eq_axiom V r l), sigma.
    split; [apply H; right; reflexivity | reflexivity].
  + intros [].
Qed.

Arguments equation_gequiv_inj [F G] inj Inst Ax V l r [X] sigma _ _.
