From Stdlib Require Import PropExtensionality.
From General Require Export Rules.

Local Close Scope nat_scope.

Lemma bind_mono (M : MONAD) (X Y : Type) (u u' : M X) (f f' : X -> M Y) :
ord u u' -> (forall x, ord (f x) (f' x)) ->
ord (do x <- u; f x) (do x <- u'; f' x).
Proof.
intros Hu Hf.
eapply trans.
- exact (continuous_implies_monotonic _ (@bind_continuous_fst M X Y f) _ _ Hu).
- exact (continuous_implies_monotonic _ (@bind_continuous_snd M X Y u') _ _ Hf).
Qed.

(* soundness of the precongruence from soundness of the clauses *)
Section Soundness.

Variable G : Type -> Type.

Variable M : MONAD.

Variable den : MONAD_MORPHISM (itree_monad G) M.

Definition inst_sound (Inst : forall X, clause G X -> Prop) : Prop :=
forall X (c : clause G X), Inst X c ->
(forall j, ord (den X (cl_prem_l c j)) (den X (cl_prem_r c j))) ->
ord (den X (cl_concl_l c)) (den X (cl_concl_r c)).

Lemma den_bind (X Y : Type) (m : itree G Y) (f : Y -> itree G X) :
den X (fbind m f) = do y <- den Y m; den X (f y).
Proof.
exact (mmor_bind den X m f).
Qed.

Lemma den_bot (X : Type) : den X fbot = bot.
Proof.
exact (mmor_strict den X).
Qed.

Lemma den_lub (X : Type) (D : Setof (itree G X)) :
is_directed D ->
is_directed (fmap D (den X)) /\ den X (lub D) = lub (fmap D (den X)).
Proof.
intro Hd.
exact (mmor_continuous den X Hd).
Qed.

Theorem gprec_sound (Inst : forall X, clause G X -> Prop) :
inst_sound Inst ->
forall X (m m' : itree G X), gprec Inst m m' -> ord (den X m) (den X m').
Proof.
intros HI X m m' H.
induction H as [X c Hc _ IH | X m | X m1 m2 m3 _ IH1 _ IH2
  | X Y m m' f f' _ IHm _ IHf | X D m Hd _ IH | X m].
- exact (HI X c Hc IH).
- apply refl.
- eapply trans; eassumption.
- rewrite !den_bind.
  apply bind_mono; assumption.
- destruct (den_lub X Hd) as [Hd' Heq].
  rewrite Heq.
  apply (proj2 (lub_is_lub _ Hd')).
  intros z [d [Hmd ->]].
  exact (IH d Hmd).
- rewrite den_bot.
  apply bot_least.
Qed.

(* an axiom is sound when its instances in the model are, for every substitution *)
Definition axiom_sound (a : axiom G) : Prop :=
forall Y (g : ax_vars a -> M Y),
(forall j, ord (do v <- den _ (ax_prem_l a j); g v)
               (do v <- den _ (ax_prem_r a j); g v)) ->
ord (do v <- den _ (ax_concl_l a); g v) (do v <- den _ (ax_concl_r a); g v).

Lemma instances_sound (Ax : axiom G -> Prop) :
(forall a, Ax a -> axiom_sound a) -> inst_sound (instances (fun Y m => m) Ax).
Proof.
intros HAx X c [a [sigma [Ha ->]]] Hp.
cbn [instance cl_concl_l cl_concl_r cl_prem_l cl_prem_r] in *.
rewrite !den_bind.
apply (HAx a Ha X (fun v => den X (sigma v))).
intro j.
rewrite <- !den_bind.
apply Hp.
Qed.

(* an equation is sound when its two sides have the same denotation *)
Lemma equation_sound (V : Type) (l r : itree G V) (a : axiom G) :
den V l = den V r -> equation V l r a -> axiom_sound a.
Proof.
intros Hlr [-> | ->]; intros Y g _; cbn [eq_axiom ax_concl_l ax_concl_r ax_vars] in *;
 rewrite Hlr; apply refl.
Qed.

End Soundness.

Arguments inst_sound [G M] den Inst.
Arguments den_bind [G M] den [X Y] m f.
Arguments den_bot [G M] den X.
Arguments den_lub [G M] den [X D] _.
Arguments gprec_sound [G M] den Inst _ [X m m'] _.
Arguments axiom_sound [G M] den a.
Arguments instances_sound [G M] den Ax _.
Arguments equation_sound [G M] den [V l r a] _ _.

(* instances through an injection whose denotation is known *)
Lemma instances_sound_inj [F G : Type -> Type] [M : MONAD]
  (den : MONAD_MORPHISM (itree_monad G) M) (den' : MONAD_MORPHISM (itree_monad F) M)
  (inj : forall Y, itree F Y -> itree G Y) :
(forall Y (m : itree F Y), den Y (inj Y m) = den' Y m) ->
forall Ax : axiom F -> Prop, (forall a, Ax a -> axiom_sound den' a) ->
inst_sound den (instances inj Ax).
Proof.
intros Hinj Ax HAx X c [a [sigma [Ha ->]]] Hp.
cbn [instance cl_concl_l cl_concl_r cl_prem_l cl_prem_r] in *.
rewrite !(den_bind den), !Hinj.
apply (HAx a Ha X (fun v => den X (sigma v))).
intro j.
specialize (Hp j).
rewrite !(den_bind den), !Hinj in Hp.
exact Hp.
Qed.

Arguments instances_sound_inj [F G M] den den' inj _ Ax _.

(* a monad morphism out of trees is determined by its values on the operations *)
Lemma mmor_trigger_unique [G : Type -> Type] [M : MONAD]
  (h h' : MONAD_MORPHISM (itree_monad G) M) :
(forall Y (o : G Y), h Y (trigger o) = h' Y (trigger o)) ->
forall X (m : itree G X), h X m = h' X m.
Proof.
intros Ht X m.
assert (Hfin : forall n (u : itree G X), depth_le n u -> h X u = h' X u).
{ induction n as [ | n IH]; intros u Hd.
  - destruct Hd as [-> | [x ->]].
    + rewrite (den_bot h), (den_bot h').
      reflexivity.
    + exact (eq_trans (mmor_ret h x) (eq_sym (mmor_ret h' x))).
  - destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
    + rewrite (den_bot h), (den_bot h').
      reflexivity.
    + exact (eq_trans (mmor_ret h x) (eq_sym (mmor_ret h' x))).
    + rewrite impure_trigger, (den_bind h), (den_bind h'), Ht.
      f_equal.
      extensionality y.
      apply IH, Hk. }
rewrite (trunc_lub m).
destruct (den_lub h (truncs_directed m)) as [_ Hh].
destruct (den_lub h' (truncs_directed m)) as [_ Hh'].
rewrite Hh, Hh'.
f_equal.
extensionality y.
apply propositional_extensionality.
split; intros (d & [n ->] & ->); exists (trunc n m);
 (split; [exists n; reflexivity | ]).
- apply Hfin with n, trunc_depth.
- symmetry.
  apply Hfin with n, trunc_depth.
Qed.

(* the identity morphism *)
Definition mmor_id (M : MONAD) : MONAD_MORPHISM M M := {|
  mmor := fun X m => m;
  mmor_continuous := fun X => @id_is_continuous (M X);
  mmor_strict := fun X => eq_refl;
  mmor_ret := fun X x => eq_refl;
  mmor_bind := fun X Y m f => eq_refl
|}.
