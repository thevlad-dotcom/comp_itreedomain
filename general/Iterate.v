From General Require Export Soundness.

Local Close Scope nat_scope.

(* an axiom carried to a larger signature by an injection *)
Definition map_axiom [F G : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (a : axiom F) : axiom G := {|
  ax_vars := ax_vars a;
  ax_index := ax_index a;
  ax_prem_l := fun j => inj _ (ax_prem_l a j);
  ax_prem_r := fun j => inj _ (ax_prem_r a j);
  ax_concl_l := inj _ (ax_concl_l a);
  ax_concl_r := inj _ (ax_concl_r a)
|}.

(* the precongruence depends only on its clauses *)
Lemma gprec_ext [G : Type -> Type] (Inst Inst' : forall X, clause G X -> Prop) :
(forall X c, Inst X c -> Inst' X c) ->
forall X (m m' : itree G X), gprec Inst m m' -> gprec Inst' m m'.
Proof.
intros HI X m m' H.
induction H as [X c Hc _ IH | X m | X m1 m2 m3 _ IH1 _ IH2
  | X Y m m' f f' _ IHm _ IHf | X D m Hd _ IH | X m].
- apply (@gp_inst G Inst' X c); [apply HI, Hc | exact IH].
- apply gp_refl.
- eapply gp_trans; eassumption.
- apply gp_bind; assumption.
- apply gp_lub; assumption.
- apply gp_bot.
Qed.

(* a combination of two effects, seen as one effect with one set of axioms *)
Section Combine.

Variables F1 F2 : Type -> Type.

Variable Ax1 : axiom F1 -> Prop.

Variable Ax2 : axiom F2 -> Prop.

Variable Ax12 : axiom (F1 + F2) -> Prop.

Definition comb_axioms (a : axiom (F1 + F2)) : Prop :=
(exists a1, Ax1 a1 /\ a = map_axiom (inj1 F1 F2) a1) \/
(exists a2, Ax2 a2 /\ a = map_axiom (inj2 F1 F2) a2) \/
Ax12 a.

(* its instances are those of the combination *)
Lemma comb_axioms_inst (X : Type) (c : clause (F1 + F2) X) :
instances (fun Y m => m) comb_axioms X c <-> @comb_inst F1 F2 Ax1 Ax2 Ax12 X c.
Proof.
split.
- intros (a & sigma & [(a1 & H1 & ->) | [(a2 & H2 & ->) | H12]] & ->).
  + left.
    exists a1, sigma.
    split; [exact H1 | reflexivity].
  + right; left.
    exists a2, sigma.
    split; [exact H2 | reflexivity].
  + right; right.
    exists a, sigma.
    split; [exact H12 | reflexivity].
- intros [(a & sigma & Ha & ->) | [(a & sigma & Ha & ->) | (a & sigma & Ha & ->)]].
  + exists (map_axiom (inj1 F1 F2) a), sigma.
    split; [left; exists a; split; [exact Ha | reflexivity] | reflexivity].
  + exists (map_axiom (inj2 F1 F2) a), sigma.
    split; [right; left; exists a; split; [exact Ha | reflexivity] | reflexivity].
  + exists a, sigma.
    split; [right; right; exact Ha | reflexivity].
Qed.

Lemma comb_prec_iff (X : Type) (m m' : itree (F1 + F2) X) :
prec2 comb_axioms m m' <-> prec Ax1 Ax2 Ax12 m m'.
Proof.
split; apply gprec_ext; intros Y c Hc; apply comb_axioms_inst, Hc.
Qed.

(* a complete combination is a complete effect *)
Theorem comb_A [M : MONAD] (den : MONAD_MORPHISM (itree_monad (F1 + F2)) M) :
completeness Ax1 Ax2 Ax12 den -> hyp_A comb_axioms den.
Proof.
intros H X u u' Hle.
apply comb_prec_iff, H, Hle.
Qed.

End Combine.

Arguments comb_axioms [F1 F2] Ax1 Ax2 Ax12 a.

(* an axiom stays sound when carried by an injection *)
Lemma map_axiom_sound [F G : Type -> Type] [M : MONAD]
  (den : MONAD_MORPHISM (itree_monad G) M) (den' : MONAD_MORPHISM (itree_monad F) M)
  (inj : forall Y, itree F Y -> itree G Y) :
(forall Y (m : itree F Y), den Y (inj Y m) = den' Y m) ->
forall a, axiom_sound den' a -> axiom_sound den (map_axiom inj a).
Proof.
intros Hinj a H Y g Hp.
cbn [map_axiom ax_prem_l ax_prem_r ax_concl_l ax_concl_r ax_vars ax_index] in *.
rewrite !Hinj.
apply H.
intro j.
specialize (Hp j).
rewrite !Hinj in Hp.
exact Hp.
Qed.

Arguments map_axiom_sound [F G M] den den' inj _ a _.

Theorem comb_axioms_sound [F1 F2 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop) [M : MONAD]
  (den : MONAD_MORPHISM (itree_monad (F1 + F2)) M)
  (den1 : MONAD_MORPHISM (itree_monad F1) M) (den2 : MONAD_MORPHISM (itree_monad F2) M) :
(forall Y m, den Y (inj1 F1 F2 Y m) = den1 Y m) ->
(forall Y m, den Y (inj2 F1 F2 Y m) = den2 Y m) ->
(forall a, Ax1 a -> axiom_sound den1 a) ->
(forall a, Ax2 a -> axiom_sound den2 a) ->
(forall a, Ax12 a -> axiom_sound den a) ->
forall a, comb_axioms Ax1 Ax2 Ax12 a -> axiom_sound den a.
Proof.
intros H1 H2 S1 S2 S12 a [(a1 & Ha & ->) | [(a2 & Ha & ->) | Ha]].
- apply (map_axiom_sound den den1 _ H1), S1, Ha.
- apply (map_axiom_sound den den2 _ H2), S2, Ha.
- apply S12, Ha.
Qed.
