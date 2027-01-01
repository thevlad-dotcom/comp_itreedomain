From Stdlib Require Import FunctionalExtensionality.
From General Require Export Consequences StateAlone.

Local Close Scope nat_scope.

(* tools for A2 and A3: conservativity of the combinations of the development *)

(* completeness depends only on the functions of the interpretation *)
Lemma complete_ext [G : Type -> Type] [M : MONAD] (Inst : forall X, clause G X -> Prop)
  (theta theta' : MONAD_MORPHISM (itree_monad G) M) :
(forall X (m : itree G X), theta X m = theta' X m) ->
complete Inst theta -> complete Inst theta'.
Proof.
intros Heq Hc X m m' H.
apply Hc.
rewrite !Heq.
exact H.
Qed.

(* A2: conservativity over E2, when the combined model lifts the model of E2 *)
Theorem conservative2_lift [F1 F2 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop) [M2 M : MONAD]
  (den2 : MONAD_MORPHISM (itree_monad F2) M2)
  (theta : MONAD_MORPHISM (itree_monad (F1 + F2)) M) (lift : MONAD_MORPHISM M2 M) :
hyp_S Ax1 Ax2 Ax12 theta ->
(forall X (a b : M2 X), ord (lift X a) (lift X b) -> ord a b) ->
(forall X (u : itree F2 X), theta X (inj2 F1 F2 X u) = lift X (den2 X u)) ->
hyp_A Ax2 den2 ->
forall X (u u' : itree F2 X),
prec Ax1 Ax2 Ax12 (inj2 F1 F2 X u) (inj2 F1 F2 X u') <-> prec2 Ax2 u u'.
Proof.
intros HS Hr Hl HA.
apply (@conservative2 F1 F2 Ax1 Ax2 Ax12 M theta HS).
apply (@complete_ext _ _ _ (mmor_comp lift den2)).
- intros X u.
  symmetry.
  apply Hl.
- exact (complete_transfer den2 lift Hr _ HA).
Qed.

(* the handler of the effect with no operations *)
Definition no_handler (M : MONAD) (X Y : Type) (o : no_effect Y) (k : Y -> M X) : M X :=
match o with end.

(* the interpretation of the trees of the effect with no operations *)
Definition phi0 (M : MONAD) : MONAD_MORPHISM (itree_monad no_effect) M :=
denote_monad_mmor no_effect M (no_handler M)
  (fun X Y Z (fz : no_effect Z) m f => match fz with end)
  (fun X Y (fy : no_effect Y) => match fy with end).

(* a tree with no operations is either bot or a return *)
Lemma no_effect_cases (X : Type) (t : itree no_effect X) : t = fbot \/ exists x, t = fret x.
Proof.
destruct (fcases t) as [[[x ->] | [Y [fy _]]] | ->].
- right.
  exists x.
  reflexivity.
- destruct fy.
- left.
  reflexivity.
Qed.

(* a monad separates its returns when no return is bot and distinct values have unordered returns *)
Definition separates (M : MONAD) : Prop :=
(forall X (x : X), ~ ord (ret M x) bot) /\
(forall X (x y : X), ord (ret M x) (ret M y) -> x = y).

Lemma phi0_reflects (M : MONAD) :
separates M ->
forall X (t t' : itree no_effect X), ord (phi0 M X t) (phi0 M X t') -> ord t t'.
Proof.
intros [Hbot Hinj] X t t' H.
destruct (no_effect_cases X t) as [-> | [x ->]];
 [exact (bot_least (c := itree_monad no_effect X) t') | ].
assert (Hx : phi0 M X (fret x) = ret M x) by exact (mmor_ret (phi0 M) x).
rewrite Hx in H.
destruct (no_effect_cases X t') as [-> | [y ->]].
- assert (Hb : phi0 M X fbot = bot) by exact (mmor_strict (phi0 M) X).
  rewrite Hb in H.
  destruct (Hbot X x H).
- assert (Hy : phi0 M X (fret y) = ret M y) by exact (mmor_ret (phi0 M) y).
  rewrite Hy in H.
  rewrite (Hinj X x y H).
  apply refl.
Qed.

(* E1 alone is complete when E1 over the effect with no operations is complete *)
Section Alone.

Variable F1 : Type -> Type.

Variable Ax1 : axiom F1 -> Prop.

Variable Ax10 : axiom (F1 + no_effect) -> Prop.

Hypothesis Ax10_empty : forall a, ~ Ax10 a.

Variable M0 : MONAD.

Variable theta0 : MONAD_MORPHISM (itree_monad (F1 + no_effect)) M0.

(* forgetting the operations that do not exist *)
Definition back : MONAD_MORPHISM (itree_monad (F1 + no_effect)) (itree_monad F1) :=
itree_from_coproduct_mmor (mmor_id (itree_monad F1)) (phi0 (itree_monad F1)).

Lemma back_inj1 (X : Type) (u : itree F1 X) : back X (inj1 F1 no_effect X u) = u.
Proof.
exact (itree_in_left_law (mmor_id (itree_monad F1)) (phi0 (itree_monad F1)) X u).
Qed.

Theorem alone_complete :
completeness Ax1 Ax0 Ax10 theta0 ->
complete (instances (fun Y m => m) Ax1) (mmor_comp theta0 (itree_in_left_mmor F1 no_effect)).
Proof.
intros Hc X u u' H.
assert (Hp : prec Ax1 Ax0 Ax10 (inj1 F1 no_effect X u) (inj1 F1 no_effect X u'))
 by (apply Hc; exact H).
rewrite <- (back_inj1 X u), <- (back_inj1 X u').
apply (@gprec_map (F1 + no_effect) F1 back (comb_inst Ax1 Ax0 Ax10)
  (instances (fun Y m => m) Ax1)); [ | exact Hp].
intros Y c [Hi | [[a [_ [Ha _]]] | [a [_ [Ha _]]]]].
- apply (@instances_map (F1 + no_effect) F1 back) in Hi.
  replace (fun Y0 (m : itree F1 Y0) => back Y0 (inj1 F1 no_effect Y0 m))
   with (fun Y0 (m : itree F1 Y0) => m) in Hi; [exact Hi | ].
  extensionality Y0.
  extensionality m.
  symmetry.
  apply back_inj1.
- destruct Ha.
- destruct (Ax10_empty Ha).
Qed.

End Alone.

Arguments back F1 : clear implicits.
Arguments alone_complete [F1] Ax1 Ax10 _ [M0] theta0 _.

(* A3: conservativity over E1, when the combined model is the model of E1 alone, mapped *)
Theorem conservative1_transfer [F1 F2 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop)
  (Ax10 : axiom (F1 + no_effect) -> Prop) [M0 M : MONAD]
  (theta0 : MONAD_MORPHISM (itree_monad (F1 + no_effect)) M0)
  (theta : MONAD_MORPHISM (itree_monad (F1 + F2)) M) (Phi : MONAD_MORPHISM M0 M) :
hyp_S Ax1 Ax2 Ax12 theta ->
(forall a, ~ Ax10 a) -> completeness Ax1 Ax0 Ax10 theta0 ->
(forall X (a b : M0 X), ord (Phi X a) (Phi X b) -> ord a b) ->
(forall X (u : itree F1 X),
  theta X (inj1 F1 F2 X u) = Phi X (theta0 X (inj1 F1 no_effect X u))) ->
forall X (u u' : itree F1 X),
prec Ax1 Ax2 Ax12 (inj1 F1 F2 X u) (inj1 F1 F2 X u') <->
gprec (instances (fun Y m => m) Ax1) u u'.
Proof.
intros HS H10 Hc Hr Heq.
apply (@conservative1 F1 F2 Ax1 Ax2 Ax12 M theta HS).
apply (@complete_ext _ _ _
  (mmor_comp Phi (mmor_comp theta0 (itree_in_left_mmor F1 no_effect)))).
- intros X u.
  symmetry.
  apply Heq.
- apply (complete_transfer _ Phi Hr).
  exact (alone_complete Ax1 Ax10 H10 theta0 Hc).
Qed.
