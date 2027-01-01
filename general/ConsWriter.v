From Stdlib Require Import FunctionalExtensionality.
From General Require Export Conservative Writer.

Local Close Scope nat_scope.

(* Writer over any E2 is conservative over E2 (A2) and over Writer (A3) *)
Section ConsWriter.

Variable W : monoid.

(* A2: the lift reflects the order *)
Lemma writerT_lift_reflects (M2 : MONAD) (X : Type) (a b : M2 X) :
ord (writerT_lift (W:=W) a) (writerT_lift (W:=W) b) -> ord a b.
Proof.
intro H.
assert (Hback : forall c : M2 X, c =
  @bind M2 (X * W)%type X (writerT_lift (W:=W) c) (fun p => ret M2 (fst p))).
{ intro c.
  unfold writerT_lift.
  rewrite bind_assoc.
  transitivity (do x <- c; ret M2 x); [symmetry; apply ret_right | ].
  f_equal.
  extensionality x.
  rewrite ret_left.
  reflexivity. }
rewrite (Hback a), (Hback b).
apply bind_mono; [exact H | intro p; apply refl].
Qed.

Theorem writer_conservative2 [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree F2 X),
prec (AxW W) Ax2 (commuting (writer_effect W) F2)
  (inj2 (writer_effect W) F2 X u) (inj2 (writer_effect W) F2 X u') <->
prec2 Ax2 u u'.
Proof.
intros HA H2.
apply (@conservative2_lift _ _ (AxW W) Ax2 (commuting (writer_effect W) F2) M2 _
  den2 (den_writer W den2) (writerT_lift_mmor M2 W)).
- exact (@writer_S W F2 Ax2 M2 den2 H2).
- exact (@writerT_lift_reflects M2).
- exact (den_inj2 W den2).
- exact HA.
Qed.

(* A3: the writer transformer applied to a morphism *)
Section Map.

Variables MA MB : MONAD.

Variable phi : MONAD_MORPHISM MA MB.

Definition writerT_map (X : Type) (m : writerT_monad MA W X) : writerT_monad MB W X :=
phi _ m.

Arguments writerT_map [X] m.

Lemma writerT_map_ret (X : Type) (x : X) :
writerT_map (ret (writerT_monad MA W) x) = ret (writerT_monad MB W) x.
Proof.
exact (mmor_ret phi (x, munit)).
Qed.

Lemma writerT_map_bind (X Y : Type) (m : writerT_monad MA W X)
  (f : X -> writerT_monad MA W Y) :
writerT_map (do x <- m; f x) = do x <- writerT_map m; writerT_map (f x).
Proof.
unfold writerT_map.
cbn [bind writerT_monad].
unfold writerT_bind.
rewrite (mmor_bind phi).
f_equal.
extensionality p.
unfold after.
rewrite (mmor_bind phi).
f_equal.
extensionality q.
apply (mmor_ret phi).
Qed.

Definition writerT_map_mmor : MONAD_MORPHISM (writerT_monad MA W) (writerT_monad MB W) := {|
  mmor := writerT_map;
  mmor_continuous := fun X => mmor_continuous phi _;
  mmor_strict := fun X => mmor_strict phi _;
  mmor_ret := writerT_map_ret;
  mmor_bind := writerT_map_bind
|}.

(* by uniqueness: the denotation in the image monad is the image of the denotation *)
Lemma denote_writer_map (X : Type) (u : itree (writer_effect W) X) :
denote_writer_mmor W MB X u = writerT_map (denote_writer_mmor W MA X u).
Proof.
apply (mmor_trigger_unique (denote_writer_mmor W MB)
  (mmor_comp writerT_map_mmor (denote_writer_mmor W MA))).
intros Y o.
destruct o as [w].
change (trigger (Tell w)) with (ftell W w).
rewrite (denote_ftell W MB).
cbn [mmor mmor_comp writerT_map_mmor comp].
rewrite (denote_ftell W MA).
unfold writerT_map, tell.
symmetry.
exact (mmor_ret phi (tt, w)).
Qed.

End Map.

Arguments writerT_map [MA MB] phi [X] m.
Arguments writerT_map_mmor [MA MB] phi.

Theorem writer_conservative1 [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
separates M2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree (writer_effect W) X),
prec (AxW W) Ax2 (commuting (writer_effect W) F2)
  (inj1 (writer_effect W) F2 X u) (inj1 (writer_effect W) F2 X u') <->
gprec (instances (fun Y m => m) (AxW W)) u u'.
Proof.
intros Hsep H2.
apply (@conservative1_transfer _ _ (AxW W) Ax2 (commuting (writer_effect W) F2)
  (commuting (writer_effect W) no_effect) _ _
  (den_writer W den0) (den_writer W den2) (writerT_map_mmor (phi0 M2))).
- exact (@writer_S W F2 Ax2 M2 den2 H2).
- intros a (A & B & o1 & o2 & _).
  destruct o2.
- exact (writer_complete W no_effect_A no_effect_sound).
- exact (fun X => @phi0_reflects M2 Hsep (X * W)%type).
- intros X u.
  rewrite (den_inj1 W den2), (den_inj1 W den0).
  apply denote_writer_map.
Qed.

End ConsWriter.
