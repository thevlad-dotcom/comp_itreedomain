From Stdlib Require Import FunctionalExtensionality.
From General Require Export Conservative Exceptions.

Local Close Scope nat_scope.

(* Exceptions over any E2 are conservative over E2 (A2) and over Exceptions (A3) *)
Section ConsExc.

Variable Exc : Type.

(* A2: the lift reflects the order *)
Lemma exceptT_lift_reflects (M2 : MONAD) (X : Type) (a b : M2 X) :
ord (exceptT_lift (Exc:=Exc) a) (exceptT_lift (Exc:=Exc) b) -> ord a b.
Proof.
intro H.
assert (Hback : forall c : M2 X, c =
  @bind M2 (X + Exc)%type X (exceptT_lift (Exc:=Exc) c)
    (fun r => match r with inl x => ret M2 x | inr _ => bot end)).
{ intro c.
  unfold exceptT_lift.
  rewrite bind_assoc.
  transitivity (do x <- c; ret M2 x); [symmetry; apply ret_right | ].
  f_equal.
  extensionality x.
  rewrite ret_left.
  reflexivity. }
rewrite (Hback a), (Hback b).
apply bind_mono; [exact H | intro r; apply refl].
Qed.

Theorem exc_conservative2 [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree F2 X),
prec (AxE (Exc:=Exc)) Ax2 (no_axioms12 F2)
  (inj2 (exc_effect Exc) F2 X u) (inj2 (exc_effect Exc) F2 X u') <->
prec2 Ax2 u u'.
Proof.
intros HA H2.
apply (@conservative2_lift _ _ (AxE (Exc:=Exc)) Ax2 (no_axioms12 F2) M2 _
  den2 (den_exc Exc den2) (exceptT_lift_mmor M2 Exc)).
- exact (@exc_S Exc F2 Ax2 M2 den2 H2).
- exact (@exceptT_lift_reflects M2).
- exact (den_inj2 Exc den2).
- exact HA.
Qed.

(* A3: the exception transformer applied to a morphism *)
Section Map.

Variables MA MB : MONAD.

Variable phi : MONAD_MORPHISM MA MB.

Definition exceptT_map (X : Type) (m : exceptT_monad MA Exc X) : exceptT_monad MB Exc X :=
phi _ m.

Arguments exceptT_map [X] m.

Lemma exceptT_map_ret (X : Type) (x : X) :
exceptT_map (ret (exceptT_monad MA Exc) x) = ret (exceptT_monad MB Exc) x.
Proof.
exact (mmor_ret phi (inl x)).
Qed.

Lemma exceptT_map_bind (X Y : Type) (m : exceptT_monad MA Exc X)
  (f : X -> exceptT_monad MA Exc Y) :
exceptT_map (do x <- m; f x) = do x <- exceptT_map m; exceptT_map (f x).
Proof.
unfold exceptT_map.
cbn [bind exceptT_monad].
unfold exceptT_bind.
rewrite (mmor_bind phi).
f_equal.
extensionality r.
destruct r as [x | e]; [reflexivity | ].
exact (mmor_ret phi (inr e)).
Qed.

Definition exceptT_map_mmor :
MONAD_MORPHISM (exceptT_monad MA Exc) (exceptT_monad MB Exc) := {|
  mmor := exceptT_map;
  mmor_continuous := fun X => mmor_continuous phi _;
  mmor_strict := fun X => mmor_strict phi _;
  mmor_ret := exceptT_map_ret;
  mmor_bind := exceptT_map_bind
|}.

(* by uniqueness: the denotation in the image monad is the image of the denotation *)
Lemma denote_exc_map (X : Type) (u : itree (exc_effect Exc) X) :
denote_exc_mmor Exc MB X u = exceptT_map (denote_exc_mmor Exc MA X u).
Proof.
apply (mmor_trigger_unique (denote_exc_mmor Exc MB)
  (mmor_comp exceptT_map_mmor (denote_exc_mmor Exc MA))).
intros Y o.
cbn [mmor mmor_comp exceptT_map_mmor denote_exc_mmor denote_monad_mmor comp].
unfold trigger.
rewrite !denote_monad_impure.
destruct o as [e].
cbn [denote_exc_effect].
unfold raise, exceptT_map.
symmetry.
exact (mmor_ret phi (inr e)).
Qed.

End Map.

Arguments exceptT_map [MA MB] phi [X] m.
Arguments exceptT_map_mmor [MA MB] phi.

Theorem exc_conservative1 [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
separates M2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree (exc_effect Exc) X),
prec (AxE (Exc:=Exc)) Ax2 (no_axioms12 F2)
  (inj1 (exc_effect Exc) F2 X u) (inj1 (exc_effect Exc) F2 X u') <->
gprec (instances (fun Y m => m) (AxE (Exc:=Exc))) u u'.
Proof.
intros Hsep H2.
apply (@conservative1_transfer _ _ (AxE (Exc:=Exc)) Ax2 (no_axioms12 F2)
  (no_axioms12 no_effect) _ _
  (den_exc Exc den0) (den_exc Exc den2) (exceptT_map_mmor (phi0 M2))).
- exact (@exc_S Exc F2 Ax2 M2 den2 H2).
- intros a [].
- exact (exc_complete Exc no_effect_A no_effect_sound).
- exact (fun X => @phi0_reflects M2 Hsep (X + Exc)%type).
- intros X u.
  rewrite (den_inj1 Exc den2), (den_inj1 Exc den0).
  apply denote_exc_map.
Qed.

End ConsExc.
