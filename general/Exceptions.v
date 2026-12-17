From Stdlib Require Import FunctionalExtensionality.
From Itree Require Export Denote.
From General Require Export MainTheorem Soundness ExceptT.

Local Close Scope nat_scope.

(* the effect Exceptions: raise e, with a result in the empty set *)
Inductive exc_effect (Exc : Type) : Type -> Type :=
| Raise : Exc -> exc_effect Exc Empty_set.

Arguments Raise [Exc] e.

(* Exceptions over any effect E2 *)
Section Exceptions.

Variable Exc : Type.

Definition fraise [X : Type] (e : Exc) : itree (exc_effect Exc) X :=
impure (Raise e) (fun v : Empty_set => match v with end).

(* Exceptions have no axioms *)
Definition AxE (a : axiom (exc_effect Exc)) : Prop := False.

(* the leaves of the normal form: ret x or raise e *)
Definition ellE [X : Type] (a : X + Exc) : itree (exc_effect Exc) X :=
match a with
| inl x => fret x
| inr e => fraise e
end.

(* the normal form: nothing on top, E2 in the middle, ret x or raise e at the leaves *)
Definition nf_exc : normal_form (exc_effect Exc) := {|
  nf_C := unit;
  nf_p := fret tt;
  nf_L := fun X => (X + Exc)%type;
  nf_ell := fun X a => ellE a
|}.

(* the denotation of trees of Exceptions in the exception monad over M *)
Section Denote.

Variable M : MONAD.

Definition denote_exc_effect (X Y : Type) (fy : exc_effect Exc Y)
  (k : Y -> exceptT_monad M Exc X) : exceptT_monad M Exc X :=
match fy with
| Raise e => raise e
end.

Arguments denote_exc_effect [X Y] fy k.

Lemma denote_exc_effect_bind (X Y Z : Type) (fz : exc_effect Exc Z)
  (m : Z -> exceptT_monad M Exc X) (f : X -> exceptT_monad M Exc Y) :
denote_exc_effect fz (fun z => do x <- m z; f x) =
do x <- denote_exc_effect fz (fun z => m z); f x.
Proof.
destruct fz.
symmetry.
apply raise_bind.
Qed.

Lemma denote_exc_effect_is_continuous (X Y : Type) (fy : exc_effect Exc Y) :
@is_continuous (EXP_DCPO Y (exceptT_monad M Exc X)) (exceptT_monad M Exc X)
  (denote_exc_effect fy).
Proof.
destruct fy as [e].
exact (cst_is_continuous (P1 := EXP_DCPO Empty_set (exceptT_monad M Exc X)) (raise e)).
Qed.

Definition denote_exc_mmor :
MONAD_MORPHISM (itree_monad (exc_effect Exc)) (exceptT_monad M Exc) :=
denote_monad_mmor _ _ denote_exc_effect
  (fun X Y Z fz m f => @denote_exc_effect_bind X Y Z fz m f)
  denote_exc_effect_is_continuous.

Lemma denote_fraise (X : Type) (e : Exc) : denote_exc_mmor X (fraise e) = raise e.
Proof.
unfold fraise.
cbn [mmor denote_exc_mmor denote_monad_mmor].
rewrite denote_monad_impure.
reflexivity.
Qed.

Lemma denote_ellE (X : Type) (a : X + Exc) : denote_exc_mmor X (ellE a) = ret M a.
Proof.
destruct a as [x | e].
- exact (mmor_ret denote_exc_mmor x).
- apply denote_fraise.
Qed.

End Denote.

Variable F2 : Type -> Type.

Variable Ax2 : axiom F2 -> Prop.

(* the sum: no axioms relate Exceptions and E2 *)
Definition no_axioms12 (a : axiom (exc_effect Exc + F2)) : Prop := False.

Lemma inj1_fraise (X Y : Type) (e : Exc) (f : X -> itree (exc_effect Exc + F2) Y) :
fbind (inj1 _ F2 X (fraise e)) f = inj1 _ F2 Y (fraise e).
Proof.
unfold inj1, fraise.
rewrite !itree_in_left_impure, fbind_impure.
f_equal.
extensionality v.
destruct v.
Qed.

(* the trigger of an operation, through the injections *)

Lemma trigger_inl (e : Exc) :
@trigger (exc_effect Exc + F2) Empty_set
  (@inl (exc_effect Exc Empty_set) (F2 Empty_set) (Raise e)) =
inj1 _ F2 Empty_set (fraise e).
Proof.
unfold inj1, fraise, trigger.
rewrite itree_in_left_impure.
f_equal.
extensionality v.
destruct v.
Qed.

Lemma trigger_inr (Y : Type) (o : F2 Y) :
@trigger (exc_effect Exc + F2) Y (@inr (exc_effect Exc Y) (F2 Y) o) =
inj2 (exc_effect Exc) F2 Y (trigger o).
Proof.
unfold inj2, trigger.
rewrite itree_in_right_impure.
f_equal.
extensionality y.
symmetry.
apply itree_in_right_fret.
Qed.

(* handling: raise e is answered by ret (inr e), E2 is kept *)
Definition handle_mmor :
MONAD_MORPHISM (itree_monad (exc_effect Exc + F2)) (exceptT_monad (itree_monad F2) Exc) :=
itree_from_coproduct_mmor (denote_exc_mmor (itree_monad F2))
  (exceptT_lift_mmor (itree_monad F2) Exc).

(* back: a tree of E2 with values in X + Exc, as a normal form *)
Definition back [X : Type] (u : itree F2 (X + Exc)) : itree (exc_effect Exc + F2) X :=
fbind (inj2 _ F2 _ u) (fun a => inj1 _ F2 X (ellE a)).

Lemma back_is_continuous (X : Type) :
is_continuous (P1 := exceptT_monad (itree_monad F2) Exc X) (@back X).
Proof.
unfold back, inj2.
exact (comp_is_continuous _ _
  (@bind_continuous_fst (itree_monad (exc_effect Exc + F2)) (X + Exc) X
    (fun a => inj1 _ F2 X (ellE a)))
  (itree_in_right_is_continuous (exc_effect Exc) F2 (X + Exc))).
Qed.

Lemma back_strict (X : Type) : back (bot : exceptT_monad (itree_monad F2) Exc X) = fbot.
Proof.
unfold back.
change (bot : exceptT_monad (itree_monad F2) Exc X) with (@fbot F2 (X + Exc)).
rewrite (itree_in_right_fbot (exc_effect Exc) F2), fbind_fbot.
reflexivity.
Qed.

Lemma back_ret (X : Type) (x : X) :
back (ret (exceptT_monad (itree_monad F2) Exc) x) = fret x.
Proof.
unfold back.
change (ret (exceptT_monad (itree_monad F2) Exc) x) with (@fret F2 _ (@inl X Exc x)).
rewrite (itree_in_right_fret (exc_effect Exc) F2), fbind_fret_left.
cbn [ellE].
apply itree_in_left_fret.
Qed.

Lemma back_bind (X Y : Type) (u : exceptT_monad (itree_monad F2) Exc X)
  (k : X -> exceptT_monad (itree_monad F2) Exc Y) :
back (do x <- u; k x) = fbind (back u) (fun x => back (k x)).
Proof.
unfold back.
change (do x <- u; k x) with (fbind (u : itree F2 (X + Exc)) (@ext (itree_monad F2) Exc X Y k)).
rewrite itree_in_right_fbind, !fbind_assoc.
f_equal.
extensionality r.
destruct r as [x | e].
- cbn [ext ellE].
  rewrite itree_in_left_fret, fbind_fret_left.
  reflexivity.
- cbn [ext ellE].
  rewrite inj1_fraise.
  change (ret (itree_monad F2) (@inr Y Exc e)) with (@fret F2 _ (@inr Y Exc e)).
  rewrite (itree_in_right_fret (exc_effect Exc) F2), fbind_fret_left.
  reflexivity.
Qed.

Definition back_mmor :
MONAD_MORPHISM (exceptT_monad (itree_monad F2) Exc) (itree_monad (exc_effect Exc + F2)) :=
@Build_MONAD_MORPHISM (exceptT_monad (itree_monad F2) Exc)
  (itree_monad (exc_effect Exc + F2)) back back_is_continuous back_strict back_ret
  back_bind.

(* every tree is its normal form *)
Lemma back_handle (X : Type) (m : itree (exc_effect Exc + F2) X) :
back (handle_mmor X m) = m.
Proof.
change (back (handle_mmor X m)) with (mmor_comp back_mmor handle_mmor X m).
apply (mmor_trigger_unique (mmor_comp back_mmor handle_mmor)
  (mmor_id (itree_monad (exc_effect Exc + F2)))).
intros Y [o | o].
- destruct o as [e].
  rewrite trigger_inl.
  cbn [mmor mmor_comp mmor_id comp back_mmor handle_mmor itree_from_coproduct_mmor].
  rewrite itree_in_left_law, denote_fraise.
  unfold back, raise.
  change (ret (itree_monad F2) (@inr Empty_set Exc e))
   with (@fret F2 _ (@inr Empty_set Exc e)).
  rewrite (itree_in_right_fret (exc_effect Exc) F2), fbind_fret_left.
  reflexivity.
- rewrite trigger_inr.
  cbn [mmor mmor_comp mmor_id comp back_mmor handle_mmor itree_from_coproduct_mmor].
  unfold inj2 at 1.
  rewrite itree_in_right_law.
  cbn [mmor exceptT_lift_mmor].
  unfold back, exceptT_lift.
  cbn [bind ret itree_monad].
  rewrite itree_in_right_fbind, fbind_assoc.
  transitivity (fbind (inj2 (exc_effect Exc) F2 Y (trigger o)) fret);
   [ | apply fbind_fret_right].
  f_equal.
  extensionality y.
  rewrite (itree_in_right_fret (exc_effect Exc) F2), fbind_fret_left.
  apply itree_in_left_fret.
Qed.

Theorem exc_B : hyp_B AxE Ax2 no_axioms12 nf_exc.
Proof.
intros X m.
exists (fun _ => handle_mmor X m).
apply gequiv_eq.
unfold nf_N.
cbn [nf_p nf_ell nf_exc].
rewrite (itree_in_left_fret (exc_effect Exc) F2), fbind_fret_left.
symmetry.
apply back_handle.
Qed.

(* the model: Exceptions over the model M2 of E2 *)

Variable M2 : MONAD.

Variable den2 : MONAD_MORPHISM (itree_monad F2) M2.

Definition den_exc :
MONAD_MORPHISM (itree_monad (exc_effect Exc + F2)) (exceptT_monad M2 Exc) :=
itree_from_coproduct_mmor (denote_exc_mmor M2)
  (mmor_comp (exceptT_lift_mmor M2 Exc) den2).

Lemma den_inj1 (X : Type) (m : itree (exc_effect Exc) X) :
den_exc X (inj1 _ F2 X m) = denote_exc_mmor M2 X m.
Proof.
exact (itree_in_left_law (denote_exc_mmor M2)
  (mmor_comp (exceptT_lift_mmor M2 Exc) den2) X m).
Qed.

Lemma den_inj2 (X : Type) (m : itree F2 X) :
den_exc X (inj2 (exc_effect Exc) F2 X m) = exceptT_lift (den2 X m).
Proof.
exact (itree_in_right_law (denote_exc_mmor M2)
  (mmor_comp (exceptT_lift_mmor M2 Exc) den2) X m).
Qed.

(* (C): the denotation of a normal form is that of its middle *)
Lemma den_N (X : Type) (u : unit -> itree F2 (X + Exc)) :
den_exc X (nf_N F2 nf_exc u) = den2 _ (u tt).
Proof.
unfold nf_N.
cbn [nf_C nf_L nf_p nf_ell nf_exc].
rewrite (den_bind den_exc), den_inj1.
assert (Hr : denote_exc_mmor M2 unit (fret tt) = ret (exceptT_monad M2 Exc) tt)
 by exact (mmor_ret (denote_exc_mmor M2) tt).
rewrite Hr, ret_left.
rewrite (den_bind den_exc), den_inj2, lift_bind.
transitivity (do a <- den2 _ (u tt); ret M2 a);
 [ | exact (@ret_right M2 (X + Exc) (den2 _ (u tt)))].
f_equal.
extensionality a.
rewrite den_inj1.
apply denote_ellE.
Qed.

Theorem exc_C : hyp_C den2 den_exc nf_exc.
Proof.
intros X u u' H [].
rewrite !den_N in H.
exact H.
Qed.

(* (S) *)

(* the axioms of E2, sound in M2 for every substitution, stay sound after lifting *)
Lemma lift_axiom_sound (a : axiom F2) :
axiom_sound den2 a -> axiom_sound (mmor_comp (exceptT_lift_mmor M2 Exc) den2) a.
Proof.
intros H Y g Hp.
change (mmor (mmor_comp (exceptT_lift_mmor M2 Exc) den2) ?V ?u)
 with (exceptT_lift (M := M2) (Exc := Exc) (den2 V u)) in *.
rewrite !lift_bind.
apply (H (Y + Exc)%type g).
intro j.
specialize (Hp j).
rewrite !lift_bind in Hp.
exact Hp.
Qed.

Theorem exc_S :
(forall a, Ax2 a -> axiom_sound den2 a) -> hyp_S AxE Ax2 no_axioms12 den_exc.
Proof.
intros H2 X m m'.
apply (gprec_sound den_exc).
intros Y c [Hc | [Hc | Hc]].
- destruct Hc as (a & sigma & [] & _).
- exact (instances_sound_inj den_exc (mmor_comp (exceptT_lift_mmor M2 Exc) den2)
    (inj2 _ F2) den_inj2 Ax2 (fun a Ha => lift_axiom_sound (H2 a Ha)) Y c Hc).
- destruct Hc as (a & sigma & [] & _).
Qed.

(* Exceptions over E2 is complete when E2 is complete and its axioms are sound *)
Theorem exc_complete :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
completeness AxE Ax2 no_axioms12 den_exc.
Proof.
intros HA H2.
exact (@main_theorem _ _ AxE Ax2 no_axioms12 _ den2 _ den_exc
  (exc_S H2) HA nf_exc exc_B exc_C).
Qed.

End Exceptions.
