From Stdlib Require Import FunctionalExtensionality.
From General Require Export ProbLoops Lemma1 State.

(* Lemma 4 on von Neumann's trick: in every combination with Probability as second effect *)
Corollary vN_comb [F1 : Type -> Type] (Ax1 : axiom F1 -> Prop)
  (Ax12 : axiom (F1 + prob_effect) -> Prop) :
pequiv Ax1 AxP Ax12 (inj2 F1 prob_effect bool vNP) (inj2 F1 prob_effect bool (fflip halfP)).
Proof.
destruct vN_prob as [H H'].
split; apply lemma1; assumption.
Qed.

(* Lemma 8 on State: the denotation is determined by get and put *)
Corollary state_den_unique (S : Type) (M : MONAD)
  (h : MONAD_MORPHISM (itree_monad (stateT_effect S)) (stateT_monad S M)) :
h S (trigger (@Get S)) = get -> (forall s, h unit (trigger (@Put S s)) = put s) ->
forall X (m : itree (stateT_effect S) X), h X m = denote_stateT_mmor S M X m.
Proof.
intros Hg Hp.
apply mmor_trigger_unique.
intros Y o.
destruct o.
- rewrite Hg.
  cbn [mmor denote_stateT_mmor denote_monad_mmor].
  unfold trigger.
  rewrite denote_monad_impure.
  extensionality s.
  cbn [denote_stateT_effect].
  rewrite denote_monad_fret.
  reflexivity.
- rewrite Hp.
  cbn [mmor denote_stateT_mmor denote_monad_mmor].
  unfold trigger.
  rewrite denote_monad_impure.
  extensionality s'.
  cbn [denote_stateT_effect].
  rewrite denote_monad_fret.
  reflexivity.
Qed.

(* freeness, existence: operations sent to chosen elements of a monad *)
Definition free_g [F : Type -> Type] [M : MONAD] (h : forall Y, F Y -> M Y) :
forall X Y, F Y -> (Y -> M X) -> M X :=
fun X Y o k => do y <- h Y o; k y.

Arguments free_g [F M] h X Y _ _.

Lemma free_g_bind [F : Type -> Type] [M : MONAD] (h : forall Y, F Y -> M Y) :
forall X Y Z fz m (f : X -> M Y),
free_g h Y Z fz (fun z => do x <- m z; f x) =
do x <- free_g h X Z fz (fun z => m z); f x.
Proof.
intros X Y Z fz m f.
unfold free_g.
rewrite bind_assoc.
reflexivity.
Qed.

Lemma free_g_cont [F : Type -> Type] [M : MONAD] (h : forall Y, F Y -> M Y) :
forall X Y fy, @is_continuous (EXP_DCPO Y (M X)) (M X) (free_g h X Y fy).
Proof.
intros X Y fy.
apply bind_continuous_snd.
Qed.

Definition free_mmor [F : Type -> Type] [M : MONAD] (h : forall Y, F Y -> M Y) :
MONAD_MORPHISM (itree_monad F) M :=
denote_monad_mmor F M (free_g h) (free_g_bind h) (free_g_cont h).

Lemma free_mmor_trigger [F : Type -> Type] [M : MONAD] (h : forall Y, F Y -> M Y)
  (Y : Type) (o : F Y) :
free_mmor h Y (trigger o) = h Y o.
Proof.
cbn [mmor free_mmor denote_monad_mmor].
unfold trigger.
rewrite denote_monad_impure.
unfold free_g.
etransitivity; [ | apply ret_right].
f_equal.
extensionality y.
apply denote_monad_fret.
Qed.

(* freeness: a unique monad morphism with given values on the triggers *)
Theorem freeness [F : Type -> Type] [M : MONAD] (h : forall Y, F Y -> M Y) :
(forall Y (o : F Y), free_mmor h Y (trigger o) = h Y o) /\
forall t : MONAD_MORPHISM (itree_monad F) M,
  (forall Y (o : F Y), t Y (trigger o) = h Y o) ->
  forall X (m : itree F X), t X m = free_mmor h X m.
Proof.
split; [apply free_mmor_trigger | ].
intros t Ht.
apply mmor_trigger_unique.
intros Y o.
rewrite Ht, free_mmor_trigger.
reflexivity.
Qed.
