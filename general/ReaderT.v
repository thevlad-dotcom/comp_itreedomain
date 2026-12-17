From Stdlib Require Import FunctionalExtensionality.
From Monad Require Export Monad.
From General Require Import ExceptT.

(* the reader monad transformer: X is sent to R -> M X *)
Section ReaderT.

Variable M : MONAD.

Variable R : Type.

Definition readerT_functor (X : Type) : CPO := EXP_CPO R (M X).

Definition readerT_ret (X : Type) (x : X) : readerT_functor X := fun _ => ret M x.

Arguments readerT_ret [X] x.

Definition readerT_bind (X Y : Type) (m : readerT_functor X)
  (k : X -> readerT_functor Y) : readerT_functor Y :=
fun r => do x <- m r; k x r.

Arguments readerT_bind [X Y] m k.

Lemma readerT_bind_continuous_fst (X Y : Type) (k : X -> readerT_functor Y) :
is_continuous (fun m : readerT_functor X => readerT_bind m k).
Proof.
apply (exp_pointwise_continuous (C := M Y)).
intro r.
exact (comp_is_continuous _ _ (@bind_continuous_fst M X Y (fun x => k x r))
  (apply_exp_cont (B := M X) r)).
Qed.

(* fixing the environment of the results of a continuation *)
Lemma at_env_continuous (X Y : Type) (r : R) :
@is_continuous (EXP_DCPO X (readerT_functor Y)) (EXP_DCPO X (M Y))
  (fun k x => k x r).
Proof.
apply (exp_pointwise_continuous (C := M Y)).
intro x.
exact (comp_is_continuous _ _ (apply_exp_cont (B := M Y) r)
  (apply_exp_cont (B := readerT_functor Y) x)).
Qed.

Lemma readerT_bind_continuous_snd (X Y : Type) (m : readerT_functor X) :
@is_continuous (EXP_DCPO X (readerT_functor Y)) (readerT_functor Y)
  (fun k => readerT_bind m k).
Proof.
apply (exp_pointwise_continuous (C := M Y)).
intro r.
exact (comp_is_continuous _ _ (@bind_continuous_snd M X Y (m r))
  (@at_env_continuous X Y r)).
Qed.

Lemma readerT_bind_strict (X Y : Type) (k : X -> readerT_functor Y) :
readerT_bind (bot : readerT_functor X) k = bot.
Proof.
extensionality r.
exact (@bind_strict M X Y (fun x => k x r)).
Qed.

Lemma readerT_ret_right (X : Type) (m : readerT_functor X) :
readerT_bind m (@readerT_ret X) = m.
Proof.
extensionality r.
exact (@ret_right M X (m r)).
Qed.

Lemma readerT_ret_left (X Y : Type) (x : X) (k : X -> readerT_functor Y) :
readerT_bind (readerT_ret x) k = k x.
Proof.
extensionality r.
exact (@ret_left M X Y x (fun y => k y r)).
Qed.

Lemma readerT_bind_assoc (X Y Z : Type) (m : readerT_functor X)
  (f : X -> readerT_functor Y) (g : Y -> readerT_functor Z) :
readerT_bind (readerT_bind m f) g = readerT_bind m (fun x => readerT_bind (f x) g).
Proof.
extensionality r.
exact (@bind_assoc M X Y Z (m r) (fun x => f x r) (fun y => g y r)).
Qed.

Definition readerT_monad : MONAD := {|
  functor := readerT_functor;
  ret := readerT_ret;
  bind := readerT_bind;
  bind_continuous_fst := readerT_bind_continuous_fst;
  bind_continuous_snd := readerT_bind_continuous_snd;
  bind_strict := readerT_bind_strict;
  ret_right := readerT_ret_right;
  ret_left := readerT_ret_left;
  bind_assoc := readerT_bind_assoc
|}.

(* the lift of a computation of M *)
Definition readerT_lift (X : Type) (m : M X) : readerT_monad X := fun _ => m.

Arguments readerT_lift [X] m.

Lemma readerT_lift_is_continuous (X : Type) : is_continuous (@readerT_lift X).
Proof.
apply (exp_pointwise_continuous (C := M X)).
intro r.
exact (@id_is_continuous (M X)).
Qed.

Definition readerT_lift_mmor : MONAD_MORPHISM M readerT_monad := {|
  mmor := readerT_lift;
  mmor_continuous := readerT_lift_is_continuous;
  mmor_strict := fun X => eq_refl;
  mmor_ret := fun X x => eq_refl;
  mmor_bind := fun X Y m f => eq_refl
|}.

(* reading the environment *)
Definition ask : readerT_monad R := fun r => ret M r.

(* a bind, at an environment *)
Lemma readerT_bind_at (X Y : Type) (m : readerT_monad X) (f : X -> readerT_monad Y)
  (r : R) :
(do x <- m; f x) r = do x <- m r; f x r.
Proof.
reflexivity.
Qed.

End ReaderT.

Arguments readerT_lift [M R X] m.
Arguments ask [M R].
