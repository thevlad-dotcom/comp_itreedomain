From Stdlib Require Import FunctionalExtensionality.
From Monad Require Export Monad.
From General Require Import ExceptT.

(* a monoid *)
Record monoid : Type := {
  mcar :> Type;
  mop : mcar -> mcar -> mcar;
  munit : mcar;
  mop_assoc : forall u v w, mop (mop u v) w = mop u (mop v w);
  munit_l : forall w, mop munit w = w;
  munit_r : forall w, mop w munit = w
}.

Arguments mop [m] u v.
Arguments munit {m}.

(* the writer monad transformer: X is sent to M (X * W) *)
Section WriterT.

Variable M : MONAD.

Variable W : monoid.

Definition writerT_functor (X : Type) : CPO := M (X * W)%type.

Definition writerT_ret (X : Type) (x : X) : writerT_functor X := ret M (x, munit).

Arguments writerT_ret [X] x.

(* the continuation, with its output added to the output w already produced *)
Definition after [X Y : Type] (k : X -> writerT_functor Y) (p : X * W) :
M (Y * W)%type :=
do q <- k (fst p); ret M (fst q, mop (snd p) (snd q)).

Definition writerT_bind (X Y : Type) (m : writerT_functor X)
  (k : X -> writerT_functor Y) : writerT_functor Y :=
do p <- m; after k p.

Arguments writerT_bind [X Y] m k.

Lemma after_is_continuous (X Y : Type) :
is_continuous (P1 := EXP_DCPO X (writerT_functor Y))
  (P2 := EXP_DCPO (X * W) (M (Y * W)%type)) (@after X Y).
Proof.
apply (exp_pointwise_continuous (C := M (Y * W)%type)).
intro p.
exact (comp_is_continuous _ _
  (@bind_continuous_fst M (Y * W) (Y * W) (fun q => ret M (fst q, mop (snd p) (snd q))))
  (apply_exp_cont (B := writerT_functor Y) (fst p))).
Qed.

Lemma writerT_bind_continuous_fst (X Y : Type) (k : X -> writerT_functor Y) :
is_continuous (fun m : writerT_functor X => writerT_bind m k).
Proof.
exact (@bind_continuous_fst M (X * W) (Y * W) (after k)).
Qed.

Lemma writerT_bind_continuous_snd (X Y : Type) (m : writerT_functor X) :
@is_continuous (EXP_DCPO X (writerT_functor Y)) (writerT_functor Y)
  (fun k => writerT_bind m k).
Proof.
exact (comp_is_continuous _ _ (@bind_continuous_snd M (X * W) (Y * W) m)
  (@after_is_continuous X Y)).
Qed.

Lemma writerT_bind_strict (X Y : Type) (k : X -> writerT_functor Y) :
writerT_bind (bot : writerT_functor X) k = bot.
Proof.
apply bind_strict.
Qed.

Lemma writerT_ret_right (X : Type) (m : writerT_functor X) :
writerT_bind m (@writerT_ret X) = m.
Proof.
unfold writerT_bind, after, writerT_ret.
transitivity (do p <- m; ret M p); [ | apply ret_right].
f_equal.
extensionality p.
rewrite ret_left.
cbn [fst snd].
rewrite munit_r.
now destruct p.
Qed.

Lemma writerT_ret_left (X Y : Type) (x : X) (k : X -> writerT_functor Y) :
writerT_bind (writerT_ret x) k = k x.
Proof.
unfold writerT_bind, after, writerT_ret.
rewrite ret_left.
cbn [fst snd].
transitivity (do q <- k x; ret M q); [ | apply ret_right].
f_equal.
extensionality q.
rewrite munit_l.
now destruct q.
Qed.

Lemma writerT_bind_assoc (X Y Z : Type) (m : writerT_functor X)
  (f : X -> writerT_functor Y) (g : Y -> writerT_functor Z) :
writerT_bind (writerT_bind m f) g = writerT_bind m (fun x => writerT_bind (f x) g).
Proof.
unfold writerT_bind, after.
rewrite bind_assoc.
f_equal.
extensionality p.
rewrite !bind_assoc.
f_equal.
extensionality q.
rewrite ret_left, bind_assoc.
cbn [fst snd].
f_equal.
extensionality q'.
rewrite ret_left.
cbn [fst snd].
rewrite mop_assoc.
reflexivity.
Qed.

Definition writerT_monad : MONAD := {|
  functor := writerT_functor;
  ret := writerT_ret;
  bind := writerT_bind;
  bind_continuous_fst := writerT_bind_continuous_fst;
  bind_continuous_snd := writerT_bind_continuous_snd;
  bind_strict := writerT_bind_strict;
  ret_right := writerT_ret_right;
  ret_left := writerT_ret_left;
  bind_assoc := writerT_bind_assoc
|}.

(* the lift of a computation of M: it outputs the unit *)
Definition writerT_lift (X : Type) (m : M X) : writerT_monad X :=
do x <- m; ret M (x, munit).

Arguments writerT_lift [X] m.

Lemma writerT_lift_is_continuous (X : Type) : is_continuous (@writerT_lift X).
Proof.
exact (@bind_continuous_fst M X (X * W) (fun x => ret M (x, munit))).
Qed.

Lemma writerT_lift_strict (X : Type) : writerT_lift (bot : M X) = bot.
Proof.
exact (@bind_strict M X (X * W) (fun x => ret M (x, munit))).
Qed.

Lemma writerT_lift_ret (X : Type) (x : X) :
writerT_lift (ret M x) = ret writerT_monad x.
Proof.
exact (@ret_left M X (X * W) x (fun y => ret M (y, munit))).
Qed.

(* a bind after a lift *)
Lemma lift_bind (X Y : Type) (m : M X) (k : X -> writerT_monad Y) :
(do x <- writerT_lift m; k x) = do x <- m; k x.
Proof.
cbn [bind writerT_monad].
unfold writerT_bind, writerT_lift, after.
rewrite bind_assoc.
f_equal.
extensionality x.
rewrite ret_left.
cbn [fst snd].
transitivity (@bind M (Y * W) (Y * W) (k x) (fun q => ret M q)); [ | apply ret_right].
f_equal.
extensionality q.
rewrite munit_l.
now destruct q.
Qed.

Lemma writerT_lift_bind (X Y : Type) (m : M X) (f : X -> M Y) :
writerT_lift (do x <- m; f x) = do x <- writerT_lift m; writerT_lift (f x).
Proof.
rewrite lift_bind.
exact (@bind_assoc M X Y (Y * W) m f (fun y => ret M (y, munit))).
Qed.

Definition writerT_lift_mmor : MONAD_MORPHISM M writerT_monad := {|
  mmor := writerT_lift;
  mmor_continuous := writerT_lift_is_continuous;
  mmor_strict := writerT_lift_strict;
  mmor_ret := writerT_lift_ret;
  mmor_bind := writerT_lift_bind
|}.

(* writing an output *)
Definition tell (w : W) : writerT_monad unit := ret M (tt, w).

(* a bind after tell w: w is added in front of the output *)
Lemma tell_bind (X : Type) (w : W) (k : unit -> writerT_monad X) :
(do x <- tell w; k x) =
@bind M (X * W) (X * W) (k tt) (fun q => ret M (fst q, mop w (snd q))).
Proof.
cbn [bind writerT_monad].
unfold writerT_bind, tell, after.
rewrite ret_left.
reflexivity.
Qed.

End WriterT.

Arguments writerT_lift [M W X] m.
Arguments tell [M W] w.
