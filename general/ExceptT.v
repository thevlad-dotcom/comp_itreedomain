From Monad Require Export Monad.

(* a map into a space of functions is continuous when each component is *)
Lemma exp_pointwise_continuous {P : DCPO} {D : Type} {C : DCPO} (f : P -> D -> C) :
(forall d, is_continuous (fun x => f x d)) ->
is_continuous (P2 := EXP_DCPO D C) f.
Proof.
intros Hc T Hd.
assert (Hm : is_monotonic (P2 := EXP_DCPO D C) f).
{ intros x y Hxy d.
  exact (continuous_implies_monotonic _ (Hc d) _ _ Hxy). }
assert (Hd' : is_directed (P := EXP_DCPO D C) (fmap T f))
 by exact (@monotonic_directed P (EXP_DCPO D C) T f Hm Hd).
split; [exact Hd' | ].
rewrite is_directed_lub by exact Hd'.
extensionality d.
destruct (Hc d T Hd) as [_ Heq].
rewrite Heq.
unfold proj.
rewrite <- fmap_comp.
reflexivity.
Qed.

(* the exception monad transformer: X is sent to M (X + Exc) *)
Section ExceptT.

Variable M : MONAD.

Variable Exc : Type.

Definition exceptT_functor (X : Type) : CPO := M (X + Exc)%type.

Definition exceptT_ret (X : Type) (x : X) : exceptT_functor X := ret M (inl x).

Arguments exceptT_ret [X] x.

(* the continuation extended to exceptions, which are passed on *)
Definition ext [X Y : Type] (k : X -> exceptT_functor Y) (r : X + Exc) :
M (Y + Exc)%type :=
match r with
| inl x => k x
| inr e => ret M (inr e)
end.

Definition exceptT_bind (X Y : Type) (m : exceptT_functor X)
  (k : X -> exceptT_functor Y) : exceptT_functor Y :=
do r <- m; ext k r.

Arguments exceptT_bind [X Y] m k.

Lemma ext_is_continuous (X Y : Type) :
is_continuous (P1 := EXP_DCPO X (exceptT_functor Y))
  (P2 := EXP_DCPO (X + Exc) (M (Y + Exc)%type)) (@ext X Y).
Proof.
apply exp_pointwise_continuous.
intros [x | e]; cbn [ext].
- exact (apply_exp_cont (B := exceptT_functor Y) x).
- exact (cst_is_continuous (P1 := EXP_DCPO X (exceptT_functor Y)) (ret M (inr e))).
Qed.

Lemma exceptT_bind_continuous_fst (X Y : Type) (k : X -> exceptT_functor Y) :
is_continuous (fun m : exceptT_functor X => exceptT_bind m k).
Proof.
exact (@bind_continuous_fst M (X + Exc) (Y + Exc) (ext k)).
Qed.

Lemma exceptT_bind_continuous_snd (X Y : Type) (m : exceptT_functor X) :
@is_continuous (EXP_DCPO X (exceptT_functor Y)) (exceptT_functor Y)
  (fun k => exceptT_bind m k).
Proof.
exact (comp_is_continuous _ _ (@bind_continuous_snd M (X + Exc) (Y + Exc) m)
  (@ext_is_continuous X Y)).
Qed.

Lemma exceptT_bind_strict (X Y : Type) (k : X -> exceptT_functor Y) :
exceptT_bind (bot : exceptT_functor X) k = bot.
Proof.
apply bind_strict.
Qed.

Lemma exceptT_ret_right (X : Type) (m : exceptT_functor X) :
exceptT_bind m (@exceptT_ret X) = m.
Proof.
unfold exceptT_bind.
transitivity (do r <- m; ret M r); [ | apply ret_right].
f_equal.
extensionality r.
now destruct r.
Qed.

Lemma exceptT_ret_left (X Y : Type) (x : X) (k : X -> exceptT_functor Y) :
exceptT_bind (exceptT_ret x) k = k x.
Proof.
unfold exceptT_bind, exceptT_ret.
rewrite ret_left.
reflexivity.
Qed.

Lemma exceptT_bind_assoc (X Y Z : Type) (m : exceptT_functor X)
  (f : X -> exceptT_functor Y) (g : Y -> exceptT_functor Z) :
exceptT_bind (exceptT_bind m f) g =
exceptT_bind m (fun x => exceptT_bind (f x) g).
Proof.
unfold exceptT_bind.
rewrite bind_assoc.
f_equal.
extensionality r.
destruct r as [x | e]; [reflexivity | ].
cbn [ext].
rewrite ret_left.
reflexivity.
Qed.

Definition exceptT_monad : MONAD := {|
  functor := exceptT_functor;
  ret := exceptT_ret;
  bind := exceptT_bind;
  bind_continuous_fst := exceptT_bind_continuous_fst;
  bind_continuous_snd := exceptT_bind_continuous_snd;
  bind_strict := exceptT_bind_strict;
  ret_right := exceptT_ret_right;
  ret_left := exceptT_ret_left;
  bind_assoc := exceptT_bind_assoc
|}.

(* the lift of a computation of M *)
Definition exceptT_lift (X : Type) (m : M X) : exceptT_monad X :=
do x <- m; ret M (inl x).

Arguments exceptT_lift [X] m.

Lemma exceptT_lift_is_continuous (X : Type) : is_continuous (@exceptT_lift X).
Proof.
exact (@bind_continuous_fst M X (X + Exc) (fun x => ret M (inl x))).
Qed.

Lemma exceptT_lift_strict (X : Type) : exceptT_lift (bot : M X) = bot.
Proof.
exact (@bind_strict M X (X + Exc) (fun x => ret M (inl x))).
Qed.

Lemma exceptT_lift_ret (X : Type) (x : X) :
exceptT_lift (ret M x) = ret exceptT_monad x.
Proof.
exact (@ret_left M X (X + Exc) x (fun y => ret M (inl y))).
Qed.

Lemma exceptT_lift_bind (X Y : Type) (m : M X) (f : X -> M Y) :
exceptT_lift (do x <- m; f x) = do x <- exceptT_lift m; exceptT_lift (f x).
Proof.
cbn [bind exceptT_monad].
unfold exceptT_lift, exceptT_bind.
rewrite !bind_assoc.
f_equal.
extensionality x.
rewrite ret_left.
reflexivity.
Qed.

Definition exceptT_lift_mmor : MONAD_MORPHISM M exceptT_monad := {|
  mmor := exceptT_lift;
  mmor_continuous := exceptT_lift_is_continuous;
  mmor_strict := exceptT_lift_strict;
  mmor_ret := exceptT_lift_ret;
  mmor_bind := exceptT_lift_bind
|}.

(* raising an exception *)
Definition raise [Y : Type] (e : Exc) : exceptT_monad Y := ret M (inr e).

Lemma raise_bind (X Y : Type) (e : Exc) (k : X -> exceptT_monad Y) :
(do x <- raise e; k x) = raise e.
Proof.
cbn [bind exceptT_monad].
unfold exceptT_bind, raise.
rewrite ret_left.
reflexivity.
Qed.

Lemma lift_bind (X Y : Type) (m : M X) (k : X -> exceptT_monad Y) :
(do x <- exceptT_lift m; k x) = do x <- m; k x.
Proof.
cbn [bind exceptT_monad].
unfold exceptT_bind, exceptT_lift.
rewrite bind_assoc.
f_equal.
extensionality x.
rewrite ret_left.
reflexivity.
Qed.

End ExceptT.

Arguments exceptT_lift [M Exc X] m.
Arguments raise [M Exc Y] e.
