From Stdlib Require Import FunctionalExtensionality PeanoNat.
From General Require Export Alone Nondet Discriminating.

Local Close Scope nat_scope.

(* get; put s; m is equivalent to m, in the precongruence of State *)
Lemma s3_instance (S X : Type) (m : itree (stateT_effect S) X) :
gequiv (instances (fun Y m => m) (AxS (S:=S)))
  (fbind fget (fun s => fbind (fput s) (fun _ => m))) m.
Proof.
assert (H := equation_gequiv (AxS (S:=S)) unit (fbind fget (fun s => fput s)) (fret tt)
  (fun _ => m) (fun a Ha => or_intror (or_intror (or_introl Ha)))).
rewrite fbind_assoc, fbind_fret_left in H.
exact H.
Qed.

(* put s; Flip p commute, in the tensor of State and Probability *)
Lemma put_flip (S : Type) (s : S) (p : Bounded 0 1) :
pequiv (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)
  (fbind (inj1 _ prob_effect unit (fput s)) (fun _ => inj2 (stateT_effect S) _ bool (fflip p)))
  (fbind (inj2 (stateT_effect S) _ bool (fflip p)) (fun b =>
   fbind (inj1 _ prob_effect unit (fput s)) (fun _ => fret b))).
Proof.
assert (H := @eq12 S prob_effect AxP (unit * bool)
  (fbind (inj1 _ prob_effect unit (trigger (Put s))) (fun x =>
   fbind (inj2 (stateT_effect S) _ bool (trigger (Flip p))) (fun y => fret (x, y))))
  (fbind (inj2 (stateT_effect S) _ bool (trigger (Flip p))) (fun y =>
   fbind (inj1 _ prob_effect unit (trigger (Put s))) (fun x => fret (x, y))))
  bool (fun a => fret (snd a))
  (fun a Ha => ltac:(exists unit, bool, (Put s), (Flip p); exact Ha))).
assert (E1 : fbind (fbind (inj1 _ prob_effect unit (trigger (Put s))) (fun x =>
   fbind (inj2 (stateT_effect S) _ bool (trigger (Flip p))) (fun y => fret (x, y))))
  (fun a => fret (snd a)) =
  fbind (inj1 _ prob_effect unit (fput s)) (fun _ => inj2 (stateT_effect S) _ bool (fflip p))).
{ rewrite fbind_assoc.
  f_equal.
  extensionality u.
  rewrite fbind_assoc.
  transitivity (fbind (inj2 (stateT_effect S) prob_effect bool (trigger (Flip p))) fret);
   [ | apply fbind_fret_right].
  f_equal.
  extensionality b.
  rewrite fbind_fret_left.
  reflexivity. }
assert (E2 : fbind (fbind (inj2 (stateT_effect S) _ bool (trigger (Flip p))) (fun y =>
   fbind (inj1 _ prob_effect unit (trigger (Put s))) (fun x => fret (x, y))))
  (fun a => fret (snd a)) =
  fbind (inj2 (stateT_effect S) _ bool (fflip p)) (fun b =>
   fbind (inj1 _ prob_effect unit (fput s)) (fun _ => fret b))).
{ rewrite fbind_assoc.
  f_equal.
  extensionality b.
  rewrite fbind_assoc.
  f_equal.
  extensionality u.
  rewrite fbind_fret_left.
  reflexivity. }
rewrite E1, E2 in H.
exact H.
Qed.

(* Nondeterminism: the least tree l with l = ret x or l is equivalent to ret x *)
Section NondetLoop.

Variable X : Type.

Variable x : X.

Definition loopN_step (y : itree_monad nondet_effect X) : itree_monad nondet_effect X :=
por (fret x) y.

Definition loopN : itree_monad nondet_effect X := ffix loopN_step.

Lemma loopN_step_continuous : is_continuous loopN_step.
Proof.
assert (H1 : @is_continuous (EXP_DCPO bool (itree_monad nondet_effect X))
  (itree_monad nondet_effect X)
  (fun k => do b <- (fchoice : itree_monad nondet_effect bool); k b))
 by apply (bind_continuous_snd (itree_monad nondet_effect)).
assert (H2 : @is_continuous (itree_monad nondet_effect X)
  (EXP_DCPO bool (itree_monad nondet_effect X))
  (fun y (b : bool) => if b then fret x else y))
 by (apply if_continuous; [apply cst_is_continuous | apply id_is_continuous]).
exact (comp_is_continuous _ _ H1 H2).
Qed.

Lemma den_loopN : den_nondet X loopN = single x.
Proof.
apply (antisym (p := pset_monad X)).
- apply mmor_ffix_le; [exact (continuous_implies_monotonic _ loopN_step_continuous) | ].
  intro n.
  induction n as [ | n IH].
  + cbn [iterate].
    rewrite (mmor_strict den_nondet X).
    apply (bot_least (c := pset_monad X)).
  + cbn [iterate].
    unfold loopN_step at 1.
    rewrite den_por, den_fret.
    intros y [Hy | Hy]; [exact Hy | exact (IH y Hy)].
- unfold loopN.
  rewrite <- (ffix_fixpoint_eq _ loopN_step_continuous).
  unfold loopN_step at 1.
  rewrite den_por, den_fret.
  intros y Hy.
  left.
  exact Hy.
Qed.

Theorem loopN_equiv : gequiv (instances (fun Y m => m) AxN) loopN (fret x).
Proof.
assert (Hd : den_nondet X loopN = den_nondet X (fret x))
 by (rewrite den_loopN, den_fret; reflexivity).
split; apply nondet_A; rewrite Hd; apply refl.
Qed.

End NondetLoop.

(* Reader alone, with Boolean environments *)

(* the precongruence of Reader alone is complete for the denotation in the reader monad *)
Lemma reader_single_complete' (R : Type) :
complete (instances (fun Y m => m) (AxR (R:=R))) (denote_reader_mmor R (itree_monad no_effect)).
Proof.
apply (@complete_ext _ _ _
  (mmor_comp (den_reader R den0) (itree_in_left_mmor (reader_effect R) no_effect))).
- intros X m.
  exact (General.Reader.den_inj1 R den0 X m).
- exact (@reader_single_complete R).
Qed.

Definition reader_m : itree (reader_effect bool) nat :=
fbind (fask bool) (fun r =>
  if r then fbind (fask bool) (fun r' => if r' then fret 1%nat else fret 2%nat)
  else fret 3%nat).

Definition reader_m' : itree (reader_effect bool) nat :=
fbind (fask bool) (fun r => if r then fret 1%nat else fret 3%nat).

Theorem reader_example : gequiv (instances (fun Y m => m) (AxR (R:=bool))) reader_m reader_m'.
Proof.
assert (Hd : denote_reader_mmor bool (itree_monad no_effect) nat reader_m =
  denote_reader_mmor bool (itree_monad no_effect) nat reader_m').
{ unfold reader_m, reader_m'.
  rewrite !denote_ask_bind.
  extensionality r.
  destruct r; [ | reflexivity].
  rewrite denote_ask_bind.
  reflexivity. }
split; apply reader_single_complete'; rewrite Hd; apply refl.
Qed.

(* Writer alone, with the monoid of natural numbers under addition *)

Definition nat_add : monoid := {|
  mcar := nat;
  mop := Nat.add;
  munit := 0%nat;
  mop_assoc := fun u v w => eq_sym (Nat.add_assoc u v w);
  munit_l := Nat.add_0_l;
  munit_r := Nat.add_0_r
|}.

Lemma writer_single_complete' (W : monoid) :
complete (instances (fun Y m => m) (AxW W)) (denote_writer_mmor W (itree_monad no_effect)).
Proof.
apply (@complete_ext _ _ _
  (mmor_comp (den_writer W den0) (itree_in_left_mmor (writer_effect W) no_effect))).
- intros X m.
  exact (General.Writer.den_inj1 W den0 X m).
- exact (@writer_single_complete W).
Qed.

Section WriterLoop.

Variable X : Type.

Definition loopW_step (y : itree_monad (writer_effect nat_add) X) :
  itree_monad (writer_effect nat_add) X :=
fbind (ftell nat_add 1%nat) (fun _ => y).

(* the least tree l with l = tell 1; l *)
Definition loopW : itree_monad (writer_effect nat_add) X := ffix loopW_step.

Lemma loopW_step_continuous : is_continuous loopW_step.
Proof.
exact (fbind_ignore_is_continuous_snd (ftell nat_add 1%nat)).
Qed.

Lemma den_loopW : denote_writer_mmor nat_add (itree_monad no_effect) X loopW = bot.
Proof.
apply (antisym (p := writerT_monad (itree_monad no_effect) nat_add X));
 [ | apply bot_least].
apply mmor_ffix_le; [exact (continuous_implies_monotonic _ loopW_step_continuous) | ].
intro n.
induction n as [ | n IH].
- cbn [iterate].
  rewrite (mmor_strict (denote_writer_mmor nat_add (itree_monad no_effect)) X).
  apply refl.
- cbn [iterate].
  unfold loopW_step at 1.
  rewrite denote_tell_bind, tell_bind.
  apply (antisym (p := writerT_monad (itree_monad no_effect) nat_add X)) in IH;
   [ | apply bot_least].
  rewrite <- IH.
  rewrite (bind_strict (itree_monad no_effect)).
  apply refl.
Qed.

Theorem loopW_equiv : gequiv (instances (fun Y m => m) (AxW nat_add)) loopW fbot.
Proof.
assert (Hd : denote_writer_mmor nat_add (itree_monad no_effect) X loopW =
  denote_writer_mmor nat_add (itree_monad no_effect) X fbot).
{ rewrite den_loopW.
  symmetry.
  exact (mmor_strict (denote_writer_mmor nat_add (itree_monad no_effect)) X). }
split; apply writer_single_complete'; rewrite Hd; apply refl.
Qed.

End WriterLoop.

(* State trees ordered in the state monad over itree Empty are ordered in every state monad *)
Corollary state_discr (S : Type) (M : MONAD) (X : Type) (m m' : itree (stateT_effect S) X) :
ord (denote_stateT_mmor S (itree_monad no_effect) X m)
  (denote_stateT_mmor S (itree_monad no_effect) X m') ->
ord (denote_stateT_mmor S M X m) (denote_stateT_mmor S M X m').
Proof.
apply (@effect_most_discriminating _ _ _ (AxS (S:=S))).
- apply (@complete_ext _ _ _
    (mmor_comp (den_state S den0) (itree_in_left_mmor (stateT_effect S) no_effect))).
  + intros Y u.
    exact (den_inj1 S den0 Y u).
  + exact (@state_single_complete S).
- intros a Ha.
  exact (AxS_sound Ha).
Qed.
