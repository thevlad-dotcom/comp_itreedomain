From General Require Export State Rules.
From Examples Require Import Syracuse.

Local Close Scope nat_scope.

(* Syracuse in the precongruence of State alone *)
Section StateAlone.

Variable S : Type.

(* the precongruence of State alone and its equivalence *)
Definition precS [X : Type] (m m' : itree (stateT_effect S) X) : Prop :=
gprec (instances (fun Y m => m) (AxS (S:=S))) m m'.

Definition equivS [X : Type] (m m' : itree (stateT_effect S) X) : Prop :=
gequiv (instances (fun Y m => m) (AxS (S:=S))) m m'.

(* an equation of State, instantiated with ret *)
Lemma equation_ret (V : Type) (l r : itree (stateT_effect S) V) :
(forall a, equation V l r a -> AxS a) -> equivS l r.
Proof.
intro H.
pose proof (equation_gequiv (AxS (S:=S)) V l r (@fret _ V) H) as He.
rewrite !fbind_fret_right in He.
exact He.
Qed.

(* each step of the report's equivalence of State is an equivalence *)
Lemma state_step_equiv (X : Type) (m m' : itree (stateT_effect S) X) :
stateT_step S m m' -> equivS m m'.
Proof.
intro H.
destruct H as [s s' | s | | X f].
- apply equation_ret.
  intros a Ha; left; exists s, s'; exact Ha.
- apply equation_ret.
  intros a Ha; right; left; exists s; exact Ha.
- apply equation_ret.
  intros a Ha; right; right; left; exact Ha.
- pose proof (equation_gequiv (AxS (S:=S)) (S * S)
   (fbind fget (fun s => fbind fget (fun t => fret (s, t))))
   (fbind fget (fun s => fret (s, s))) (fun p => f (fst p) (snd p))
   ltac:(intros a Ha; right; right; right; left; exact Ha)) as He.
  rewrite !fbind_assoc in He.
  assert (Hl : (fun s => fbind (fbind fget (fun t => fret (s, t)))
                  (fun p => f (fst p) (snd p))) =
               (fun s => fbind fget (fun t => f s t))).
  { extensionality s.
    rewrite fbind_assoc.
    f_equal; extensionality t.
    rewrite fbind_fret_left.
    reflexivity. }
  assert (Hr : (fun s => fbind (fret (s, s)) (fun p => f (fst p) (snd p))) =
               (fun s => f s s)).
  { extensionality s.
    rewrite fbind_fret_left.
    reflexivity. }
  rewrite Hl, Hr in He.
  exact He.
Qed.

(* the report's rule for lubs, derived with (Lub) and the order *)
Lemma lub_congr (X : Type) (D1 D2 : Setof (itree (stateT_effect S) X)) :
is_directed D1 -> is_directed D2 ->
(forall m1, member D1 m1 -> exists m2, member D2 m2 /\ equivS m1 m2) ->
(forall m2, member D2 m2 -> exists m1, member D1 m1 /\ equivS m2 m1) ->
equivS (lub D1) (lub D2).
Proof.
intros Hd1 Hd2 H12 H21.
split.
- apply gp_lub; [exact Hd1 | ].
  intros m1 Hm1.
  destruct (H12 m1 Hm1) as (m2 & Hm2 & He).
  eapply gp_trans; [apply (gequiv_prec He) | ].
  apply le_prec.
  apply (lub_is_lub _ Hd2).
  exact Hm2.
- apply gp_lub; [exact Hd2 | ].
  intros m2 Hm2.
  destruct (H21 m2 Hm2) as (m1 & Hm1 & He).
  eapply gp_trans; [apply (gequiv_prec He) | ].
  apply le_prec.
  apply (lub_is_lub _ Hd1).
  exact Hm1.
Qed.

(* every derivation of the report's equivalence of State is one of equivS *)
Theorem report_state_sound (X : Type) (m m' : itree (stateT_effect S) X) :
itree_equiv (stateT_effect S) (stateT_step S) m m' -> equivS m m'.
Proof.
revert X m m'.
apply (@itree_equiv_ind' _ (stateT_step S) (fun X m m' => equivS m m')).
- intros X m m' H.
  apply state_step_equiv, H.
- intros X m.
  apply gequiv_refl.
- intros X m1 m2 _ H.
  apply gequiv_sym, H.
- intros X m1 m2 m3 _ H12 _ H23.
  eapply gequiv_trans; eassumption.
- intros X Y m1 m2 f1 f2 _ Hm _ Hf.
  apply gequiv_bind; assumption.
- intros X D1 D2 Hd1 Hd2 H12 H21.
  apply lub_congr; [exact Hd1 | exact Hd2 | | ].
  + intros m1 Hm1.
    destruct (H12 m1 Hm1) as (m2 & Hm2 & _ & He).
    now exists m2.
  + intros m2 Hm2.
    destruct (H21 m2 Hm2) as (m1 & Hm1 & _ & He).
    now exists m1.
Qed.

End StateAlone.

(* the two Syracuse programs are equivalent in the precongruence of State *)
Theorem syracuse_equiv (n : N) : equivS N (fsyracuse_bin n) (fsyracuse_N n).
Proof.
apply report_state_sound, fsyracuse_bin_correct.
Qed.
