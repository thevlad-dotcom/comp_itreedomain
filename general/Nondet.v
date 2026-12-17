From Stdlib Require Import FunctionalExtensionality List.
From Itree Require Export Denote.
From General Require Export Setting Soundness Powerset.

Local Close Scope nat_scope.

(* the effect Nondeterminism: binary choice, with a result in bool *)
Inductive nondet_effect : Type -> Type :=
| Choice : nondet_effect bool.

Definition fchoice : itree nondet_effect bool := trigger Choice.

(* the choice between two trees *)
Definition por [X : Type] (m m' : itree nondet_effect X) : itree nondet_effect X :=
fbind fchoice (fun b => if b then m else m').

(* the axioms: choice is idempotent, commutative, associative, and above its left side *)
Definition AxN (a : axiom nondet_effect) : Prop :=
equation unit (fbind fchoice (fun _ => fret tt)) (fret tt) a \/
equation bool fchoice (fbind fchoice (fun b => fret (negb b))) a \/
equation (option bool)
  (por (por (fret (Some true)) (fret (Some false))) (fret None))
  (por (fret (Some true)) (por (fret (Some false)) (fret None))) a \/
a = eq_axiom bool (fret true) fchoice.

(* the model: the sets of results, with choice as union *)

Definition denote_nondet_effect (X Y : Type) (fy : nondet_effect Y)
  (k : Y -> pset_monad X) : pset_monad X :=
match fy in nondet_effect Y0 return (Y0 -> pset_monad X) -> pset_monad X with
| Choice => fun k => union2 (k true) (k false)
end k.

Arguments denote_nondet_effect [X Y] fy k.

Lemma denote_nondet_effect_bind (X Y Z : Type) (fz : nondet_effect Z)
  (m : Z -> pset_monad X) (f : X -> pset_monad Y) :
denote_nondet_effect fz (fun z => do x <- m z; f x) =
do x <- denote_nondet_effect fz (fun z => m z); f x.
Proof.
destruct fz.
apply set_equal.
intro y.
split.
- intros [[x [Hx Hy]] | [x [Hx Hy]]]; exists x; (split; [ | exact Hy]);
   [left | right]; exact Hx.
- intros [x [[Hx | Hx] Hy]]; [left | right]; exists x; split; assumption.
Qed.

Lemma denote_nondet_effect_is_continuous (X Y : Type) (fy : nondet_effect Y) :
@is_continuous (EXP_DCPO Y (pset_monad X)) (pset_monad X) (denote_nondet_effect fy).
Proof.
destruct fy.
exact (@union2_continuous X).
Qed.

Definition den_nondet : MONAD_MORPHISM (itree_monad nondet_effect) pset_monad :=
denote_monad_mmor _ _ denote_nondet_effect
  (fun X Y Z fz m f => @denote_nondet_effect_bind X Y Z fz m f)
  denote_nondet_effect_is_continuous.

(* choice; k is denoted by the union of the two branches *)
Lemma den_choice_bind (X : Type) (k : bool -> itree nondet_effect X) :
den_nondet X (fbind fchoice k) = union2 (den_nondet X (k true)) (den_nondet X (k false)).
Proof.
unfold fchoice, trigger.
rewrite fbind_impure.
cbn [mmor den_nondet denote_monad_mmor].
rewrite denote_monad_impure.
cbn [denote_nondet_effect].
rewrite !fbind_fret_left.
reflexivity.
Qed.

Lemma den_por (X : Type) (m m' : itree nondet_effect X) :
den_nondet X (por m m') = union2 (den_nondet X m) (den_nondet X m').
Proof.
apply den_choice_bind.
Qed.

Lemma den_fret (X : Type) (x : X) : den_nondet X (fret x) = single x.
Proof.
exact (mmor_ret den_nondet x).
Qed.

Lemma den_fchoice : den_nondet bool fchoice = union2 (single true) (single false).
Proof.
transitivity (den_nondet bool (fbind fchoice fret)).
{ f_equal.
  symmetry.
  apply fbind_fret_right. }
rewrite den_choice_bind, !den_fret.
reflexivity.
Qed.

(* the axioms are sound *)
Theorem nondet_sound (a : axiom nondet_effect) : AxN a -> axiom_sound den_nondet a.
Proof.
intros [H | [H | [H | ->]]].
- eapply equation_sound; [ | exact H].
  rewrite den_choice_bind.
  apply set_equal.
  intro x.
  split; [intros [Hx | Hx]; exact Hx | intro Hx; left; exact Hx].
- eapply equation_sound; [ | exact H].
  rewrite den_fchoice, den_choice_bind, !den_fret.
  apply set_equal.
  intro x.
  split; intros [Hx | Hx]; [right | left | right | left]; exact Hx.
- eapply equation_sound; [ | exact H].
  rewrite !den_por, !den_fret.
  apply set_equal.
  intro x.
  cbv [member union2].
  tauto.
- intros Y g _.
  cbn [eq_axiom ax_concl_l ax_concl_r ax_vars].
  assert (Hr : den_nondet bool (fret true) = ret pset_monad true)
   by exact (mmor_ret den_nondet true).
  rewrite Hr, ret_left, den_fchoice.
  intros y Hy.
  exists true.
  split; [left; reflexivity | exact Hy].
Qed.

(* the precongruence of Nondeterminism *)
Local Abbreviation P := (instances (fun Y m => m) AxN).

Lemma precN_sound (X : Type) (m m' : itree nondet_effect X) :
gprec P m m' -> ord (den_nondet X m) (den_nondet X m').
Proof.
apply (gprec_sound den_nondet P (instances_sound den_nondet AxN nondet_sound)).
Qed.

Lemma fbind_por (X Y : Type) (m m' : itree nondet_effect Y) (f : Y -> itree nondet_effect X) :
fbind (por m m') f = por (fbind m f) (fbind m' f).
Proof.
unfold por.
rewrite fbind_assoc.
f_equal.
extensionality b.
now destruct b.
Qed.

(* the instances of the axioms *)

Lemma por_idem (X : Type) (m : itree nondet_effect X) : gequiv P (por m m) m.
Proof.
assert (H := equation_gequiv AxN unit (fbind fchoice (fun _ => fret tt)) (fret tt)
  (fun _ => m) (fun a Ha => or_introl Ha)).
rewrite fbind_assoc, fbind_fret_left in H.
replace (por m m) with (fbind fchoice (fun _ : bool => m)).
- exact H.
- unfold por.
  f_equal.
  extensionality b.
  now destruct b.
Qed.

Lemma por_comm (X : Type) (m m' : itree nondet_effect X) : gequiv P (por m m') (por m' m).
Proof.
assert (H := equation_gequiv AxN bool fchoice (fbind fchoice (fun b => fret (negb b)))
  (fun b => if b then m else m') (fun a Ha => or_intror (or_introl Ha))).
rewrite fbind_assoc in H.
replace (fbind fchoice (fun b => fbind (fret (negb b)) (fun b' => if b' then m else m')))
 with (por m' m) in H.
- exact H.
- unfold por.
  f_equal.
  extensionality b.
  rewrite fbind_fret_left.
  now destruct b.
Qed.

Lemma por_assoc (X : Type) (m1 m2 m3 : itree nondet_effect X) :
gequiv P (por (por m1 m2) m3) (por m1 (por m2 m3)).
Proof.
assert (H := equation_gequiv AxN (option bool)
  (por (por (fret (Some true)) (fret (Some false))) (fret None))
  (por (fret (Some true)) (por (fret (Some false)) (fret None)))
  (fun v => match v with Some true => m1 | Some false => m2 | None => m3 end)
  (fun a Ha => or_intror (or_intror (or_introl Ha)))).
rewrite !fbind_por, !fbind_fret_left in H.
exact H.
Qed.

Lemma por_up (X : Type) (m m' : itree nondet_effect X) : gprec P m (por m m').
Proof.
assert (H := inst_prec AxN (eq_axiom bool (fret true) fchoice)
  (fun b => if b then m else m') (or_intror (or_intror (or_intror eq_refl)))
  (fun j => match j with end)).
cbn [eq_axiom ax_concl_l ax_concl_r] in H.
rewrite fbind_fret_left in H.
exact H.
Qed.

(* derived properties of choice *)

Lemma por_mono (X : Type) (m1 m1' m2 m2' : itree nondet_effect X) :
gprec P m1 m1' -> gprec P m2 m2' -> gprec P (por m1 m2) (por m1' m2').
Proof.
intros H1 H2.
apply gp_bind; [apply gp_refl | ].
intros [ | ]; assumption.
Qed.

Lemma por_equiv (X : Type) (m1 m1' m2 m2' : itree nondet_effect X) :
gequiv P m1 m1' -> gequiv P m2 m2' -> gequiv P (por m1 m2) (por m1' m2').
Proof.
intros [H1 H1'] [H2 H2'].
split; apply por_mono; assumption.
Qed.

Lemma por_join (X : Type) (m m' p : itree nondet_effect X) :
gprec P m p -> gprec P m' p -> gprec P (por m m') p.
Proof.
intros H H'.
eapply gp_trans; [apply (por_mono H H') | apply gequiv_prec, por_idem].
Qed.

Lemma por_up_r (X : Type) (m m' : itree nondet_effect X) : gprec P m' (por m m').
Proof.
eapply gp_trans; [apply por_up | apply gequiv_prec, por_comm].
Qed.

Lemma por_bot (X : Type) (m : itree nondet_effect X) : gequiv P (por m fbot) m.
Proof.
split.
- apply por_join; [apply gp_refl | apply gp_bot].
- apply por_up.
Qed.

(* the choice among the elements of a list *)
Fixpoint sum [X : Type] (l : list X) : itree nondet_effect X :=
match l with
| nil => fbot
| x :: l' => por (fret x) (sum l')
end.

Lemma sum_app (X : Type) (l1 l2 : list X) :
gequiv P (por (sum l1) (sum l2)) (sum (l1 ++ l2)).
Proof.
induction l1 as [ | x l1 IH]; cbn [sum app].
- eapply gequiv_trans; [apply por_comm | apply por_bot].
- eapply gequiv_trans; [apply por_assoc | ].
  apply por_equiv; [apply gequiv_refl | exact IH].
Qed.

Lemma in_sum (X : Type) (x : X) (l : list X) : In x l -> gprec P (fret x) (sum l).
Proof.
induction l as [ | y l IH]; [intros [] | ].
intros [-> | Hx]; cbn [sum].
- apply por_up.
- eapply gp_trans; [exact (IH Hx) | apply por_up_r].
Qed.

Lemma sum_le (X : Type) (l l' : list X) :
(forall x, In x l -> In x l') -> gprec P (sum l) (sum l').
Proof.
induction l as [ | x l IH]; intro Hl; cbn [sum].
- apply gp_bot.
- apply por_join.
  + apply in_sum, Hl.
    left; reflexivity.
  + apply IH.
    intros y Hy.
    apply Hl.
    right; exact Hy.
Qed.

Lemma den_sum (X : Type) (l : list X) (x : X) : member (den_nondet X (sum l)) x <-> In x l.
Proof.
induction l as [ | y l IH]; cbn [sum In].
- rewrite (den_bot den_nondet X).
  split; intros [].
- rewrite den_por, den_fret.
  cbv [member union2 single] in *.
  rewrite IH.
  split; intros [H | H]; [left; symmetry; exact H | right; exact H | left | right];
   [symmetry; exact H | exact H].
Qed.

(* every tree of finite depth is equivalent to the choice among a list of results *)
Lemma sum_finite (n : nat) (X : Type) (u : itree nondet_effect X) :
depth_le n u -> exists l, gequiv P u (sum l).
Proof.
revert u.
induction n as [ | n IH]; intros u Hd.
- destruct Hd as [-> | [x ->]].
  + exists nil.
    apply gequiv_refl.
  + exists (x :: nil).
    apply gequiv_sym, por_bot.
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
  + exists nil.
    apply gequiv_refl.
  + exists (x :: nil).
    apply gequiv_sym, por_bot.
  + destruct fy.
    destruct (IH (k true) (Hk true)) as [l1 H1].
    destruct (IH (k false) (Hk false)) as [l2 H2].
    exists (l1 ++ l2).
    eapply gequiv_trans; [ | apply sum_app].
    replace (impure Choice k) with (por (k true) (k false)).
    * apply por_equiv; assumption.
    * rewrite impure_trigger.
      unfold por.
      f_equal.
      extensionality b.
      now destruct b.
Qed.

(* the finitely many results of a truncation are all among the results of one truncation *)
Lemma one_trunc (X : Type) (u : itree nondet_effect X) (l : list X) :
(forall x, In x l -> exists k, member (den_nondet X (trunc k u)) x) ->
exists k, forall x, In x l -> member (den_nondet X (trunc k u)) x.
Proof.
induction l as [ | y l IH]; intro Hl.
- exists 0%nat.
  intros x [].
- destruct (Hl y (or_introl eq_refl)) as [k1 Hk1].
  destruct IH as [k2 Hk2].
  { intros x Hx.
    apply Hl.
    right; exact Hx. }
  exists (Nat.max k1 k2).
  intros x [<- | Hx].
  + exact (continuous_implies_monotonic _ (mmor_continuous den_nondet X) _ _
      (trunc_mono k1 (Nat.max k1 k2) u (Nat.le_max_l k1 k2)) y Hk1).
  + exact (continuous_implies_monotonic _ (mmor_continuous den_nondet X) _ _
      (trunc_mono k2 (Nat.max k1 k2) u (Nat.le_max_r k1 k2)) x (Hk2 x Hx)).
Qed.

(* (A): Nondeterminism is complete for the sets of results *)
Theorem nondet_A : hyp_A AxN den_nondet.
Proof.
intros X u u' H.
eapply gp_trans; [apply gp_eq, (trunc_lub u) | ].
apply gp_lub; [apply truncs_directed | ].
intros d [n ->].
destruct (@sum_finite n X (trunc n u) (trunc_depth n u)) as [l Hl].
assert (Hin : forall x, In x l -> exists k, member (den_nondet X (trunc k u')) x).
{ intros x Hx.
  apply den_sum in Hx.
  apply (precN_sound (proj2 Hl)) in Hx.
  apply (continuous_implies_monotonic _ (mmor_continuous den_nondet X) _ _
    (trunc_le n u)) in Hx.
  apply H in Hx.
  rewrite (trunc_lub u') in Hx.
  destruct (den_lub den_nondet (truncs_directed u')) as [_ Heq].
  rewrite Heq in Hx.
  destruct Hx as [T [HT Hx]].
  apply inv_member_fmap in HT.
  destruct HT as [d [-> [k ->]]].
  exists k.
  exact Hx. }
destruct (@one_trunc X u' l Hin) as [k Hk].
destruct (@sum_finite k X (trunc k u') (trunc_depth k u')) as [l' Hl'].
eapply gp_trans; [exact (proj1 Hl) | ].
eapply gp_trans; [ | apply le_prec, (trunc_le k u')].
eapply gp_trans; [ | exact (proj2 Hl')].
apply sum_le.
intros x Hx.
apply den_sum.
exact (precN_sound (proj1 Hl') (Hk x Hx)).
Qed.
