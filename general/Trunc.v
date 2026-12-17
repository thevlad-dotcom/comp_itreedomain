From Stdlib Require Import JMeq Lia.
From Itree Require Export Monad.

Local Close Scope nat_scope.

Section Trunc.

Variable F : Type -> Type.

Variable X : Type.

Lemma tree_cases (m : itree F X) :
m = fbot \/ (exists x, m = pure x) \/
exists Y (fy : F Y) k, m = impure fy k.
Proof.
destruct (fcases m) as [ [[x Hm] | (Y & fy & k & Hm)] | Hm].
- right; left; now exists x.
- right; right; now exists Y, fy, k.
- now left.
Qed.

Lemma pure_le_inv (x : X) (m : itree F X) : pure x <= m -> m = pure x.
Proof.
intro Hle.
apply itree_ord_inv in Hle.
destruct Hle as [Heq | [(x' & Heq1 & Heq2) | (Z & fz & k & k' & Heq1 & _)]].
- contradict Heq.
  apply pure_not_fbot.
- apply pure_is_injective in Heq1.
  now subst.
- contradict Heq1.
  apply pure_not_impure.
Qed.

Lemma impure_le_inv
  (Y : Type) (fy : F Y) (k : Y -> itree F X) (m : itree F X) :
impure fy k <= m -> exists k', m = impure fy k' /\ forall y, k y <= k' y.
Proof.
intro Hle.
apply itree_ord_inv in Hle.
destruct Hle as [Heq | [(x' & Heq1 & _) | (Z & fz & k1 & k' & Heq1 & Heq2 & Hk)]].
- contradict Heq.
  apply impure_not_fbot.
- symmetry in Heq1.
  contradict Heq1.
  apply pure_not_impure.
- apply impure_is_injective in Heq1.
  destruct Heq1 as (HYZ & Hfy & Hk1).
  subst Z.
  apply JMeq_eq in Hfy, Hk1.
  subst fz k1.
  exists k'.
  now split.
Qed.

(* the truncation at depth n *)
Fixpoint trunc (n : nat) (m : itree F X) : itree F X :=
match n with
| O => fbot
| Datatypes.S n' =>
  match fcases m with
  | inleft (inl (exist _ x _)) => pure x
  | inleft (inr (existT _ Y (existT _ fy (exist _ k _)))) =>
    impure fy (fun y => trunc n' (k y))
  | inright _ => fbot
  end
end.

Lemma trunc_fbot (n : nat) : trunc n fbot = fbot.
Proof.
destruct n as [ | n]; [reflexivity | ].
cbn.
now rewrite fcases_fbot.
Qed.

Lemma trunc_pure (n : nat) (x : X) : trunc (Datatypes.S n) (pure x) = pure x.
Proof.
cbn.
now rewrite fcases_pure.
Qed.

Lemma trunc_impure (n : nat) (Y : Type) (fy : F Y) (k : Y -> itree F X) :
trunc (Datatypes.S n) (impure fy k) = impure fy (fun y => trunc n (k y)).
Proof.
cbn.
now rewrite fcases_impure.
Qed.

Lemma trunc_le (n : nat) (m : itree F X) : trunc n m <= m.
Proof.
revert m.
induction n as [ | n IH]; intro m.
- apply lnbot_least.
- destruct (tree_cases m) as [-> | [[x ->] | (Y & fy & k & ->)]].
  + rewrite trunc_fbot.
    apply refl.
  + rewrite trunc_pure.
    apply refl.
  + rewrite trunc_impure.
    apply impure_is_monotonic.
    intro y.
    apply IH.
Qed.

Lemma trunc_succ (n : nat) (m : itree F X) :
trunc n m <= trunc (Datatypes.S n) m.
Proof.
revert m.
induction n as [ | n IH]; intro m.
- apply lnbot_least.
- destruct (tree_cases m) as [-> | [[x ->] | (Y & fy & k & ->)]].
  + rewrite !trunc_fbot.
    apply refl.
  + rewrite !trunc_pure.
    apply refl.
  + rewrite !trunc_impure.
    apply impure_is_monotonic.
    intro y.
    apply IH.
Qed.

Lemma trunc_mono (n n' : nat) (m : itree F X) :
(n <= n')%nat -> trunc n m <= trunc n' m.
Proof.
induction 1 as [ | n' _ IH].
- apply refl.
- eapply trans; [exact IH | apply trunc_succ].
Qed.

(* m has depth at most n *)
Fixpoint depth_le (n : nat) (m : itree F X) : Prop :=
match n with
| O => m = fbot \/ exists x, m = pure x
| Datatypes.S n' =>
  m = fbot \/ (exists x, m = pure x) \/
  exists Y (fy : F Y) k, m = impure fy k /\ forall y, depth_le n' (k y)
end.

Lemma trunc_depth (n : nat) (m : itree F X) : depth_le n (trunc n m).
Proof.
revert m.
induction n as [ | n IH]; intro m.
- now left.
- destruct (tree_cases m) as [-> | [[x ->] | (Y & fy & k & ->)]].
  + rewrite trunc_fbot.
    now left.
  + rewrite trunc_pure.
    right; left.
    now exists x.
  + rewrite trunc_impure.
    right; right.
    exists Y, fy, (fun y => trunc n (k y)).
    split; [reflexivity | ].
    intro y.
    apply IH.
Qed.

(* the set of truncations of m *)
Definition truncs (m : itree F X) : Setof (itree F X) :=
fun t => exists n, t = trunc n m.

Lemma truncs_directed (m : itree F X) : is_directed (truncs m).
Proof.
split.
- intro Hempty.
  apply is_empty_no_member with (x := trunc 0 m) in Hempty.
  apply Hempty.
  now exists 0%nat.
- intros t1 t2 [n1 ->] [n2 ->].
  exists (trunc (Nat.max n1 n2) m).
  split; [now exists (Nat.max n1 n2) | ].
  split; apply trunc_mono; lia.
Qed.

Lemma trunc_upper (m c : itree F X) : (forall n, trunc n m <= c) -> m <= c.
Proof.
intro H.
apply cle_le.
apply cle_coind with (R := fun m c => forall n, trunc n m <= c);
 [ | exact H].
clear m c H.
intros m c H.
destruct (tree_cases m) as [-> | [[x ->] | (Y & fy & k & ->)]].
- now left.
- right.
  specialize (H 1%nat).
  rewrite trunc_pure in H.
  apply pure_le_inv in H.
  subst c.
  exists (inl tt), x, (fun e : Empty_set => lnbot), (fun e : Empty_set => lnbot).
  split; [reflexivity | ].
  split; [reflexivity | ].
  intros [].
- right.
  specialize (H 1%nat) as H1.
  rewrite trunc_impure in H1.
  apply impure_le_inv in H1.
  destruct H1 as (k' & -> & _).
  exists (inr Y), fy, k, k'.
  split; [reflexivity | ].
  split; [reflexivity | ].
  intros y n.
  specialize (H (Datatypes.S n)).
  rewrite trunc_impure in H.
  apply impure_le_inv in H.
  destruct H as (k'' & Heq & Hk).
  apply impure_is_injective in Heq.
  destruct Heq as (_ & _ & Heq).
  apply JMeq_eq in Heq.
  subst k''.
  apply Hk.
Qed.

(* m is the lub of its truncations *)
Lemma trunc_lub (m : itree F X) : m = lub (truncs m).
Proof.
apply antisym.
- apply trunc_upper.
  intro n.
  apply (lub_is_lub _ (truncs_directed m)).
  now exists n.
- apply (lub_is_lub _ (truncs_directed m)).
  intros t [n ->].
  apply trunc_le.
Qed.

End Trunc.

Arguments tree_cases {F X} m.
Arguments pure_le_inv {F X} x m _.
Arguments impure_le_inv {F X Y} fy k m _.
Arguments trunc {F X} n m.
Arguments trunc_fbot {F X} n.
Arguments trunc_pure {F X} n x.
Arguments trunc_impure {F X} n [Y] fy k.
Arguments trunc_le {F X} n m.
Arguments trunc_succ {F X} n m.
Arguments trunc_mono {F X} n n' m _.
Arguments depth_le {F X} n m.
Arguments trunc_depth {F X} n m.
Arguments truncs {F X} m.
Arguments truncs_directed {F X} m.
Arguments trunc_upper {F X} m c _.
Arguments trunc_lub {F X} m.
