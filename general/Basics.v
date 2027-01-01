From Stdlib Require Import FunctionalExtensionality.
From General Require Export Conservative.

Local Close Scope nat_scope.

(* the order on trees is the greatest relation closed under the three cases *)
Lemma fle_coind [F : Type -> Type] [X : Type] (R : itree F X -> itree F X -> Prop) :
(forall m m', R m m' ->
  m = fbot \/
  (exists x, m = pure x /\ m' = pure x) \/
  (exists Y (fy : F Y) k k', m = impure fy k /\ m' = impure fy k' /\
    forall y, R (k y) (k' y))) ->
forall m m', R m m' -> ord m m'.
Proof.
intros Hco m m' HR.
apply cle_le.
apply (cle_coind R); [ | exact HR].
intros c c' Hc.
destruct (Hco c c' Hc) as [-> | [(x & -> & ->) | (Y & fy & k & k' & -> & -> & Hk)]].
- left.
  reflexivity.
- right.
  exists (inl tt), x, (fun v : Empty_set => lnbot), (fun v : Empty_set => lnbot).
  repeat split.
  intros [].
- right.
  exists (inr Y), fy, k, k'.
  repeat split.
  exact Hk.
Qed.

(* and the order is closed under the three cases *)
Lemma fle_cases [F : Type -> Type] [X : Type] (m m' : itree F X) :
ord m m' ->
m = fbot \/
(exists x, m = pure x /\ m' = pure x) \/
(exists Y (fy : F Y) k k', m = impure fy k /\ m' = impure fy k' /\
  forall y, ord (k y) (k' y)).
Proof.
exact (itree_ord_inv m m').
Qed.

(* the option monad: the trees with no operations, a flat CPO *)
Definition option_monad : MONAD := itree_monad no_effect.

Lemma option_cases (X : Type) (m : option_monad X) : m = bot \/ exists x, m = ret option_monad x.
Proof.
exact (no_effect_cases X m).
Qed.

Lemma option_flat (X : Type) (x y : X) :
ord (ret option_monad x) (ret option_monad y) -> x = y.
Proof.
intro H.
destruct (itree_ord_inv _ _ H) as [Hb | [(z & Hx & Hy) | (Z & fz & _)]].
- destruct (pure_not_fbot _ Hb).
- cbn [ret itree_monad] in Hx, Hy.
  unfold fret in Hx, Hy.
  apply pure_is_injective in Hx, Hy.
  congruence.
- destruct fz.
Qed.

Lemma option_ret_not_bot (X : Type) (x : X) : ~ ord (ret option_monad x) bot.
Proof.
intro H.
destruct (itree_ord_inv _ _ H) as [Hb | [(z & _ & Hy) | (Z & fz & _)]].
- destruct (pure_not_fbot _ Hb).
- symmetry in Hy.
  destruct (pure_not_fbot _ Hy).
- destruct fz.
Qed.

Lemma option_bind_bot (X Y : Type) (f : X -> option_monad Y) : (do x <- bot; f x) = bot.
Proof.
apply bind_strict.
Qed.

Lemma option_bind_ret (X Y : Type) (x : X) (f : X -> option_monad Y) :
(do z <- ret option_monad x; f z) = f x.
Proof.
apply ret_left.
Qed.
