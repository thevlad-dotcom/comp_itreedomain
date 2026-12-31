From Stdlib Require Import IndefiniteDescription.
From Prob Require Import Prob.
From General Require Import Conservative Powerset ExceptT ReaderT WriterT.
From StateT Require Import StateT.

Local Close Scope nat_scope.

(* the monads of the development separate their returns *)

(* a decision for every proposition, from excluded middle and indefinite description *)
Lemma decide (P : Prop) : {P} + {~ P}.
Proof.
destruct (constructive_indefinite_description (fun b : bool => if b then P else ~ P))
 as [[ | ] H].
- destruct (classic P) as [H | H]; [exists true | exists false]; exact H.
- left; exact H.
- right; exact H.
Qed.

(* Probability *)
Lemma prob_separates : separates prob_monad.
Proof.
split.
- intros X x H.
  specialize (H (fun _ => pr_1)).
  cbn in H.
  lra.
- intros X x y H.
  destruct (classic (x = y)) as [Hxy | Hxy]; [exact Hxy | exfalso].
  specialize (H (fun z => if decide (z = x) then pr_1 else pr_0)).
  cbn in H.
  destruct (decide (x = x)) as [_ | Hn]; [ | exact (Hn eq_refl)].
  destruct (decide (y = x)) as [Hyx | _]; [exact (Hxy (eq_sym Hyx)) | ].
  cbn in H.
  lra.
Qed.

(* Nondeterminism *)
Lemma pset_separates : separates pset_monad.
Proof.
split.
- intros X x H.
  exact (H x (member_single x)).
- intros X x y H.
  exact (proj1 (member_single_iff y x) (H x (member_single x))).
Qed.

(* the transformers keep the separation of the base monad *)

Lemma stateT_separates (S : Type) (s0 : S) (M : MONAD) :
separates M -> separates (stateT_monad S M).
Proof.
intros [Hbot Hinj].
split.
- intros X x H.
  exact (Hbot _ (x, s0) (H s0)).
- intros X x y H.
  exact (f_equal fst (Hinj _ (x, s0) (y, s0) (H s0))).
Qed.

Lemma exceptT_separates (Exc : Type) (M : MONAD) :
separates M -> separates (exceptT_monad M Exc).
Proof.
intros [Hbot Hinj].
split.
- intros X x H.
  exact (Hbot _ (inl x) H).
- intros X x y H.
  injection (Hinj _ (inl x) (inl y) H).
  trivial.
Qed.

Lemma readerT_separates (R : Type) (r0 : R) (M : MONAD) :
separates M -> separates (readerT_monad M R).
Proof.
intros [Hbot Hinj].
split.
- intros X x H.
  exact (Hbot _ x (H r0)).
- intros X x y H.
  exact (Hinj _ x y (H r0)).
Qed.

Lemma writerT_separates (W : monoid) (M : MONAD) :
separates M -> separates (writerT_monad M W).
Proof.
intros [Hbot Hinj].
split.
- intros X x H.
  exact (Hbot _ (x, munit) H).
- intros X x y H.
  exact (f_equal fst (Hinj _ (x, munit) (y, munit) H)).
Qed.
