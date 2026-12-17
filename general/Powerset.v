From Monad Require Export Monad.

(* the sets of elements of X, ordered by inclusion: the Hoare powerdomain of the flat domain on X *)
Section Pset.

Variable X : Type.

Definition PSET_Poset : Poset := {|
  carrier := Setof X;
  default := empty;
  ord := subset;
  refl := subset_refl;
  trans := subset_trans;
  antisym := subset_antisym
|}.

(* the union of a set of sets *)
Definition union (F : Setof (Setof X)) : Setof X :=
fun x => exists S, member F S /\ member S x.

Lemma union_is_lub (F : Setof PSET_Poset) : is_directed F -> is_lub F (union F).
Proof.
intros _.
split.
- intros S HS x Hx.
  exists S.
  split; assumption.
- intros S' HS' x [S [HS Hx]].
  exact (HS' S HS x Hx).
Qed.

Definition PSET_DCPO : DCPO := {|
  dcpo_poset := PSET_Poset;
  lub := union;
  lub_is_lub := union_is_lub
|}.

Lemma empty_least (S : PSET_DCPO) : ord (empty : PSET_DCPO) S.
Proof.
intros x [].
Qed.

Definition PSET : CPO := {|
  dcpo_cpo := PSET_DCPO;
  bot := empty;
  bot_least := empty_least
|}.

End Pset.

(* the monad of sets *)
Section PsetMonad.

Definition pset_ret (X : Type) (x : X) : PSET X := single x.

Definition pset_bind (X Y : Type) (S : PSET X) (f : X -> PSET Y) : PSET Y :=
fun y => exists x, member S x /\ member (f x) y.

Lemma pset_bind_continuous_fst (X Y : Type) (f : X -> PSET Y) :
is_continuous (fun S : PSET X => pset_bind S f).
Proof.
intros F Hd.
assert (Hm : is_monotonic (P1 := PSET X) (P2 := PSET Y) (fun S => pset_bind S f)).
{ intros S S' HS y [x [Hx Hy]].
  exists x.
  split; [exact (HS x Hx) | exact Hy]. }
split; [exact (monotonic_directed _ _ Hm Hd) | ].
apply set_equal.
intro y.
split.
- intros [x [[S [HS Hx]] Hy]].
  exists (pset_bind S f).
  split; [exact (member_fmap _ _ _ HS) | ].
  exists x.
  split; assumption.
- intros [T [HT Hy]].
  apply inv_member_fmap in HT.
  destruct HT as [S [-> HS]].
  destruct Hy as [x [Hx Hy]].
  exists x.
  split; [ | exact Hy].
  exists S.
  split; assumption.
Qed.

Lemma pset_bind_continuous_snd (X Y : Type) (S : PSET X) :
@is_continuous (EXP_DCPO X (PSET Y)) (PSET Y) (fun f => pset_bind S f).
Proof.
intros K Hd.
assert (Hm : is_monotonic (P1 := EXP_DCPO X (PSET Y)) (P2 := PSET Y)
  (fun f => pset_bind S f)).
{ intros f f' Hf y [x [Hx Hy]].
  exists x.
  split; [exact Hx | exact (Hf x y Hy)]. }
split; [exact (monotonic_directed _ _ Hm Hd) | ].
apply set_equal.
intro y.
split.
- intros [x [Hx [T [HT Hy]]]].
  apply inv_member_fmap in HT.
  destruct HT as [f [-> Hf]].
  exists (pset_bind S f).
  split; [exact (member_fmap _ _ _ Hf) | ].
  exists x.
  split; assumption.
- intros [T [HT Hy]].
  apply inv_member_fmap in HT.
  destruct HT as [f [-> Hf]].
  destruct Hy as [x [Hx Hy]].
  exists x.
  split; [exact Hx | ].
  exists (f x).
  split; [ | exact Hy].
  exact (member_fmap _ _ _ Hf).
Qed.

Lemma pset_bind_strict (X Y : Type) (f : X -> PSET Y) :
pset_bind (bot : PSET X) f = bot.
Proof.
apply set_equal.
intro y.
split; [intros [x [[] _]] | intros []].
Qed.

Lemma pset_ret_right (X : Type) (S : PSET X) : pset_bind S (@pset_ret X) = S.
Proof.
apply set_equal.
intro x.
split.
- intros [x' [Hx' Hx]].
  cbv [member single pset_ret] in Hx.
  subst x.
  exact Hx'.
- intro Hx.
  exists x.
  split; [exact Hx | apply member_single].
Qed.

Lemma pset_ret_left (X Y : Type) (x : X) (f : X -> PSET Y) :
pset_bind (pset_ret x) f = f x.
Proof.
apply set_equal.
intro y.
split.
- intros [x' [Hx' Hy]].
  cbv [member single pset_ret] in Hx'.
  subst x'.
  exact Hy.
- intro Hy.
  exists x.
  split; [apply member_single | exact Hy].
Qed.

Lemma pset_bind_assoc (X Y Z : Type) (S : PSET X) (f : X -> PSET Y) (g : Y -> PSET Z) :
pset_bind (pset_bind S f) g = pset_bind S (fun x => pset_bind (f x) g).
Proof.
apply set_equal.
intro z.
split.
- intros [y [[x [Hx Hy]] Hz]].
  exists x.
  split; [exact Hx | ].
  exists y.
  split; assumption.
- intros [x [Hx [y [Hy Hz]]]].
  exists y.
  split; [ | exact Hz].
  exists x.
  split; assumption.
Qed.

Definition pset_monad : MONAD := {|
  functor := PSET;
  ret := pset_ret;
  bind := pset_bind;
  bind_continuous_fst := pset_bind_continuous_fst;
  bind_continuous_snd := pset_bind_continuous_snd;
  bind_strict := pset_bind_strict;
  ret_right := pset_ret_right;
  ret_left := pset_ret_left;
  bind_assoc := pset_bind_assoc
|}.

(* the union of two sets *)
Definition union2 (X : Type) (S S' : PSET X) : PSET X := fun x => S x \/ S' x.

Lemma union2_continuous (X : Type) :
@is_continuous (EXP_DCPO bool (PSET X)) (PSET X) (fun k => union2 (k true) (k false)).
Proof.
intros K Hd.
assert (Hm : is_monotonic (P1 := EXP_DCPO bool (PSET X)) (P2 := PSET X)
  (fun k => union2 (k true) (k false))).
{ intros k k' Hk x [Hx | Hx]; [left; exact (Hk true x Hx) | right; exact (Hk false x Hx)]. }
split; [exact (monotonic_directed _ _ Hm Hd) | ].
apply set_equal.
intro x.
split.
- intros [[T [HT Hx]] | [T [HT Hx]]];
   apply inv_member_fmap in HT; destruct HT as [k [-> Hk]];
   exists (union2 (k true) (k false));
   (split; [exact (member_fmap _ _ _ Hk) | ]); [left | right]; exact Hx.
- intros [T [HT Hx]].
  apply inv_member_fmap in HT.
  destruct HT as [k [-> Hk]].
  destruct Hx as [Hx | Hx].
  + left.
    exists (k true).
    split; [exact (member_fmap _ _ _ Hk) | exact Hx].
  + right.
    exists (k false).
    split; [exact (member_fmap _ _ _ Hk) | exact Hx].
Qed.

End PsetMonad.

Arguments union2 [X] S S'.
