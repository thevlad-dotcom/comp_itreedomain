From Stdlib Require Import Lra Lia List Classical.
From Domain Require Export Bounded.

Local Open Scope R_scope.

Lemma SA_real (p r q a b c : R) :
q * (1 - p * r) = r - p * r ->
r * (p * a + (1 - p) * b) + (1 - r) * c =
p * r * a + (1 - p * r) * (q * b + (1 - q) * c).
Proof.
intro H.
replace ((1 - p * r) * (q * b + (1 - q) * c))
 with (q * (1 - p * r) * b + (1 - p * r) * c - q * (1 - p * r) * c)
 by ring.
rewrite H.
ring.
Qed.

(* used for (Cont) *)
Lemma cont_real (a b : R) :
0 <= a -> 0 <= b ->
(forall r : Bounded 0 1, r < 1 -> r * a <= b) -> a <= b.
Proof.
intros Ha Hb H.
destruct (Rle_or_lt a b) as [Hle | Hlt]; [exact Hle | exfalso].
assert (Hinv : 0 < / (2 * a)) by (apply Rinv_0_lt_compat; lra).
assert (H1 : 2 * a * / (2 * a) = 1) by (field; lra).
assert (Hr : 0 <= (a + b) * / (2 * a) <= 1) by (split; nra).
specialize (H {| bounded_val := _; bounded_prop := Hr |}).
cbn in H.
assert (Hlt1 : (a + b) * / (2 * a) < 1) by nra.
specialize (H Hlt1).
replace ((a + b) * / (2 * a) * a) with ((a + b) / 2) in H by (field; lra).
lra.
Qed.

Lemma div_bounds (x y : R) : 0 <= x -> x <= y -> 0 < y -> 0 <= x / y <= 1.
Proof.
intros Hx Hxy Hy.
split.
- unfold Rdiv.
  apply Rmult_le_pos; [exact Hx | ].
  left.
  apply Rinv_0_lt_compat, Hy.
- apply Rmult_le_reg_r with (r := y); [exact Hy | ].
  unfold Rdiv.
  rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l; [exact Hxy | lra].
Qed.

(* below a lub, some element is not below *)
Lemma lub_not_le (P : DCPO) (D : Setof P) (y : P) :
is_directed D -> ~ ord (lub D) y -> exists d, member D d /\ ~ ord d y.
Proof.
intros Hd Hn.
apply NNPP.
intro Hc.
apply Hn.
apply (lub_is_lub D Hd).
intros d Hm.
apply NNPP.
intro Hnd.
apply Hc.
now exists d.
Qed.

(* below the value of a continuous function at a lub, a value at some element *)
Lemma cont_approx (P1 : DCPO) (g : P1 -> Bounded_DCPO Rle_0_1) (D : Setof P1)
  (x : R) :
is_continuous g -> is_directed D -> x < g (lub D) ->
exists d, member D d /\ x < g d.
Proof.
intros Hc Hd Hx.
destruct (Hc D Hd) as [Hd' Heq].
rewrite Heq in Hx.
destruct (Rlt_le_dec x 0) as [Hneg | Hpos].
- destruct Hd as [Hne _].
  apply NNPP.
  intro Hn.
  apply Hne.
  apply is_empty_no_member.
  intros d Hm.
  apply Hn.
  exists d.
  split; [exact Hm | ].
  assert (H := bounded_prop (g d)).
  lra.
- assert (Hxb : 0 <= x <= 1).
  { assert (H := bounded_prop (lub (fmap D g))).
    lra. }
  destruct (@lub_not_le (Bounded_DCPO Rle_0_1) _ {| bounded_val := x; bounded_prop := Hxb |} Hd')
   as (y & (d & Hm & ->) & Hn).
  + intro Hle.
    assert (Hle' : bounded_val (lub (fmap D g)) <= x) by exact Hle.
    lra.
  + exists d.
    split; [exact Hm | ].
    assert (Hn' : ~ bounded_val (g d) <= x) by exact Hn.
    lra.
Qed.

(* one index for finitely many elements *)
Lemma uniform_index (A : Type) (L : list A) (Q : A -> nat -> Prop) :
(forall a j j', (j <= j')%nat -> Q a j -> Q a j') ->
(forall a, In a L -> exists j, Q a j) ->
exists j, forall a, In a L -> Q a j.
Proof.
intro Hmono.
induction L as [ | a0 L IH]; intro H.
- exists 0%nat.
  intros a [].
- destruct (H a0 (or_introl eq_refl)) as [j0 Hj0].
  destruct IH as [j1 Hj1].
  { intros a Ha.
    apply H.
    now right. }
  exists (Nat.max j0 j1).
  intros a [<- | Ha].
  + apply (Hmono _ j0); [lia | exact Hj0].
  + apply (Hmono _ j1); [lia | apply Hj1, Ha].
Qed.
