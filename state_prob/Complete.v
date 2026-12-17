From StateProb Require Export Finite.
From Stdlib Require Import Lra Lia List Classical.

Local Open Scope R_scope.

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

Section Completeness.

Variable S : Type.

Lemma P_bounds (X : Type) (m : T S X) (s : S) (a : X * S) :
0 <= P m s a <= 1.
Proof.
apply bounded_prop.
Qed.

Lemma P_mono (X : Type) (m m' : T S X) (s : S) (a : X * S) :
ord (sem m) (sem m') -> P m s a <= P m' s a.
Proof.
intro H.
exact (H s (ind a)).
Qed.

Lemma P_put (X : Type) (m : T S X) (t s : S) (a : X * S) :
P (pput t;; m) s a = P m t a.
Proof.
unfold P.
rewrite val_bind, val_put.
reflexivity.
Qed.

Lemma pequiv_sem (X : Type) (m m' : T S X) : pequiv m m' -> sem m = sem m'.
Proof.
intros [H H'].
apply antisym; apply prec_sound; assumption.
Qed.

Lemma P_pequiv (X : Type) (m m' : T S X) (H : pequiv m m') (s : S) (a : X * S) :
P m s a = P m' s a.
Proof.
unfold P.
rewrite (pequiv_sem H).
reflexivity.
Qed.

Lemma P_cont (X : Type) (s : S) (a : X * S) :
is_continuous (fun m : T S X => fonc (sem m s) (ind a)).
Proof.
assert (H1 : is_continuous (fun c : prob_monad (X * S)%type => fonc c (ind a)))
 by exact (eval_is_continuous_snd
  (A := EXP_DCPO (X * S) (Bounded_CPO Rle_0_1)) (B := Bounded_CPO Rle_0_1)
  (ind a)).
assert (H2 : is_continuous (fun u : stateT_monad S prob_monad X => u s))
 by exact (apply_exp_cont (B := prob_monad (X * S)%type) s).
exact (comp_is_continuous _ _ H1
 (comp_is_continuous _ _ H2 (sem_is_continuous S X))).
Qed.

(* P m s a is the sup of the P of the truncations of m *)
Lemma P_sup (X : Type) (m : T S X) (s : S) (a : X * S) (x : R) :
x < P m s a -> exists j, x < P (trunc j m) s a.
Proof.
intro Hx.
rewrite (trunc_lub m) in Hx.
unfold P in Hx.
destruct (cont_approx (P_cont s a) (truncs_directed m) Hx)
 as (d & [j ->] & Hd).
exists j.
exact Hd.
Qed.

(* direction <= of Theorem 1 *)
Theorem prec_complete (X : Type) (m m' : T S X) :
ord (sem m) (sem m') -> prec m m'.
Proof.
intro H.
(* step 1: (Lub) and Lemma 2 *)
rewrite (trunc_lub m).
apply prec_lub; [apply truncs_directed | ].
intros d [n ->].
apply lemma2_prec.
intro s.
(* step 2: Lemma 3 *)
destruct (lemma3 n _ _ (trunc_depth n m) s) as [v Hv].
eapply prec_trans; [apply pequiv_prec, Hv | ].
(* step 3: (Cont) *)
apply prec_cont.
intros r Hr.
assert (Hr0 := bounded_prop r).
(* the probabilities of v *)
assert (HPv : forall a, weight v (Some a) <= P m' s a).
{ intro a.
  rewrite <- (P_emb v s a), <- (@P_pequiv _ _ _ Hv s a), P_put.
  eapply Rle_trans; [ | apply P_mono, H].
  apply P_mono, sem_is_monotonic, trunc_le. }
(* step 4: one truncation of m' for all the leaves of v *)
destruct (uniform_index (leaves v)
  (fun a j => r * weight v (Some a) <= P (trunc j m') s a)) as [j Hj].
{ intros a j j' Hjj' Hq.
  eapply Rle_trans; [exact Hq | ].
  apply P_mono, sem_is_monotonic, trunc_mono, Hjj'. }
{ intros a _.
  assert (Hw := weight_bounds v (Some a)).
  destruct (Req_EM_T (weight v (Some a)) 0) as [H0 | H0].
  - exists 0%nat.
    rewrite H0, Rmult_0_r.
    apply P_bounds.
  - destruct (P_sup m' s a (x := r * weight v (Some a))) as [j Hj].
    + specialize (HPv a).
      nra.
    + exists j.
      lra. }
(* step 5: Lemma 5, Lemma 1 and (Bind) *)
destruct (lemma3 j _ _ (trunc_depth j m') s) as [v' Hv'].
eapply prec_trans.
{ change (choice r (emb v) bot) with (emb (schoice r v (sbot S X))).
  apply lemma5.
  intros s0 a.
  rewrite !P_emb.
  cbn [weight].
  destruct (oracle (Some a = None)) as [Hn | _]; [discriminate | ].
  rewrite <- (P_emb v' s a), <- (@P_pequiv _ _ _ Hv' s a), P_put.
  destruct (Rlt_le_dec 0 (weight v (Some a))) as [Hpos | Hle].
  - specialize (Hj a (weight_pos_leaves v a Hpos)).
    lra.
  - assert (Hw := weight_bounds v (Some a)).
    assert (Hz : weight v (Some a) = 0) by lra.
    rewrite Hz.
    assert (HP := P_bounds (trunc j m') s a).
    lra. }
eapply prec_trans; [apply pequiv_prec, pequiv_sym, Hv' | ].
apply prec_bind; [apply prec_refl | ].
intros _.
apply lemma1, trunc_le.
Qed.

(* Theorem 1 *)
Theorem theorem1 : completeness_statement S.
Proof.
intros X m m'.
split; [apply prec_sound | apply prec_complete].
Qed.

(* the corollary for pequiv *)
Corollary pequiv_iff (X : Type) (m m' : T S X) : pequiv m m' <-> sem m = sem m'.
Proof.
split.
- apply pequiv_sem.
- intro H.
  split; apply prec_complete; rewrite H; apply refl.
Qed.

End Completeness.
