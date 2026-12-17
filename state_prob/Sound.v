From StateProb Require Export Prec.
From Stdlib Require Import Lra.

Local Open Scope R_scope.

Section Sound.

Variable S : Type.

Let mor := @denote_stateT_left_mmor S prob_effect prob_monad
  (@denote_prob_stateT_effect S) (@denote_prob_stateT_effect_bind S)
  (@denote_prob_stateT_effect_is_continuous S).

Lemma sem_ret (X : Type) (x : X) :
sem (ret (itree_monad (E S)) x) = ret (stateT_monad S prob_monad) x.
Proof.
exact (mmor_ret mor x).
Qed.

Lemma sem_bot (X : Type) : sem (bot : T S X) = bot.
Proof.
exact (mmor_strict mor X).
Qed.

Lemma sem_pget : sem pget = @get S prob_monad.
Proof.
unfold sem, denote_probstate, denote_stateT_left, denote_stateT_left_mmor,
 pget.
cbn [mmor denote_coprod_mmor itree_from_coproduct_mmor].
rewrite itree_in_left_law.
apply denote_fget.
Qed.

Lemma sem_pput (t : S) : sem (pput t) = put t.
Proof.
unfold sem, denote_probstate, denote_stateT_left, denote_stateT_left_mmor,
 pput.
cbn [mmor denote_coprod_mmor itree_from_coproduct_mmor].
rewrite itree_in_left_law.
apply denote_fput.
Qed.

Lemma sem_pflip (p : Bounded 0 1) :
sem (pflip p) = stateT_lift (flip p) :> stateT_monad S prob_monad bool.
Proof.
unfold sem, denote_probstate, denote_stateT_left, denote_stateT_left_mmor,
 pflip.
cbn [mmor denote_coprod_mmor itree_from_coproduct_mmor].
rewrite itree_in_right_law.
cbn [mmor denote_monad_mmor].
unfold fflip, trigger.
rewrite denote_monad_impure.
cbn [denote_prob_stateT_effect].
etransitivity.
{
  apply f_equal.
  extensionality b.
  apply denote_monad_fret.
}
apply ret_right.
Qed.

Arguments sem : simpl never.

(* values of denotations *)

Lemma val_bind (X Y : Type) (m : T S Y) (f : Y -> T S X) (s : S)
  (k : X * S -> Bounded 0 1) :
fonc (sem (do y <- m; f y) s) k =
fonc (sem m s) (fun ys => fonc (sem (f (fst ys)) (snd ys)) k).
Proof.
rewrite sem_bind.
reflexivity.
Qed.

Lemma val_ret (X : Type) (x : X) (s : S) (k : X * S -> Bounded 0 1) :
fonc (sem (ret (itree_monad (E S)) x) s) k = k (x, s).
Proof.
rewrite sem_ret.
reflexivity.
Qed.

Lemma val_bot (X : Type) (s : S) (k : X * S -> Bounded 0 1) :
bounded_val (fonc (sem (bot : T S X) s) k) = 0.
Proof.
rewrite sem_bot.
reflexivity.
Qed.

Lemma val_get (s : S) (k : S * S -> Bounded 0 1) :
fonc (sem pget s) k = k (s, s).
Proof.
rewrite sem_pget.
reflexivity.
Qed.

Lemma val_put (t s : S) (k : unit * S -> Bounded 0 1) :
fonc (sem (pput t) s) k = k (tt, t).
Proof.
rewrite sem_pput.
reflexivity.
Qed.

Lemma val_flip (p : Bounded 0 1) (s : S) (k : bool * S -> Bounded 0 1) :
bounded_val (fonc (sem (pflip p) s) k) =
p * k (true, s) + (1 - p) * k (false, s).
Proof.
rewrite sem_pflip.
reflexivity.
Qed.

Lemma val_choice (X : Type) (p : Bounded 0 1) (x y : T S X) (s : S)
  (k : X * S -> Bounded 0 1) :
bounded_val (fonc (sem (choice p x y) s) k) =
p * fonc (sem x s) k + (1 - p) * fonc (sem y s) k.
Proof.
unfold choice.
rewrite val_bind, val_flip.
reflexivity.
Qed.

(* the order of the model is pointwise *)
Lemma ord_sem (X : Type) (u v : T S X) :
ord (sem u) (sem v) <->
forall s (k : X * S -> Bounded 0 1),
bounded_val (fonc (sem u s) k) <= fonc (sem v s) k.
Proof.
split; intros H s k; exact (H s k).
Qed.

Lemma eq_sem (X : Type) (u v : T S X) :
(forall s (k : X * S -> Bounded 0 1),
 bounded_val (fonc (sem u s) k) = fonc (sem v s) k) ->
sem u = sem v.
Proof.
intro H.
extensionality s.
apply CONT_equal.
extensionality k.
apply bounded_equal, H.
Qed.

Ltac val := repeat (
  first [
    rewrite val_bind | rewrite val_ret | rewrite val_get | rewrite val_put |
    rewrite val_flip | rewrite val_bot | rewrite val_choice ];
  cbn beta iota).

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

(* the pairs of (Ax) have equal denotations *)
Lemma ax_sound (X : Type) (m m' : T S X) : ax m m' -> sem m = sem m'.
Proof.
intro Hax.
destruct Hax; apply eq_sem; intros s0 k; val; try reflexivity.
- (* B1 *)
  cbn [pr_1 bounded_val]; ring.
- (* B2 *)
  ring.
- (* SC *)
  cbn [pr_opp bounded_val]; ring.
- (* SA *)
  cbn [pr_mult bounded_val].
  apply SA_real.
  assumption.
Qed.

Lemma bind_mono (M : MONAD) (X Y : Type) (u u' : M X) (f f' : X -> M Y) :
ord u u' -> (forall x, ord (f x) (f' x)) ->
ord (do x <- u; f x) (do x <- u'; f' x).
Proof.
intros Hu Hf.
eapply trans.
- exact (continuous_implies_monotonic _ (@bind_continuous_fst M X Y f) _ _ Hu).
- exact (continuous_implies_monotonic _ (@bind_continuous_snd M X Y u') _ _ Hf).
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

(* direction => of Theorem 1 *)
Theorem prec_sound (X : Type) (m m' : T S X) :
prec m m' -> ord (sem m) (sem m').
Proof.
intro H.
induction H as [X m m' Hax | X m m' Hax | X m | X m1 m2 m3 _ IH1 _ IH2
 | X Y m m' f f' _ IHm _ IHf | X D m HD _ IH | X m | X x m _ IH ].
- (* Ax *)
  rewrite (ax_sound Hax).
  apply refl.
- (* Ax, reversed *)
  rewrite (ax_sound Hax).
  apply refl.
- (* reflexivity *)
  apply refl.
- (* transitivity *)
  eapply trans; eassumption.
- (* Bind *)
  rewrite !sem_bind.
  apply bind_mono; assumption.
- (* Lub *)
  destruct (sem_is_continuous S X HD) as [HD' Heq].
  rewrite Heq.
  apply (proj2 (lub_is_lub _ HD')).
  intros z [d [Hd ->]].
  exact (IH d Hd).
- (* Bot *)
  rewrite sem_bot.
  apply bot_least.
- (* Cont *)
  apply ord_sem.
  intros s k.
  apply cont_real.
  + apply bounded_prop.
  + apply bounded_prop.
  + intros r Hr.
    specialize (IH r Hr).
    apply ord_sem with (s := s) (k := k) in IH.
    rewrite val_choice, val_bot in IH.
    lra.
Qed.

End Sound.
