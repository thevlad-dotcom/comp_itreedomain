From StateProb Require Export Derived.
From Stdlib Require Import Lra List.
Import ListNotations.

Local Open Scope R_scope.

Section Simple.

Variable S : Type.

Variable X : Type.

(* P m s a: the probability that m, started in state s, terminates with
   value and final state a *)
Definition ind (a : X * S) : X * S -> Bounded 0 1 :=
fun b => if oracle (b = a) then pr_1 else pr_0.

Definition P (m : T S X) (s : S) (a : X * S) : R :=
bounded_val (fonc (sem m s) (ind a)).

(* simple trees: the syntax and the tree it denotes *)
Inductive simple : Type :=
| sbot : simple
| sleaf : X -> S -> simple
| schoice : Bounded 0 1 -> simple -> simple -> simple.

Fixpoint emb (e : simple) : T S X :=
match e with
| sbot => bot
| sleaf x t => pput t;; ret _ x
| schoice p e1 e2 => choice p (emb e1) (emb e2)
end.

(* leaves: None is bot, Some (x, t) is put t; ret x *)
Definition leaf (c : option (X * S)) : simple :=
match c with
| None => sbot
| Some (x, t) => sleaf x t
end.

(* the weight of a leaf: the sum, over its occurrences, of the products
   of the probabilities on the path *)
Fixpoint weight (e : simple) (c : option (X * S)) : R :=
match e with
| sbot => if oracle (c = None) then 1 else 0
| sleaf x t => if oracle (c = Some (x, t)) then 1 else 0
| schoice p e1 e2 => p * weight e1 c + (1 - p) * weight e2 c
end.

(* the denotation of a simple tree does not depend on the initial state *)
Lemma emb_state (e : simple) (s s' : S) (k : X * S -> Bounded 0 1) :
bounded_val (fonc (sem (emb e) s) k) = fonc (sem (emb e) s') k.
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [emb].
- rewrite !val_bot.
  reflexivity.
- rewrite !val_bind, !val_put.
  cbn beta.
  rewrite !val_ret.
  reflexivity.
- rewrite !val_choice, IH1, IH2.
  reflexivity.
Qed.

Lemma P_emb (e : simple) (s : S) (a : X * S) :
P (emb e) s a = weight e (Some a).
Proof.
unfold P.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [emb weight].
- rewrite val_bot.
  destruct (oracle (Some a = None)); [discriminate | reflexivity].
- rewrite val_bind, val_put.
  cbn beta.
  rewrite val_ret.
  unfold ind.
  cbn [fst snd].
  destruct (oracle ((x, t) = a)) as [Heq | Hneq];
   destruct (oracle (Some a = Some (x, t))) as [Heq' | Hneq'].
  + reflexivity.
  + subst a.
    contradiction.
  + injection Heq' as ->.
    contradiction.
  + reflexivity.
- rewrite val_choice, IH1, IH2.
  reflexivity.
Qed.

Lemma weight_bounds (e : simple) (c : option (X * S)) :
0 <= weight e c <= 1.
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [weight].
- destruct (oracle _); lra.
- destruct (oracle _); lra.
- destruct p as [p Hp].
  cbn [bounded_val].
  nra.
Qed.

Lemma weight_disj (e : simple) (c c' : option (X * S)) :
c <> c' -> weight e c + weight e c' <= 1.
Proof.
intro Hc.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [weight].
- destruct (oracle (c = None)), (oracle (c' = None)); try lra.
  subst.
  contradiction.
- destruct (oracle (c = _)), (oracle (c' = _)); try lra.
  subst.
  contradiction.
- destruct p as [p Hp].
  cbn [bounded_val].
  nra.
Qed.

Lemma weight_one (e : simple) (c c' : option (X * S)) :
weight e c = 1 -> c' <> c -> weight e c' = 0.
Proof.
intros H1 Hc.
assert (H := weight_disj e Hc).
assert (H' := weight_bounds e c').
lra.
Qed.

Fixpoint leaves (e : simple) : list (X * S) :=
match e with
| sbot => []
| sleaf x t => [(x, t)]
| schoice _ e1 e2 => leaves e1 ++ leaves e2
end.

Lemma weight_pos_leaves (e : simple) (a : X * S) :
0 < weight e (Some a) -> In a (leaves e).
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [weight leaves]; intro Hpos.
- destruct (oracle _); [discriminate | lra].
- destruct (oracle _) as [Heq | ]; [ | lra].
  injection Heq as ->.
  now left.
- apply in_or_app.
  assert (H1 := weight_bounds e1 (Some a)).
  assert (H2 := weight_bounds e2 (Some a)).
  destruct p as [p Hp].
  cbn [bounded_val] in Hpos.
  destruct (Rlt_le_dec 0 (weight e1 (Some a))) as [Hlt | Hle].
  + left.
    now apply IH1.
  + right.
    apply IH2.
    nra.
Qed.

(* the decomposition used in the proof of Lemma 4 *)
Lemma decomp (e : simple) (c : option (X * S)) :
(weight e c = 1 -> pequiv (emb e) (emb (leaf c))) /\
(forall w : Bounded 0 1, bounded_val w = weight e c -> 0 < w < 1 ->
 exists e1,
 pequiv (emb e) (emb (schoice w (leaf c) e1)) /\ weight e1 c = 0 /\
 forall c', c' <> c -> weight e1 c' * (1 - w) = weight e c').
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2].
- cbn [weight].
  destruct (oracle (c = None)) as [-> | Hc].
  + split.
    * intros _.
      apply pequiv_refl.
    * intros w Hw Hw'.
      lra.
  + split; intros; lra.
- cbn [weight].
  destruct (oracle (c = Some (x, t))) as [-> | Hc].
  + split.
    * intros _.
      apply pequiv_refl.
    * intros w Hw Hw'.
      lra.
  + split; intros; lra.
- destruct IH1 as [IH1a IH1b], IH2 as [IH2a IH2b].
  assert (Hb1 := weight_bounds e1 c).
  assert (Hb2 := weight_bounds e2 c).
  (* for weights below 1, a decomposition with a weight possibly 0 *)
  assert (L1 : weight e1 c < 1 ->
   exists (b1 : Bounded 0 1) r1,
   bounded_val b1 = weight e1 c /\
   pequiv (emb e1) (choice b1 (emb (leaf c)) (emb r1)) /\
   weight r1 c = 0 /\
   forall c', c' <> c -> weight r1 c' * (1 - weight e1 c) = weight e1 c').
  { intro Hlt.
    exists {| bounded_val := _; bounded_prop := Hb1 |}.
    destruct (Req_EM_T (weight e1 c) 0) as [H0 | H0].
    - exists e1.
      split; [reflexivity | ].
      split; [ | split; [exact H0 | ] ].
      + apply pequiv_sym, C0.
        exact H0.
      + intros c' _.
        rewrite H0.
        ring.
    - destruct (IH1b {| bounded_val := _; bounded_prop := Hb1 |})
       as (r1 & Hr1 & Hr1c & Hr1c'); [reflexivity | cbn; lra | ].
      exists r1.
      split; [reflexivity | ].
      split; [exact Hr1 | ].
      split; [exact Hr1c | exact Hr1c']. }
  assert (L2 : weight e2 c < 1 ->
   exists (b2 : Bounded 0 1) r2,
   bounded_val b2 = weight e2 c /\
   pequiv (emb e2) (choice b2 (emb (leaf c)) (emb r2)) /\
   weight r2 c = 0 /\
   forall c', c' <> c -> weight r2 c' * (1 - weight e2 c) = weight e2 c').
  { intro Hlt.
    exists {| bounded_val := _; bounded_prop := Hb2 |}.
    destruct (Req_EM_T (weight e2 c) 0) as [H0 | H0].
    - exists e2.
      split; [reflexivity | ].
      split; [ | split; [exact H0 | ] ].
      + apply pequiv_sym, C0.
        exact H0.
      + intros c' _.
        rewrite H0.
        ring.
    - destruct (IH2b {| bounded_val := _; bounded_prop := Hb2 |})
       as (r2 & Hr2 & Hr2c & Hr2c'); [reflexivity | cbn; lra | ].
      exists r2.
      split; [reflexivity | ].
      split; [exact Hr2 | ].
      split; [exact Hr2c | exact Hr2c']. }
  cbn [weight emb].
  assert (Hpb := bounded_prop p).
  destruct (Req_EM_T p 1) as [Hp | Hp].
  { (* p = 1 *)
    assert (He : pequiv (choice p (emb e1) (emb e2)) (emb e1))
     by (apply B1; exact Hp).
    split.
    - intro H.
      eapply pequiv_trans; [exact He | ].
      apply IH1a.
      rewrite Hp in H.
      lra.
    - intros w Hw Hw'.
      destruct (IH1b w) as (r & Hr & Hrc & Hrc');
       [rewrite Hw, Hp; ring | exact Hw' | ].
      exists r.
      split; [eapply pequiv_trans; [exact He | exact Hr] | ].
      split; [exact Hrc | ].
      intros c' Hc'.
      rewrite Hrc' by exact Hc'.
      rewrite Hp.
      ring. }
  destruct (Req_EM_T p 0) as [Hp' | Hp'].
  { (* p = 0 *)
    assert (He : pequiv (choice p (emb e1) (emb e2)) (emb e2))
     by (apply C0; exact Hp').
    split.
    - intro H.
      eapply pequiv_trans; [exact He | ].
      apply IH2a.
      rewrite Hp' in H.
      lra.
    - intros w Hw Hw'.
      destruct (IH2b w) as (r & Hr & Hrc & Hrc');
       [rewrite Hw, Hp'; ring | exact Hw' | ].
      exists r.
      split; [eapply pequiv_trans; [exact He | exact Hr] | ].
      split; [exact Hrc | ].
      intros c' Hc'.
      rewrite Hrc' by exact Hc'.
      rewrite Hp'.
      ring. }
  (* 0 < p < 1 *)
  assert (Hp01 : 0 < p < 1) by lra.
  split.
  { intro H.
    assert (H1 : weight e1 c = 1) by nra.
    assert (H2 : weight e2 c = 1) by nra.
    eapply pequiv_trans.
    - apply choice_pequiv; [apply IH1a, H1 | apply IH2a, H2].
    - apply B2. }
  intros w Hw Hw'.
  destruct (Req_EM_T (weight e1 c) 1) as [H1 | H1];
   destruct (Req_EM_T (weight e2 c) 1) as [H2 | H2].
  + (* both 1 *)
    exfalso.
    rewrite H1, H2 in Hw.
    lra.
  + (* weight 1 on the left *)
    destruct (L2 ltac:(lra)) as (b2 & r2 & Hb2v & Hr2 & Hr2c & Hr2c').
    exists r2.
    split; [ | split; [exact Hr2c | ] ].
    * eapply pequiv_trans.
      { apply choice_pequiv; [apply IH1a, H1 | exact Hr2]. }
      apply I1.
      -- lra.
      -- rewrite Hw, Hb2v, H1.
         ring.
    * intros c' Hc'.
      rewrite (weight_one e1 H1 Hc').
      rewrite Hw, H1.
      rewrite <- (Hr2c' c' Hc').
      ring.
  + (* weight 1 on the right *)
    destruct (L1 ltac:(lra)) as (b1 & r1 & Hb1v & Hr1 & Hr1c & Hr1c').
    exists r1.
    split; [ | split; [exact Hr1c | ] ].
    * eapply pequiv_trans.
      { apply choice_pequiv; [exact Hr1 | apply IH2a, H2]. }
      eapply pequiv_trans.
      { apply SC with (p' := pr_opp p).
        reflexivity. }
      apply I1.
      -- cbn [pr_opp bounded_val].
         lra.
      -- rewrite Hw, Hb1v, H2.
         cbn [pr_opp bounded_val].
         ring.
    * intros c' Hc'.
      rewrite (weight_one e2 H2 Hc').
      rewrite Hw, H2.
      rewrite <- (Hr1c' c' Hc').
      ring.
  + (* both below 1 *)
    destruct (L1 ltac:(lra)) as (b1 & r1 & Hb1v & Hr1 & Hr1c & Hr1c').
    destruct (L2 ltac:(lra)) as (b2 & r2 & Hb2v & Hr2 & Hr2c & Hr2c').
    assert (Hq : 0 <= p * (1 - weight e1 c) / (1 - w) <= 1)
     by (apply div_bounds; nra).
    set (q := {| bounded_val := _; bounded_prop := Hq |} : Bounded 0 1).
    assert (Hq1 : q * (1 - w) = p * (1 - weight e1 c))
     by (cbn [q bounded_val]; field; lra).
    assert (Hq2 : (1 - q) * (1 - w) = (1 - p) * (1 - weight e2 c))
     by (rewrite Rmult_minus_distr_r, Hq1, Hw; ring).
    exists (schoice q r1 r2).
    split; [ | split].
    * eapply pequiv_trans.
      { apply choice_pequiv; [exact Hr1 | exact Hr2]. }
      apply I2.
      -- exact Hp01.
      -- lra.
      -- lra.
      -- rewrite Hw, Hb1v, Hb2v.
         reflexivity.
      -- rewrite Hb1v.
         exact Hq1.
    * cbn [weight].
      rewrite Hr1c, Hr2c.
      ring.
    * intros c' Hc'.
      cbn [weight].
      rewrite <- (Hr1c' c' Hc'), <- (Hr2c' c' Hc').
      replace ((q * weight r1 c' + (1 - q) * weight r2 c') * (1 - w))
       with (q * (1 - w) * weight r1 c' + (1 - q) * (1 - w) * weight r2 c')
       by ring.
      rewrite Hq1, Hq2.
      ring.
Qed.

(* all leaves other than bot have weight 0 *)
Lemma weight_zero (e : simple) :
(forall a, weight e (Some a) = 0) -> pequiv (emb e) bot.
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [emb weight]; intro H.
- apply pequiv_refl.
- specialize (H (x, t)).
  destruct (oracle _) as [_ | Hn]; [lra | ].
  contradiction.
- assert (Hpb := bounded_prop p).
  destruct (Req_EM_T p 1) as [Hp | Hp].
  { eapply pequiv_trans; [apply B1, Hp | ].
    apply IH1.
    intro a.
    specialize (H a).
    rewrite Hp in H.
    lra. }
  destruct (Req_EM_T p 0) as [Hp' | Hp'].
  { eapply pequiv_trans; [apply C0, Hp' | ].
    apply IH2.
    intro a.
    specialize (H a).
    rewrite Hp' in H.
    lra. }
  eapply pequiv_trans; [ | apply B2].
  apply choice_pequiv.
  + apply IH1.
    intro a.
    specialize (H a).
    assert (H1 := weight_bounds e1 (Some a)).
    assert (H2 := weight_bounds e2 (Some a)).
    nra.
  + apply IH2.
    intro a.
    specialize (H a).
    assert (H1 := weight_bounds e1 (Some a)).
    assert (H2 := weight_bounds e2 (Some a)).
    nra.
Qed.

(* Lemma 4, for weights; by induction on a list containing the leaves
   of positive weight *)
Lemma weight_eq (L : list (X * S)) (e e' : simple) :
(forall a, 0 < weight e (Some a) -> In a L) ->
(forall a, weight e (Some a) = weight e' (Some a)) ->
pequiv (emb e) (emb e').
Proof.
revert e e'.
induction L as [ | a0 L IH]; intros e e' HL Hw.
- eapply pequiv_trans; [ | apply pequiv_sym]; apply weight_zero.
  + intro a.
    assert (H := weight_bounds e (Some a)).
    destruct (Rlt_le_dec 0 (weight e (Some a))) as [Hlt | Hle];
     [destruct (HL a Hlt) | lra].
  + intro a.
    rewrite <- Hw.
    assert (H := weight_bounds e (Some a)).
    destruct (Rlt_le_dec 0 (weight e (Some a))) as [Hlt | Hle];
     [destruct (HL a Hlt) | lra].
- assert (Hb := weight_bounds e (Some a0)).
  destruct (Req_EM_T (weight e (Some a0)) 0) as [H0 | H0].
  { (* a0 has weight 0 *)
    apply IH; [ | exact Hw].
    intros a Ha.
    destruct (HL a Ha) as [-> | Hin]; [lra | exact Hin]. }
  destruct (Req_EM_T (weight e (Some a0)) 1) as [H1 | H1].
  { (* a0 has weight 1 *)
    eapply pequiv_trans; [ | apply pequiv_sym].
    - apply (proj1 (decomp e (Some a0))).
      exact H1.
    - apply (proj1 (decomp e' (Some a0))).
      rewrite <- Hw.
      exact H1. }
  (* 0 < weight < 1 *)
  set (w := {| bounded_val := _; bounded_prop := Hb |} : Bounded 0 1).
  destruct (proj2 (decomp e (Some a0)) w) as (e1 & He1 & He1c & He1c');
   [reflexivity | cbn; lra | ].
  destruct (proj2 (decomp e' (Some a0)) w) as (e1' & He1' & He1'c & He1'c');
   [cbn; apply Hw | cbn; lra | ].
  eapply pequiv_trans; [exact He1 | ].
  eapply pequiv_trans; [ | apply pequiv_sym, He1'].
  cbn [emb].
  apply choice_pequiv; [apply pequiv_refl | ].
  assert (Hw1 : 0 < 1 - w) by (cbn; lra).
  apply IH.
  + intros a Ha.
    destruct (oracle (a = a0)) as [-> | Hne].
    * rewrite He1c in Ha.
      lra.
    * assert (Hne' : Some a <> Some a0) by congruence.
      assert (Hin : In a (a0 :: L)).
      { apply HL.
        rewrite <- (He1c' _ Hne').
        apply Rmult_lt_0_compat; assumption. }
      destruct Hin as [-> | Hin]; [contradiction | exact Hin].
  + intro a.
    destruct (oracle (a = a0)) as [-> | Hne].
    * rewrite He1c, He1'c.
      reflexivity.
    * assert (Hne' : Some a <> Some a0) by congruence.
      apply Rmult_eq_reg_r with (r := 1 - w); [ | lra].
      rewrite (He1c' _ Hne'), (He1'c' _ Hne').
      apply Hw.
Qed.

(* Lemma 4 *)
Lemma lemma4 (e e' : simple) :
(forall s a, P (emb e) s a = P (emb e') s a) -> pequiv (emb e) (emb e').
Proof.
intro H.
apply (weight_eq (leaves e)).
- apply weight_pos_leaves.
- intros [x t].
  rewrite <- !(P_emb _ t).
  apply H.
Qed.

(* each leaf c = put t; ret x replaced by c +_q bot, with q (x, t) *)
Fixpoint scale (q : X * S -> Bounded 0 1) (e : simple) : simple :=
match e with
| sbot => sbot
| sleaf x t => schoice (q (x, t)) (sleaf x t) sbot
| schoice p e1 e2 => schoice p (scale q e1) (scale q e2)
end.

Lemma weight_scale (q : X * S -> Bounded 0 1) (e : simple) (a : X * S) :
weight (scale q e) (Some a) = q a * weight e (Some a).
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [scale weight].
- destruct (oracle _); [discriminate | ring].
- destruct (oracle (Some a = None)); [discriminate | ].
  destruct (oracle (Some a = Some (x, t))) as [Heq | ].
  + injection Heq as ->.
    ring.
  + ring.
- rewrite IH1, IH2.
  ring.
Qed.

Lemma scale_prec (q : X * S -> Bounded 0 1) (e : simple) :
prec (emb (scale q e)) (emb e).
Proof.
induction e as [ | x t | p e1 IH1 e2 IH2]; cbn [scale emb].
- apply prec_refl.
- eapply prec_trans.
  + apply choice_prec; [apply prec_refl | apply prec_bot].
  + apply pequiv_prec, B2.
- apply choice_prec; assumption.
Qed.

(* Lemma 5 *)
Lemma lemma5 (e e' : simple) :
(forall s a, P (emb e) s a <= P (emb e') s a) -> prec (emb e) (emb e').
Proof.
intro H.
assert (Hle : forall a, weight e (Some a) <= weight e' (Some a)).
{ intros [x t].
  rewrite <- !(P_emb _ t).
  apply H. }
assert (Hq : forall a, 0 <=
  (if Rlt_le_dec 0 (weight e' (Some a))
   then weight e (Some a) / weight e' (Some a) else 0) <= 1).
{ intro a.
  destruct (Rlt_le_dec 0 (weight e' (Some a))) as [Hlt | _]; [ | lra].
  apply div_bounds; [apply weight_bounds | apply Hle | exact Hlt]. }
set (q := fun a => {| bounded_val := _; bounded_prop := Hq a |} : Bounded 0 1).
eapply prec_trans; [ | apply (scale_prec q)].
apply pequiv_prec.
apply (weight_eq (leaves e)); [apply weight_pos_leaves | ].
intro a.
rewrite weight_scale.
cbn [q bounded_val].
destruct (Rlt_le_dec 0 (weight e' (Some a))) as [Hlt | Hle0].
- field.
  lra.
- assert (H0 := weight_bounds e (Some a)).
  assert (H0' := weight_bounds e' (Some a)).
  specialize (Hle a).
  assert (Hz : weight e (Some a) = 0) by lra.
  rewrite Hz.
  ring.
Qed.

End Simple.
