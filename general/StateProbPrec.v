From Stdlib Require Import FunctionalExtensionality.
From Prob Require Export WithState.
From General Require Import StateProb.

Local Open Scope R_scope.

(* State + Probability in the general precongruence, with the names of [N] *)
Section Prec.

Variable S : Type.

(* the signature of state and probability *)
Definition E : Type -> Type := fun X => (stateT_effect S X + prob_effect X)%type.

(* trees with values in X *)
Definition T (X : Type) : CPO := itree_monad E X.

Definition pget : T S := itree_in_left prob_effect (@fget S).

Definition pput (s : S) : T unit := itree_in_left prob_effect (fput s).

Definition pflip (p : Bounded 0 1) : T bool :=
itree_in_right (stateT_effect S) (fflip p).

(* x +_p y *)
Definition choice [X : Type] (p : Bounded 0 1) (x y : T X) : T X :=
do b <- pflip p; if b then x else y.

(* the pairs of rule (Ax) *)
Inductive ax : forall [X : Type], T X -> T X -> Prop :=
| ax_S1 : forall s t, ax (pput s;; pput t) (pput t)
| ax_S2 : forall s, ax (pput s;; pget) (pput s;; ret _ s)
| ax_S3 : ax (do s <- pget; pput s) (ret _ tt)
| ax_S4 : forall X (f : S -> S -> T X),
  ax (do s <- pget; do t <- pget; f s t) (do s <- pget; f s s)
| ax_S5 : forall X s, ax (pput s;; (bot : T X)) bot
| ax_B1 : forall X (x y : T X), ax (choice pr_1 x y) x
| ax_B2 : forall X p (x : T X), ax (choice p x x) x
| ax_SC : forall X p (x y : T X), ax (choice p x y) (choice (pr_opp p) y x)
| ax_SA : forall X (p r q : Bounded 0 1) (x y z : T X),
  p < 1 -> r < 1 -> q * (1 - p * r) = r - p * r ->
  ax (choice r (choice p x y) z) (choice (pr_mult p r) x (choice q y z))
| ax_C1 : forall p,
  ax (do b <- pflip p; do s <- pget; ret _ (b, s))
     (do s <- pget; do b <- pflip p; ret _ (b, s))
| ax_C2 : forall p s,
  ax (do b <- pflip p; pput s;; ret _ b) (pput s;; pflip p).

Local Abbreviation G := (stateT_effect S + prob_effect)%monad.

Local Abbreviation CI := (comb_inst (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)).

Local Abbreviation i1 := (inj1 (stateT_effect S) prob_effect).

Local Abbreviation i2 := (inj2 (stateT_effect S) prob_effect).

(* the choice of Probability *)
Local Abbreviation choiceP := General.ProbAxioms.choice.

(* choices through the right injection *)

Lemma i2_choice (V : Type) (p : Bounded 0 1) (l r : PT V) :
i2 V (choiceP p l r) = choice p (i2 V l) (i2 V r).
Proof.
unfold choiceP at 1, choice, pflip.
rewrite (inj2_bind S prob_effect).
cbn [bind itree_monad].
f_equal.
extensionality b.
now destruct b.
Qed.

Lemma i2_choice_bind (X V : Type) (p : Bounded 0 1) (l r : PT V)
  (sigma : V -> itree G X) :
fbind (i2 V (choiceP p l r)) sigma =
choice p (fbind (i2 V l) sigma) (fbind (i2 V r) sigma).
Proof.
rewrite i2_choice.
unfold choice.
cbn [bind itree_monad].
rewrite fbind_assoc.
f_equal.
extensionality b.
now destruct b.
Qed.

(* the instances of the axioms, in the general precongruence *)

Lemma eqS (X V : Type) (l r : itree (stateT_effect S) V) (sigma : V -> itree G X) :
(forall a, equation V l r a -> AxS a) ->
gequiv CI (fbind (i1 V l) sigma) (fbind (i1 V r) sigma).
Proof.
exact (@eq1 S prob_effect AxP V l r X sigma).
Qed.

Arguments eqS X V l r sigma _ : clear implicits.

Lemma eqP (X V : Type) (l r : PT V) (sigma : V -> itree G X) :
(forall a, equation V l r a -> AxP a) ->
gequiv CI (fbind (i2 V l) sigma) (fbind (i2 V r) sigma).
Proof.
apply (equation_gequiv_inj i2 CI AxP V l r sigma).
intros Y c Hc.
right; left; exact Hc.
Qed.

Arguments eqP X V l r sigma _ : clear implicits.

Lemma eqC (X V : Type) (l r : itree G V) (sigma : V -> itree G X) :
(forall a, equation V l r a -> commuting (stateT_effect S) prob_effect a) ->
gequiv CI (fbind l sigma) (fbind r sigma).
Proof.
exact (@eq12 S prob_effect AxP V l r X sigma).
Qed.

Arguments eqC X V l r sigma _ : clear implicits.

(* each axiom of [N] holds in the general precongruence *)
Lemma ax_g (X : Type) (m m' : T X) :
ax m m' -> gequiv CI m m'.
Proof.
intro H.
destruct H as [s t | s | | X f | X s | X x y | X p x | X p x y
  | X p r q x y z Hp Hr Hq | p | p s].
- (* S1 *)
  assert (H := eqS unit unit (fbind (fput s) (fun _ => fput t)) (fput t) fret
    (fun a Ha => or_introl (ex_intro _ s (ex_intro _ t Ha)))).
  rewrite !fbind_fret_right, (inj1_bind S prob_effect) in H.
  exact H.
- (* S2 *)
  assert (H := eqS S S (fbind (fput s) (fun _ => fget))
    (fbind (fput s) (fun _ => fret s)) fret
    (fun a Ha => or_intror (or_introl (ex_intro _ s Ha)))).
  rewrite !fbind_fret_right, !(inj1_bind S prob_effect) in H.
  cbn beta in H.
  rewrite (inj1_ret S prob_effect) in H.
  exact H.
- (* S3 *)
  assert (H := eqS unit unit (fbind fget (fun s => fput s)) (fret tt) fret
    (fun a Ha => or_intror (or_intror (or_introl Ha)))).
  rewrite !fbind_fret_right, (inj1_bind S prob_effect), (inj1_ret S prob_effect) in H.
  exact H.
- (* S4 *)
  assert (H := eqS X (S * S)
    (fbind fget (fun s => fbind fget (fun t => fret (s, t))))
    (fbind fget (fun s => fret (s, s))) (fun st => f (fst st) (snd st))
    (fun a Ha => or_intror (or_intror (or_intror (or_introl Ha))))).
  assert (E1 : fbind (i1 _ (fbind fget (fun s => fbind fget (fun t => fret (s, t)))))
    (fun st => f (fst st) (snd st)) =
    (do s <- pget; do t <- pget; f s t)).
  { cbn [bind itree_monad].
    rewrite (inj1_bind S prob_effect), fbind_assoc.
    f_equal.
    extensionality s0.
    rewrite (inj1_bind S prob_effect), fbind_assoc.
    f_equal.
    extensionality t0.
    rewrite (inj1_ret S prob_effect), fbind_fret_left.
    reflexivity. }
  assert (E2 : fbind (i1 _ (fbind fget (fun s => fret (s, s))))
    (fun st => f (fst st) (snd st)) =
    (do s <- pget; f s s)).
  { cbn [bind itree_monad].
    rewrite (inj1_bind S prob_effect), fbind_assoc.
    f_equal.
    extensionality s0.
    rewrite (inj1_ret S prob_effect), fbind_fret_left.
    reflexivity. }
  rewrite E1, E2 in H.
  exact H.
- (* S5 *)
  assert (H := eqS X Empty_set (fbind (fput s) (fun _ => fbot)) fbot
    (fun v => match v with end)
    (fun a Ha => or_intror (or_intror (or_intror (or_intror (ex_intro _ s Ha)))))).
  rewrite (inj1_bind S prob_effect) in H.
  cbn beta in H.
  rewrite !(inj1_bot S prob_effect), fbind_assoc in H.
  cbn beta in H.
  rewrite !fbind_fbot in H.
  exact H.
- (* B1 *)
  assert (H := eqP X bool (choiceP pr_1 (fret true) (fret false)) (fret true)
    (fun b => if b then x else y) (fun a Ha => or_introl Ha)).
  rewrite i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  exact H.
- (* B2 *)
  assert (H := eqP X unit (choiceP p (fret tt) (fret tt)) (fret tt) (fun _ => x)
    (fun a Ha => or_intror (or_introl (ex_intro _ p Ha)))).
  rewrite i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  exact H.
- (* SC *)
  assert (H := eqP X bool (choiceP p (fret true) (fret false))
    (choiceP (pr_opp p) (fret false) (fret true)) (fun b => if b then x else y)
    (fun a Ha => or_intror (or_intror (or_introl (ex_intro _ p Ha))))).
  rewrite !i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  exact H.
- (* SA *)
  assert (H := eqP X var3 (choiceP r (choiceP p (fret vx) (fret vy)) (fret vz))
    (choiceP (pr_mult p r) (fret vx) (choiceP q (fret vy) (fret vz)))
    (fun v => match v with vx => x | vy => y | vz => z end)).
  rewrite !i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  apply H.
  intros a Ha.
  right; right; right; left.
  exists p, r, q.
  repeat split; assumption.
- (* C1 *)
  assert (H := eqC (bool * S) (S * bool)
    (fbind (i1 _ (trigger (Get S))) (fun x =>
      fbind (i2 _ (trigger (Flip p))) (fun y => fret (x, y))))
    (fbind (i2 _ (trigger (Flip p))) (fun y =>
      fbind (i1 _ (trigger (Get S))) (fun x => fret (x, y))))
    (fun sb => fret (snd sb, fst sb))
    (fun a Ha => ltac:(exists S, bool, (Get S), (Flip p); exact Ha))).
  assert (E1 : fbind (fbind (i1 _ (trigger (Get S))) (fun x =>
      fbind (i2 _ (trigger (Flip p))) (fun y => fret (x, y))))
    (fun sb => fret (snd sb, fst sb)) =
    (do s <- pget; do b <- pflip p; ret _ (b, s))).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality s0.
    rewrite fbind_assoc.
    f_equal.
    extensionality b.
    rewrite fbind_fret_left.
    reflexivity. }
  assert (E2 : fbind (fbind (i2 _ (trigger (Flip p))) (fun y =>
      fbind (i1 _ (trigger (Get S))) (fun x => fret (x, y))))
    (fun sb => fret (snd sb, fst sb)) =
    (do b <- pflip p; do s <- pget; ret _ (b, s))).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality b.
    rewrite fbind_assoc.
    f_equal.
    extensionality s0.
    rewrite fbind_fret_left.
    reflexivity. }
  rewrite E1, E2 in H.
  apply gequiv_sym.
  exact H.
- (* C2 *)
  assert (H := eqC bool (unit * bool)
    (fbind (i1 _ (trigger (Put s))) (fun x =>
      fbind (i2 _ (trigger (Flip p))) (fun y => fret (x, y))))
    (fbind (i2 _ (trigger (Flip p))) (fun y =>
      fbind (i1 _ (trigger (Put s))) (fun x => fret (x, y))))
    (fun ab => fret (snd ab))
    (fun a Ha => ltac:(exists unit, bool, (Put s), (Flip p); exact Ha))).
  assert (E1 : fbind (fbind (i1 _ (trigger (Put s))) (fun x =>
      fbind (i2 _ (trigger (Flip p))) (fun y => fret (x, y))))
    (fun ab => fret (snd ab)) =
    (pput s;; pflip p)).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality u.
    rewrite fbind_assoc.
    transitivity (fbind (i2 _ (trigger (Flip p))) fret); [ | apply fbind_fret_right].
    f_equal.
    extensionality b.
    rewrite fbind_fret_left.
    reflexivity. }
  assert (E2 : fbind (fbind (i2 _ (trigger (Flip p))) (fun y =>
      fbind (i1 _ (trigger (Put s))) (fun x => fret (x, y))))
    (fun ab => fret (snd ab)) =
    (do b <- pflip p; pput s;; ret _ b)).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality b.
    rewrite fbind_assoc.
    f_equal.
    extensionality u.
    rewrite fbind_fret_left.
    reflexivity. }
  rewrite E1, E2 in H.
  apply gequiv_sym.
  exact H.
Qed.

(* (Cont) of [N], in the general precongruence *)
Lemma cont_g (X : Type) (x m : itree G X) :
(forall r : Bounded 0 1, (r < 1)%R -> gprec CI (choice r x fbot) m) -> gprec CI x m.
Proof.
intro H.
pose (sigma := fun b : bool => if b then x else m).
assert (Hc := @gp_inst G CI X (instance i2 ax_cont sigma)).
cbn [instance ax_cont cl_prem_l cl_prem_r cl_concl_l cl_concl_r ax_prem_l ax_prem_r
  ax_concl_l ax_concl_r ax_vars ax_index] in Hc.
rewrite !(inj2_ret S prob_effect), !fbind_fret_left in Hc.
apply Hc.
- right; left.
  exists ax_cont, sigma.
  split; [right; right; right; right; reflexivity | reflexivity].
- intros [r Hr].
  cbn [proj1_sig].
  rewrite i2_choice_bind, (inj2_ret S prob_effect), fbind_fret_left,
    (inj2_bot S prob_effect), fbind_fbot.
  exact (H r Hr).
Qed.

(* the precongruence of State + Probability, and its rules *)

Definition prec [X : Type] (m m' : T X) : Prop := gprec CI m m'.

Definition pequiv [X : Type] (m m' : T X) : Prop := prec m m' /\ prec m' m.

Lemma prec_ax (X : Type) (m m' : T X) : ax m m' -> prec m m'.
Proof.
intro H.
apply gequiv_prec, ax_g, H.
Qed.

Lemma prec_ax_rev (X : Type) (m m' : T X) : ax m m' -> prec m' m.
Proof.
intro H.
apply gequiv_prec, gequiv_sym, ax_g, H.
Qed.

Lemma prec_refl (X : Type) (m : T X) : prec m m.
Proof.
apply gp_refl.
Qed.

Lemma prec_trans (X : Type) (m1 m2 m3 : T X) :
prec m1 m2 -> prec m2 m3 -> prec m1 m3.
Proof.
apply gp_trans.
Qed.

Lemma prec_bind (X Y : Type) (m m' : T Y) (f f' : Y -> T X) :
prec m m' -> (forall y, prec (f y) (f' y)) ->
prec (do y <- m; f y) (do y <- m'; f' y).
Proof.
apply gp_bind.
Qed.

Lemma prec_lub (X : Type) (D : Setof (T X)) (m : T X) :
is_directed D -> (forall d, member D d -> prec d m) -> prec (lub D) m.
Proof.
apply gp_lub.
Qed.

Lemma prec_bot (X : Type) (m : T X) : prec bot m.
Proof.
apply gp_bot.
Qed.

Lemma prec_cont (X : Type) (x m : T X) :
(forall r : Bounded 0 1, r < 1 -> prec (choice r x bot) m) -> prec x m.
Proof.
apply cont_g.
Qed.

(* the order of trees is included in the precongruence (Lemma 1 of [N]) *)
Lemma lemma1 (X : Type) (m m' : T X) : ord m m' -> prec m m'.
Proof.
apply le_prec.
Qed.

End Prec.

Arguments pget {S}.
Arguments pflip {S} p.
Arguments choice {S} [X] p x y.
Arguments ax {S} [X] _ _.
Arguments prec {S} [X] _ _.
Arguments pequiv {S} [X] m m'.
