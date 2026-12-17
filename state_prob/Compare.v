From Stdlib Require Import FunctionalExtensionality.
From General Require Export StateProb.
From Prob Require Import WithState.
From StateProb Require Prec Sound Derived.

(* the comparison of the precongruence and denotation of [N] with the general ones *)
Section Compare.

Variable S : Type.

Local Abbreviation G := (stateT_effect S + prob_effect)%monad.

Local Abbreviation CI := (comb_inst (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)).

Local Abbreviation i1 := (inj1 (stateT_effect S) prob_effect).

Local Abbreviation i2 := (inj2 (stateT_effect S) prob_effect).

Local Abbreviation precC := (@StateProb.Prec.prec S).

Local Abbreviation pequivC := (@StateProb.Prec.pequiv S).

Local Abbreviation choiceC := (@StateProb.Prec.choice S).

(* the same denotation as in [N] *)

Definition sem_mmor : MONAD_MORPHISM (itree_monad G) (stateT_monad S prob_monad) :=
@denote_stateT_left_mmor S prob_effect prob_monad (@denote_prob_stateT_effect S)
  (@denote_prob_stateT_effect_bind S) (@denote_prob_stateT_effect_is_continuous S).

Lemma trigger_inl (Y : Type) (o : stateT_effect S Y) :
@trigger G Y (@inl (stateT_effect S Y) (prob_effect Y) o) = i1 Y (trigger o).
Proof.
unfold inj1, trigger.
rewrite itree_in_left_impure.
f_equal.
extensionality y.
symmetry.
apply itree_in_left_fret.
Qed.

Lemma trigger_inr (Y : Type) (o : prob_effect Y) :
@trigger G Y (@inr (stateT_effect S Y) (prob_effect Y) o) = i2 Y (trigger o).
Proof.
unfold inj2, trigger.
rewrite itree_in_right_impure.
f_equal.
extensionality y.
symmetry.
apply itree_in_right_fret.
Qed.

Theorem same_denotation (X : Type) (m : itree G X) :
den_state S denote_prob_mmor X m = StateProb.Prec.sem m.
Proof.
apply (mmor_trigger_unique (den_state S denote_prob_mmor) sem_mmor).
intros Y [o | o].
- rewrite trigger_inl, den_inj1.
  destruct o as [ | t].
  + change (trigger (Get S)) with (@fget S).
    rewrite denote_fget.
    symmetry.
    exact (StateProb.Sound.sem_pget S).
  + change (trigger (Put t)) with (fput t).
    rewrite denote_fput.
    symmetry.
    exact (StateProb.Sound.sem_pput t).
- rewrite trigger_inr, den_inj2.
  destruct o as [p].
  change (denote_prob_mmor bool (trigger (Flip p))) with (semP (fflip p)).
  rewrite semP_flip.
  symmetry.
  exact (StateProb.Sound.sem_pflip S p).
Qed.

(* choices through the right injection *)

Lemma i2_choice (V : Type) (p : Bounded 0 1) (l r : PT V) :
i2 V (choice p l r) = choiceC p (i2 V l) (i2 V r).
Proof.
unfold choice at 1, StateProb.Prec.choice, StateProb.Prec.pflip.
rewrite (inj2_bind S prob_effect).
cbn [bind itree_monad].
f_equal.
extensionality b.
now destruct b.
Qed.

Lemma i2_choice_bind (X V : Type) (p : Bounded 0 1) (l r : PT V)
  (sigma : V -> itree G X) :
fbind (i2 V (choice p l r)) sigma =
choiceC p (fbind (i2 V l) sigma) (fbind (i2 V r) sigma).
Proof.
rewrite i2_choice.
unfold StateProb.Prec.choice.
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
Lemma ax_g (X : Type) (m m' : StateProb.Prec.T S X) :
StateProb.Prec.ax m m' -> gequiv CI m m'.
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
    (do s <- StateProb.Prec.pget; do t <- StateProb.Prec.pget; f s t)).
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
    (do s <- StateProb.Prec.pget; f s s)).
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
  assert (H := eqP X bool (choice pr_1 (fret true) (fret false)) (fret true)
    (fun b => if b then x else y) (fun a Ha => or_introl Ha)).
  rewrite i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  exact H.
- (* B2 *)
  assert (H := eqP X unit (choice p (fret tt) (fret tt)) (fret tt) (fun _ => x)
    (fun a Ha => or_intror (or_introl (ex_intro _ p Ha)))).
  rewrite i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  exact H.
- (* SC *)
  assert (H := eqP X bool (choice p (fret true) (fret false))
    (choice (pr_opp p) (fret false) (fret true)) (fun b => if b then x else y)
    (fun a Ha => or_intror (or_intror (or_introl (ex_intro _ p Ha))))).
  rewrite !i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left in H.
  exact H.
- (* SA *)
  assert (H := eqP X var3 (choice r (choice p (fret vx) (fret vy)) (fret vz))
    (choice (pr_mult p r) (fret vx) (choice q (fret vy) (fret vz)))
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
    (do s <- StateProb.Prec.pget; do b <- StateProb.Prec.pflip p; ret _ (b, s))).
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
    (do b <- StateProb.Prec.pflip p; do s <- StateProb.Prec.pget; ret _ (b, s))).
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
    (StateProb.Prec.pput s;; StateProb.Prec.pflip p)).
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
    (do b <- StateProb.Prec.pflip p; StateProb.Prec.pput s;; ret _ b)).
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
(forall r : Bounded 0 1, (r < 1)%R -> gprec CI (choiceC r x fbot) m) -> gprec CI x m.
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

(* the precongruence of [N] is included in the general one *)
Lemma c_to_g (X : Type) (m m' : StateProb.Prec.T S X) : precC m m' -> gprec CI m m'.
Proof.
induction 1 as [X m m' Hax | X m m' Hax | X m | X m1 m2 m3 _ IH1 _ IH2
  | X Y m m' f f' _ IHm _ IHf | X D m HD _ IH | X m | X x m _ IH].
- apply gequiv_prec, ax_g, Hax.
- apply gequiv_prec, gequiv_sym, ax_g, Hax.
- apply gp_refl.
- eapply gp_trans; eassumption.
- apply gp_bind; assumption.
- apply gp_lub; assumption.
- apply gp_bot.
- apply cont_g.
  intros r Hr.
  apply IH, Hr.
Qed.

(* the converse: each instance of an equation follows from the equation by (Bind) *)
Lemma equation_c [F : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (V : Type) (l r : itree F V) (a : axiom F) (X : Type)
  (sigma : ax_vars a -> itree G X) :
pequivC (inj V l) (inj V r) -> equation V l r a ->
precC (fbind (inj _ (ax_concl_l a)) sigma) (fbind (inj _ (ax_concl_r a)) sigma).
Proof.
intros [H1 H2] [-> | ->]; cbn [eq_axiom ax_concl_l ax_concl_r ax_vars] in *.
- exact (StateProb.Prec.prec_bind sigma sigma H1
    (fun v => ltac:(apply StateProb.Prec.prec_refl))).
- exact (StateProb.Prec.prec_bind sigma sigma H2
    (fun v => ltac:(apply StateProb.Prec.prec_refl))).
Qed.

Lemma instS_c (X : Type) (a : axiom (stateT_effect S)) (sigma : ax_vars a -> itree G X) :
AxS a -> precC (fbind (i1 _ (ax_concl_l a)) sigma) (fbind (i1 _ (ax_concl_r a)) sigma).
Proof.
intros [(s & t & H) | [(s & H) | [H | [H | (s & H)]]]];
 (eapply equation_c; [ | exact H]).
- (* S1 *)
  rewrite (inj1_bind S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_S1.
- (* S2 *)
  rewrite !(inj1_bind S prob_effect).
  cbn beta.
  rewrite (inj1_ret S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_S2.
- (* S3 *)
  rewrite (inj1_bind S prob_effect), (inj1_ret S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_S3.
- (* S4 *)
  assert (E1 : i1 _ (fbind fget (fun s => fbind fget (fun t => fret (s, t)))) =
    (do s <- StateProb.Prec.pget; do t <- StateProb.Prec.pget; ret _ (s, t))).
  { cbn [bind ret itree_monad].
    rewrite (inj1_bind S prob_effect).
    f_equal.
    extensionality s0.
    rewrite (inj1_bind S prob_effect).
    f_equal.
    extensionality t0.
    apply (inj1_ret S prob_effect). }
  assert (E2 : i1 _ (fbind fget (fun s => fret (s, s))) =
    (do s <- StateProb.Prec.pget; ret _ (s, s))).
  { cbn [bind ret itree_monad].
    rewrite (inj1_bind S prob_effect).
    f_equal.
    extensionality s0.
    apply (inj1_ret S prob_effect). }
  rewrite E1, E2.
  apply StateProb.Derived.ax_pequiv.
  exact (StateProb.Prec.ax_S4 (S * S) (fun s t => ret _ (s, t))).
- (* S5 *)
  rewrite (inj1_bind S prob_effect).
  cbn beta.
  rewrite !(inj1_bot S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_S5.
Qed.

Lemma instP_c (X : Type) (a : axiom prob_effect) (sigma : ax_vars a -> itree G X) :
AxP a ->
(forall j, precC (fbind (i2 _ (ax_prem_l a j)) sigma) (fbind (i2 _ (ax_prem_r a j)) sigma)) ->
precC (fbind (i2 _ (ax_concl_l a)) sigma) (fbind (i2 _ (ax_concl_r a)) sigma).
Proof.
intros [H | [[p H] | [[p H] | [(p & r & q & Hp & Hr & Hq & H) | ->]]]] Hprem.
- (* B1 *)
  eapply equation_c; [ | exact H].
  rewrite i2_choice, !(inj2_ret S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_B1.
- (* B2 *)
  eapply equation_c; [ | exact H].
  rewrite i2_choice, !(inj2_ret S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_B2.
- (* SC *)
  eapply equation_c; [ | exact H].
  rewrite !i2_choice, !(inj2_ret S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_SC.
- (* SA *)
  eapply equation_c; [ | exact H].
  rewrite !i2_choice, !(inj2_ret S prob_effect).
  apply StateProb.Derived.ax_pequiv, StateProb.Prec.ax_SA; assumption.
- (* Cont *)
  cbn [ax_cont ax_prem_l ax_prem_r ax_concl_l ax_concl_r ax_vars ax_index] in *.
  rewrite !(inj2_ret S prob_effect), !fbind_fret_left.
  apply StateProb.Prec.prec_cont.
  intros r Hr.
  specialize (Hprem (exist _ r Hr)).
  cbn [proj1_sig] in Hprem.
  rewrite i2_choice_bind, !(inj2_ret S prob_effect), !fbind_fret_left,
    (inj2_bot S prob_effect), fbind_fbot in Hprem.
  exact Hprem.
Qed.

Lemma instC_c (X : Type) (a : axiom G) (sigma : ax_vars a -> itree G X) :
commuting (stateT_effect S) prob_effect a ->
precC (fbind (ax_concl_l a) sigma) (fbind (ax_concl_r a) sigma).
Proof.
intros (A & B & o1 & o2 & H).
eapply (equation_c (fun Y m => m)); [ | exact H].
destruct o2 as [p].
destruct o1 as [ | t].
- (* get and flip: (C1), with the pair swapped *)
  assert (H1 := StateProb.Derived.pequiv_bind
    (fun bs => ret (itree_monad G) (snd bs, fst bs)) (fun bs => ret _ (snd bs, fst bs))
    (StateProb.Derived.ax_pequiv (StateProb.Prec.ax_C1 S p))
    (fun bs => StateProb.Derived.pequiv_refl _ _ _)).
  assert (E1 : (do bs <- (do b <- StateProb.Prec.pflip p; do s <- StateProb.Prec.pget;
                           ret _ (b, s)); ret (itree_monad G) (snd bs, fst bs)) =
    fbind (i2 _ (trigger (Flip p))) (fun y =>
      fbind (i1 _ (trigger (Get S))) (fun x => fret (x, y)))).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality b.
    rewrite fbind_assoc.
    f_equal.
    extensionality s0.
    rewrite fbind_fret_left.
    reflexivity. }
  assert (E2 : (do bs <- (do s <- StateProb.Prec.pget; do b <- StateProb.Prec.pflip p;
                           ret _ (b, s)); ret (itree_monad G) (snd bs, fst bs)) =
    fbind (i1 _ (trigger (Get S))) (fun x =>
      fbind (i2 _ (trigger (Flip p))) (fun y => fret (x, y)))).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality s0.
    rewrite fbind_assoc.
    f_equal.
    extensionality b.
    rewrite fbind_fret_left.
    reflexivity. }
  cbn beta.
  rewrite <- E1, <- E2.
  apply StateProb.Derived.pequiv_sym.
  exact H1.
- (* put and flip: (C2) *)
  assert (H2 := StateProb.Derived.pequiv_bind
    (fun b => ret (itree_monad G) (tt, b)) (fun b => ret _ (tt, b))
    (StateProb.Derived.ax_pequiv (StateProb.Prec.ax_C2 p t))
    (fun b => StateProb.Derived.pequiv_refl _ _ _)).
  assert (E1 : (do b <- (do b <- StateProb.Prec.pflip p; StateProb.Prec.pput t;;
                          ret _ b); ret (itree_monad G) (tt, b)) =
    fbind (i2 _ (trigger (Flip p))) (fun y =>
      fbind (i1 _ (trigger (Put t))) (fun x => fret (x, y)))).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality b.
    rewrite fbind_assoc.
    f_equal.
    extensionality u.
    destruct u.
    rewrite fbind_fret_left.
    reflexivity. }
  assert (E2 : (do b <- (StateProb.Prec.pput t;; StateProb.Prec.pflip p);
                ret (itree_monad G) (tt, b)) =
    fbind (i1 _ (trigger (Put t))) (fun x =>
      fbind (i2 _ (trigger (Flip p))) (fun y => fret (x, y)))).
  { cbn [bind ret itree_monad].
    rewrite fbind_assoc.
    f_equal.
    extensionality u.
    destruct u.
    reflexivity. }
  cbn beta.
  rewrite <- E1, <- E2.
  apply StateProb.Derived.pequiv_sym.
  exact H2.
Qed.

(* the general precongruence is included in that of [N] *)
Lemma g_to_c (X : Type) (m m' : itree G X) : gprec CI m m' -> precC m m'.
Proof.
induction 1 as [X c Hc _ IH | X m | X m1 m2 m3 _ IH1 _ IH2
  | X Y m m' f f' _ IHm _ IHf | X D m HD _ IH | X m].
- destruct Hc as [(a & sigma & Ha & ->) | [(a & sigma & Ha & ->) | (a & sigma & Ha & ->)]].
  + exact (@instS_c X a sigma Ha).
  + exact (@instP_c X a sigma Ha IH).
  + exact (@instC_c X a sigma Ha).
- apply StateProb.Prec.prec_refl.
- eapply StateProb.Prec.prec_trans; eassumption.
- apply StateProb.Prec.prec_bind; assumption.
- apply StateProb.Prec.prec_lub; assumption.
- apply StateProb.Prec.prec_bot.
Qed.

Theorem same_relation (X : Type) (m m' : itree G X) :
precC m m' <-> prec (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect) m m'.
Proof.
split; [apply c_to_g | apply g_to_c].
Qed.

(* Theorem 1 of [N], from the general theorem *)
Theorem theorem1_general : StateProb.Prec.completeness_statement S.
Proof.
intros X m m'.
rewrite <- !(same_denotation X).
exact (iff_trans (same_relation X m m') (state_prob_complete S X m m')).
Qed.

End Compare.
