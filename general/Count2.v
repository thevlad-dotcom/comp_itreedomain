From Stdlib Require Import Reals Lra FunctionalExtensionality.
From General Require Export StateExcProb.
From General Require Import Lemma1 Count.

Local Open Scope R_scope.

(* the example in the other order: State over (Exceptions + Probability) *)

Local Abbreviation EP := (exc_effect stop + prob_effect)%monad.

Local Abbreviation GE := (stateT_effect nat + EP)%monad.

Local Abbreviation CI2 :=
  (comb_inst (AxS (S:=nat)) (@AxEP stop) (commuting (stateT_effect nat) EP)).

Local Abbreviation j1 X m := (inj1 (stateT_effect nat) EP X%type m : itree_monad GE X%type).

Local Abbreviation j2 X m := (inj2 (stateT_effect nat) EP X%type m : itree_monad GE X%type).

(* the trees of Probability, inside the combination *)
Local Abbreviation h V m :=
  (inj2 (stateT_effect nat) EP V%type (inj2 (exc_effect stop) prob_effect V%type m)).

Definition hP : MONAD_MORPHISM (itree_monad prob_effect) (itree_monad GE) :=
mmor_comp (itree_in_right_mmor (stateT_effect nat) EP)
  (itree_in_right_mmor (exc_effect stop) prob_effect).

(* the operations *)

Definition getG : itree_monad GE nat := j1 nat fget.

Definition putG (s : nat) : itree_monad GE unit := j1 unit (fput s).

Definition flipG (p : Bounded 0 1) : itree_monad GE bool := h bool (fflip p).

Definition raiseG (X : Type) : itree_monad GE X :=
@impure GE X Empty_set
  (@inr (stateT_effect nat Empty_set) _ (@inl (exc_effect stop Empty_set) _ (Raise Stop)))
  (fun v : Empty_set => match v with end).

Definition choiceG [X : Type] (p : Bounded 0 1) (x y : itree_monad GE X) : itree_monad GE X :=
do b <- flipG p; if b then x else y.

(* the program: put 0; loop { b <- flip p; if b then incr else raise Stop } *)

Definition incrG : itree_monad GE unit := do n <- getG; putG (S n).

Definition bodyG (p : Bounded 0 1) : itree_monad GE unit :=
do b <- flipG p; if b then incrG else raiseG unit.

Definition count2 (p : Bounded 0 1) : itree_monad GE unit :=
putG 0;; While ret (itree_monad GE) true {{ bodyG p }}.

(* raise ignores its continuation *)
Lemma raise_absorb (X Y : Type) (f : X -> itree_monad GE Y) :
(do x <- raiseG X; f x) = raiseG Y.
Proof.
cbn [bind itree_monad].
unfold raiseG.
rewrite fbind_impure.
f_equal.
extensionality v.
destruct v.
Qed.

Lemma raise_absorb_f (X Y : Type) (f : X -> itree GE Y) : fbind (raiseG X) f = raiseG Y.
Proof.
exact (@raise_absorb X Y f).
Qed.

(* raise is the injection of raise Stop *)
Lemma raise_inj :
j2 Empty_set (trigger (@inl (exc_effect stop Empty_set) (prob_effect Empty_set) (Raise Stop))) =
raiseG Empty_set.
Proof.
unfold inj2, trigger, raiseG.
rewrite itree_in_right_impure.
f_equal.
extensionality v.
destruct v.
Qed.

(* the trees of Probability, through the injections *)

Lemma h_ret_bind (X V : Type) (v : V) (sigma : V -> itree_monad GE X) :
fbind (h V (fret v)) sigma = sigma v.
Proof.
rewrite (itree_in_right_fret (exc_effect stop) prob_effect),
  (itree_in_right_fret (stateT_effect nat) EP), fbind_fret_left.
reflexivity.
Qed.

Lemma h_bot_bind (X V : Type) (sigma : V -> itree_monad GE X) :
fbind (h V fbot) sigma = fbot.
Proof.
rewrite (itree_in_right_fbot (exc_effect stop) prob_effect),
  (itree_in_right_fbot (stateT_effect nat) EP), fbind_fbot.
reflexivity.
Qed.

Lemma h_choice_bind (X V : Type) (p : Bounded 0 1) (l r : PT V)
  (sigma : V -> itree_monad GE X) :
fbind (h V (choice p l r)) sigma = choiceG p (fbind (h V l) sigma) (fbind (h V r) sigma).
Proof.
unfold choice, choiceG, flipG.
rewrite itree_in_right_fbind, itree_in_right_fbind.
cbn [bind itree_monad].
rewrite fbind_assoc.
f_equal.
extensionality b.
now destruct b.
Qed.

(* the derivations of Probability carry over, for every substitution *)
Lemma transferP (X V : Type) (l r : PT V) (sigma : V -> itree_monad GE X) :
precP l r -> gprec CI2 (fbind (h V l) sigma) (fbind (h V r) sigma).
Proof.
intro H.
apply gp_bind; [ | intro; apply gp_refl].
apply (@gprec_map prob_effect GE hP InstP CI2); [ | exact H].
intros Y c (a & tau & Ha & ->).
right; left.
exists (map_axiom (inj2 (exc_effect stop) prob_effect) a), (fun v => hP Y (tau v)).
split.
- right; left.
  exists a.
  split; [exact Ha | reflexivity].
- rewrite (@map_instance prob_effect GE hP prob_effect (fun Y m => m) a Y tau).
  reflexivity.
Qed.

Lemma transferP_equiv (X V : Type) (l r : PT V) (sigma : V -> itree_monad GE X) :
pequivP l r -> gequiv CI2 (fbind (h V l) sigma) (fbind (h V r) sigma).
Proof.
intros [H1 H2].
split; apply transferP; assumption.
Qed.

Arguments transferP [X] V l r sigma _.

Arguments transferP_equiv [X] V l r sigma _.

(* the identities of Probability used below, in the combination *)

Lemma choiceG_prec (X : Type) (p : Bounded 0 1) (x x' y y' : itree_monad GE X) :
gprec CI2 x x' -> gprec CI2 y y' -> gprec CI2 (choiceG p x y) (choiceG p x' y').
Proof.
intros Hx Hy.
apply gp_bind; [apply gp_refl | ].
intros [ | ]; assumption.
Qed.

Lemma B1G (X : Type) (p : Bounded 0 1) (x y : itree_monad GE X) :
bounded_val p = 1 -> gequiv CI2 (choiceG p x y) x.
Proof.
intro Hp.
assert (H := transferP_equiv bool (choice p (fret true) (fret false)) (fret true)
  (fun b => if b then x else y) (B1 _ p (fret true) (fret false) Hp)).
rewrite h_choice_bind, !h_ret_bind in H.
exact H.
Qed.

Lemma B2G (X : Type) (p : Bounded 0 1) (x : itree_monad GE X) :
gequiv CI2 (choiceG p x x) x.
Proof.
assert (H := transferP_equiv unit (choice p (fret tt) (fret tt)) (fret tt)
  (fun _ => x) (B2 _ p (fret tt))).
rewrite h_choice_bind, !h_ret_bind in H.
exact H.
Qed.

Lemma C0G (X : Type) (p : Bounded 0 1) (x y : itree_monad GE X) :
bounded_val p = 0 -> gequiv CI2 (choiceG p x y) y.
Proof.
intro Hp.
assert (H := transferP_equiv bool (choice p (fret true) (fret false)) (fret false)
  (fun b => if b then x else y) (C0 _ p (fret true) (fret false) Hp)).
rewrite h_choice_bind, !h_ret_bind in H.
exact H.
Qed.

Lemma SCG (X : Type) (p p' : Bounded 0 1) (x y : itree_monad GE X) :
bounded_val p' = 1 - p -> gequiv CI2 (choiceG p x y) (choiceG p' y x).
Proof.
intro Hp.
assert (H := transferP_equiv bool (choice p (fret true) (fret false))
  (choice p' (fret false) (fret true))
  (fun b => if b then x else y) (SC _ p p' (fret true) (fret false) Hp)).
rewrite !h_choice_bind, !h_ret_bind in H.
exact H.
Qed.

Lemma I1G (X : Type) (a b w : Bounded 0 1) (c r : itree_monad GE X) :
a < 1 -> bounded_val w = a + (1 - a) * b ->
gequiv CI2 (choiceG a c (choiceG b c r)) (choiceG w c r).
Proof.
intros Ha Hw.
assert (H := transferP_equiv bool
  (choice a (fret true) (choice b (fret true) (fret false)))
  (choice w (fret true) (fret false))
  (fun v => if v then c else r) (I1 _ a b w (fret true) (fret false) Ha Hw)).
rewrite !h_choice_bind, !h_ret_bind in H.
exact H.
Qed.

(* x +_r bot is below x +_w bot when r <= w, in Probability *)
Lemma weight_monoP (V : Type) (r w : Bounded 0 1) (x : PT V) :
r <= w -> precP (choice r x fbot) (choice w x fbot).
Proof.
intro Hrw.
assert (Hr := bounded_prop r).
assert (Hw := bounded_prop w).
destruct (Req_EM_T r w) as [Heq | Hne].
{ apply precP_eq, choice_val, Heq. }
destruct (Req_EM_T w 1) as [Hw1 | Hw1].
{ eapply precP_trans; [ | apply pequivP_prec, pequivP_sym, B1, Hw1].
  eapply precP_trans; [apply choice_prec; [apply precP_refl | apply precP_bot] | ].
  apply pequivP_prec, B2. }
assert (Hw0 : 0 < w) by lra.
assert (Ht : 0 <= r / w <= 1) by (apply div_bounds; lra).
set (t := {| bounded_val := _; bounded_prop := Ht |} : Bounded 0 1).
assert (Hrw' : r < w) by lra.
assert (Hiw : 0 < / w) by (apply Rinv_0_lt_compat; lra).
assert (Hww : w * / w = 1) by (field; lra).
assert (Hq : 0 <= (r / w - r) / (1 - r) <= 1)
 by (apply div_bounds; [unfold Rdiv; nra | unfold Rdiv; nra | lra]).
set (q0 := {| bounded_val := _; bounded_prop := Hq |} : Bounded 0 1).
eapply precP_trans.
{ apply pequivP_prec.
  eapply pequivP_trans; [ | apply pequivP_sym].
  2:{ apply SA with (p := w) (r := t) (q := q0) (w := r).
      - lra.
      - cbn [t bounded_val].
        apply Rmult_lt_reg_r with (r := w); [lra | ].
        field_simplify; lra.
      - cbn [t bounded_val].
        field.
        lra.
      - cbn [q0 t bounded_val].
        field.
        lra. }
  apply choice_pequiv; [apply pequivP_refl | ].
  apply pequivP_sym, B2. }
eapply precP_trans; [apply choice_prec; [apply precP_refl | apply precP_bot] | ].
apply pequivP_prec, B2.
Qed.

Lemma weight_monoG (X : Type) (r w : Bounded 0 1) (x : itree_monad GE X) :
r <= w -> gprec CI2 (choiceG r x fbot) (choiceG w x fbot).
Proof.
intro Hrw.
assert (H := transferP bool (choice r (fret true) fbot) (choice w (fret true) fbot)
  (fun v => if v then x else fbot) (weight_monoP _ r w (fret true) Hrw)).
rewrite !h_choice_bind, !h_ret_bind, !h_bot_bind in H.
exact H.
Qed.

(* (Cont), in the combination *)
Lemma contG (X : Type) (x m : itree_monad GE X) :
(forall r : Bounded 0 1, r < 1 -> gprec CI2 (choiceG r x fbot) m) -> gprec CI2 x m.
Proof.
intro H.
pose (sigma := fun b : bool => if b then x else m).
assert (Hc := @gp_inst GE CI2 X
  (instance (inj2 (stateT_effect nat) EP)
    (map_axiom (inj2 (exc_effect stop) prob_effect) ax_cont) sigma)).
cbn [instance map_axiom ax_cont cl_prem_l cl_prem_r cl_concl_l cl_concl_r ax_prem_l
  ax_prem_r ax_concl_l ax_concl_r ax_vars ax_index] in Hc.
rewrite !h_ret_bind in Hc.
apply Hc.
- right; left.
  exists (map_axiom (inj2 (exc_effect stop) prob_effect) ax_cont), sigma.
  split; [ | reflexivity].
  right; left.
  exists ax_cont.
  split; [right; right; right; right; reflexivity | reflexivity].
- intros [r Hr].
  cbn [proj1_sig].
  rewrite h_choice_bind, h_ret_bind, h_bot_bind.
  exact (H r Hr).
Qed.

(* State in the combination: Lemma 2 of [N], (S4), (S5) and the commuting equations *)

Lemma get_discard (X : Type) (m : itree_monad GE X) :
gequiv CI2 (do _ <- getG; m) m.
Proof.
assert (H1 := lemma2 nat (@AxEP stop) X m).
pose (sigma := fun st : nat * nat => fbind (j1 unit (fput (snd st))) (fun _ => m)).
assert (H4 := @eq1 nat EP (@AxEP stop) (nat * nat)
  (fbind fget (fun s => fbind fget (fun t => fret (s, t))))
  (fbind fget (fun s => fret (s, s))) X sigma
  (fun a Ha => or_intror (or_intror (or_intror (or_introl Ha))))).
assert (E1 : fbind (inj1 (stateT_effect nat) EP _
    (fbind fget (fun s => fbind fget (fun t => fret (s, t))))) sigma =
  fbind (j1 nat fget) (fun _ =>
    fbind (j1 nat fget) (fun t => fbind (j1 unit (fput t)) (fun _ => m)))).
{ rewrite (inj1_bind nat EP), fbind_assoc.
  f_equal.
  extensionality s.
  rewrite (inj1_bind nat EP), fbind_assoc.
  f_equal.
  extensionality t.
  rewrite (inj1_ret nat EP), fbind_fret_left.
  reflexivity. }
assert (E2 : fbind (inj1 (stateT_effect nat) EP _
    (fbind fget (fun s => fret (s, s)))) sigma =
  fbind (j1 nat fget) (fun s => fbind (j1 unit (fput s)) (fun _ => m))).
{ rewrite (inj1_bind nat EP), fbind_assoc.
  f_equal.
  extensionality s.
  rewrite (inj1_ret nat EP), fbind_fret_left.
  reflexivity. }
assert (H4' : gequiv CI2
  (fbind (j1 nat fget) (fun _ =>
    fbind (j1 nat fget) (fun t => fbind (j1 unit (fput t)) (fun _ => m))))
  (fbind (j1 nat fget) (fun s => fbind (j1 unit (fput s)) (fun _ => m))))
 by (rewrite <- E1, <- E2; exact H4).
eapply gequiv_trans.
{ apply gequiv_bind; [apply gequiv_refl | ].
  intro s.
  exact H1. }
eapply gequiv_trans; [exact H4' | ].
apply gequiv_sym.
exact H1.
Qed.

Lemma put_bot (X : Type) (s : nat) : gequiv CI2 (putG s;; (fbot : itree_monad GE X)) fbot.
Proof.
assert (H := @eq1 nat EP (@AxEP stop) Empty_set (fbind (fput s) (fun _ => fbot)) fbot X
  (fun v : Empty_set => match v with end)
  (fun a Ha => or_intror (or_intror (or_intror (or_intror (ex_intro _ s Ha)))))).
rewrite (inj1_bind nat EP) in H.
cbn beta in H.
rewrite !(inj1_bot nat EP), fbind_assoc in H.
cbn beta in H.
rewrite !fbind_fbot in H.
exact H.
Qed.

(* the commuting equation of a State operation with raise *)
Lemma state_raise (A X : Type) (o1 : stateT_effect nat A) :
gequiv CI2 (do _ <- j1 A (trigger o1); raiseG X) (raiseG X).
Proof.
assert (H := @eq12 nat EP (@AxEP stop) (A * Empty_set)
  (fbind (j1 A (trigger o1)) (fun x =>
    fbind (j2 Empty_set (trigger (@inl (exc_effect stop Empty_set) (prob_effect Empty_set)
      (Raise Stop)))) (fun y => fret (x, y))))
  (fbind (j2 Empty_set (trigger (@inl (exc_effect stop Empty_set) (prob_effect Empty_set)
      (Raise Stop)))) (fun y => fbind (j1 A (trigger o1)) (fun x => fret (x, y))))
  X (fun ab : A * Empty_set => match snd ab with end)
  (fun a Ha => ltac:(exists A, Empty_set, o1,
     (@inl (exc_effect stop Empty_set) (prob_effect Empty_set) (Raise Stop)); exact Ha))).
rewrite !raise_inj in H.
assert (E1 : fbind (fbind (j1 A (trigger o1)) (fun x =>
    fbind (raiseG Empty_set) (fun y => fret (x, y))))
    (fun ab : A * Empty_set => match snd ab with end) =
  (do _ <- j1 A (trigger o1); raiseG X)).
{ cbn [bind itree_monad].
  rewrite fbind_assoc.
  f_equal.
  extensionality x.
  rewrite !raise_absorb_f.
  reflexivity. }
assert (E2 : fbind (fbind (raiseG Empty_set) (fun y =>
    fbind (j1 A (trigger o1)) (fun x => fret (x, y))))
    (fun ab : A * Empty_set => match snd ab with end) =
  raiseG X).
{ rewrite !raise_absorb_f.
  reflexivity. }
rewrite E1, E2 in H.
exact H.
Qed.

(* the commuting equation of put with flip *)
Lemma put_choice (X : Type) (s : nat) (p : Bounded 0 1) (x y : itree_monad GE X) :
gequiv CI2 (putG s;; choiceG p x y) (choiceG p (putG s;; x) (putG s;; y)).
Proof.
assert (Hf : j2 bool (trigger (@inr (exc_effect stop bool) (prob_effect bool) (Flip p))) =
  flipG p).
{ unfold flipG, fflip.
  f_equal.
  apply General.Exceptions.trigger_inr. }
assert (H := @eq12 nat EP (@AxEP stop) (unit * bool)
  (fbind (j1 unit (trigger (Put s))) (fun a =>
    fbind (j2 bool (trigger (@inr (exc_effect stop bool) (prob_effect bool) (Flip p))))
      (fun b => fret (a, b))))
  (fbind (j2 bool (trigger (@inr (exc_effect stop bool) (prob_effect bool) (Flip p))))
    (fun b => fbind (j1 unit (trigger (Put s))) (fun a => fret (a, b))))
  X (fun ab => if snd ab then x else y)
  (fun a Ha => ltac:(exists unit, bool, (Put s),
     (@inr (exc_effect stop bool) (prob_effect bool) (Flip p)); exact Ha))).
rewrite !Hf in H.
assert (E1 : fbind (fbind (j1 unit (trigger (Put s))) (fun a =>
    fbind (flipG p) (fun b => fret (a, b)))) (fun ab => if snd ab then x else y) =
  (putG s;; choiceG p x y)).
{ unfold choiceG.
  cbn [bind itree_monad].
  rewrite fbind_assoc.
  f_equal.
  extensionality a.
  rewrite fbind_assoc.
  f_equal.
  extensionality b.
  rewrite fbind_fret_left.
  reflexivity. }
assert (E2 : fbind (fbind (flipG p) (fun b =>
    fbind (j1 unit (trigger (Put s))) (fun a => fret (a, b))))
    (fun ab => if snd ab then x else y) =
  choiceG p (putG s;; x) (putG s;; y)).
{ unfold choiceG.
  cbn [bind itree_monad].
  rewrite fbind_assoc.
  f_equal.
  extensionality b.
  rewrite fbind_assoc.
  destruct b.
  - f_equal.
    extensionality a.
    rewrite fbind_fret_left.
    reflexivity.
  - f_equal.
    extensionality a.
    rewrite fbind_fret_left.
    reflexivity. }
rewrite E1, E2 in H.
exact H.
Qed.

(* incr before raise +_q bot changes nothing *)
Lemma incr_choice (q : Bounded 0 1) :
gequiv CI2 (incrG;; choiceG q (raiseG unit) fbot) (choiceG q (raiseG unit) fbot).
Proof.
unfold incrG.
rewrite bind_assoc.
eapply gequiv_trans; [ | apply get_discard].
apply gequiv_bind; [apply gequiv_refl | ].
intro n.
eapply gequiv_trans; [apply put_choice | ].
apply gequiv_bind; [apply gequiv_refl | ].
intros [ | ].
- exact (state_raise unit (Put (S n))).
- apply put_bot.
Qed.

Lemma incr_raise : gequiv CI2 (incrG;; raiseG unit) (raiseG unit).
Proof.
unfold incrG.
rewrite bind_assoc.
eapply gequiv_trans; [ | exact (state_raise unit (Get nat))].
apply gequiv_bind; [apply gequiv_refl | ].
intro n.
exact (state_raise unit (Put (S n))).
Qed.

(* the approximations of the loop *)

Definition Ln (p : Bounded 0 1) (n : nat) : itree_monad GE unit :=
while_fuel (itree_monad GE) n (ret (itree_monad GE) true) (bodyG p).

Lemma Ln_S (p : Bounded 0 1) (n : nat) :
Ln p (S n) = choiceG p (incrG;; Ln p n) (raiseG unit).
Proof.
unfold Ln.
rewrite while_fuel_S, ret_left.
cbn beta iota.
unfold bodyG, choiceG.
rewrite bind_assoc.
f_equal.
extensionality b.
destruct b; [reflexivity | ].
apply raise_absorb.
Qed.

Lemma Ln_directed (p : Bounded 0 1) : is_directed (fun x => exists n, x = Ln p n).
Proof.
exact (iterate_directed _ (whileF_is_monotonic (itree_monad GE)
  (ret (itree_monad GE) true) (bodyG p))).
Qed.

Lemma Ln_le (p : Bounded 0 1) (n : nat) :
ord (Ln p n) (While ret (itree_monad GE) true {{ bodyG p }}).
Proof.
rewrite while_lub_while_fuel.
apply (proj1 (lub_is_lub _ (Ln_directed p))).
exists n.
reflexivity.
Qed.

(* each approximation is below raise *)
Lemma Ln_upper (p : Bounded 0 1) (n : nat) : gprec CI2 (Ln p n) (raiseG unit).
Proof.
induction n as [ | n IH].
- apply gp_bot.
- rewrite Ln_S.
  eapply gp_trans; [ | apply gequiv_prec, (B2G _ p (raiseG unit))].
  apply choiceG_prec; [ | apply gp_refl].
  eapply gp_trans; [ | apply gequiv_prec, incr_raise].
  apply gp_bind; [apply gp_refl | ].
  intros _.
  exact IH.
Qed.

(* 1 - p^n *)
Lemma pow_bounds (p : R) (n : nat) : 0 <= p <= 1 -> 0 <= p ^ n <= 1.
Proof.
intro Hp.
induction n as [ | n IH]; cbn; nra.
Qed.

Lemma q_bounds (p : Bounded 0 1) (n : nat) : 0 <= 1 - p ^ n <= 1.
Proof.
assert (H := pow_bounds n (bounded_prop p)).
lra.
Qed.

Definition q (p : Bounded 0 1) (n : nat) : Bounded 0 1 := {|
  bounded_val := 1 - p ^ n;
  bounded_prop := q_bounds p n
|}.

(* raise +_(1 - p^n) bot is below the n-th approximation *)
Lemma Ln_lower (p : Bounded 0 1) (n : nat) :
gprec CI2 (choiceG (q p n) (raiseG unit) fbot) (Ln p n).
Proof.
assert (Hp := bounded_prop p).
induction n as [ | n IH].
- apply gequiv_prec, C0G.
  cbn.
  ring.
- rewrite Ln_S.
  destruct (Req_EM_T p 0) as [H0 | H0].
  + (* p = 0: both sides are raise *)
    eapply gp_trans.
    { apply gequiv_prec, B1G.
      cbn [q bounded_val].
      rewrite H0.
      cbn.
      ring. }
    apply gequiv_prec, gequiv_sym, C0G, H0.
  + (* 0 < p: (1 - p^(n+1)) = (1 - p) + p (1 - p^n) *)
    eapply gp_trans.
    { apply gequiv_prec, gequiv_sym, (I1G _ (pr_opp p) (q p n) (q p (S n))).
      - cbn [pr_opp bounded_val].
        lra.
      - cbn [pr_opp q bounded_val pow].
        ring. }
    eapply gp_trans.
    { apply gequiv_prec, (SCG _ (pr_opp p) p).
      cbn [pr_opp bounded_val].
      ring. }
    apply choiceG_prec; [ | apply gp_refl].
    eapply gp_trans; [apply gequiv_prec, gequiv_sym, (incr_choice (q p n)) | ].
    apply gp_bind; [apply gp_refl | ].
    intros _.
    exact IH.
Qed.

(* the loop is equivalent to raise, for p < 1 *)
Lemma loop_raise2 (p : Bounded 0 1) :
p < 1 -> gequiv CI2 (While ret (itree_monad GE) true {{ bodyG p }}) (raiseG unit).
Proof.
intro Hp1.
assert (Hp := bounded_prop p).
split.
- rewrite while_lub_while_fuel.
  apply gp_lub; [exact (Ln_directed p) | ].
  intros d [n ->].
  apply Ln_upper.
- apply contG.
  intros r Hr.
  assert (Habs : Rabs p < 1) by (rewrite Rabs_pos_eq; lra).
  destruct (pow_lt_1_zero p Habs (1 - r) ltac:(lra)) as [N HN].
  specialize (HN N (Nat.le_refl N)).
  rewrite Rabs_pos_eq in HN by (apply pow_le; lra).
  eapply gp_trans; [apply (weight_monoG _ r (q p N)) | ].
  { cbn [q bounded_val].
    lra. }
  eapply gp_trans; [apply Ln_lower | ].
  apply le_prec, Ln_le.
Qed.

(* the example: the count is lost *)
Theorem count2_correct (p : Bounded 0 1) :
p < 1 -> gequiv CI2 (count2 p) (raiseG unit).
Proof.
intro Hp1.
unfold count2.
apply gequiv_trans with (m2 := putG 0;; raiseG unit).
{ apply gequiv_bind; [apply gequiv_refl | ].
  intros _.
  exact (loop_raise2 p Hp1). }
exact (state_raise unit (Put 0%nat)).
Qed.
