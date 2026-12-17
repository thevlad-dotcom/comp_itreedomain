From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From General Require Export ExcStateProb.
From General Require Import Lemma1.
From Examples Require Import FlipIncrWhileTrue.
From General Require StateProbTests.

(* the example of Exceptions over (State + Probability): count heads until tails, then raise *)

Inductive stop : Type := Stop.

Local Abbreviation SP := (stateT_effect nat + prob_effect)%monad.

Local Abbreviation G := (exc_effect stop + SP)%monad.

Local Abbreviation i1 X m := (inj1 (exc_effect stop) SP X%type m : itree_monad G X%type).

Local Abbreviation i2 X m := (inj2 (exc_effect stop) SP X%type m : itree_monad G X%type).

(* the equivalences of State + Probability as one effect, and of the combination *)
Local Abbreviation pequivSP := (gequiv (instances (fun Y m => m) (@AxSP nat))).

Local Abbreviation pequivG := (pequiv (AxE (Exc:=stop)) (@AxSP nat) (@no_axioms12 stop SP)).

(* n <- get; put (n + 1) *)
Definition incr : itree_monad SP unit := do n <- ffget; ffput (S n).

(* b <- flip p; if b then incr else raise Stop *)
Definition body (p : Bounded 0 1) : itree_monad G unit :=
do b <- i2 bool (ffflip p); if b then i2 unit incr else i1 unit (fraise Stop).

(* put 0; loop { b <- flip p; if b then incr else raise Stop } *)
Definition count (p : Bounded 0 1) : itree_monad G unit :=
i2 unit (ffput 0);; While ret (itree_monad G) true {{ body p }}.

(* the injections, in monad notation *)

Lemma i2_bind (X Y : Type) (m : itree_monad SP Y) (f : Y -> itree_monad SP X) :
i2 X (do y <- m; f y) = do y <- i2 Y m; i2 X (f y).
Proof.
apply itree_in_right_fbind.
Qed.

Lemma i2_while (c : itree_monad SP bool) (b : itree_monad SP unit) :
i2 unit (While c {{ b }}) = While i2 bool c {{ i2 unit b }}.
Proof.
exact (mmor_while c b (itree_in_right_mmor (exc_effect stop) SP)).
Qed.

Lemma raise_k (Y : Type) (k : unit -> itree_monad G Y) :
(do x <- i1 unit (fraise Stop); k x) = i1 Y (fraise Stop).
Proof.
exact (inj1_fraise SP Y Stop k).
Qed.

(* the loop that raises is the loop of T2 followed by raise Stop, as trees *)

Lemma fuel_eq (p : Bounded 0 1) (n : nat) :
while_fuel (itree_monad G) n (ret (itree_monad G) true) (body p) =
do u <- while_fuel (itree_monad G) n (i2 bool (ffflip p)) (i2 unit incr);
i1 unit (fraise Stop).
Proof.
induction n as [ | n IH].
- exact (eq_sym (@bind_strict (itree_monad G) unit unit
    (fun _ => i1 unit (fraise Stop)))).
- rewrite !while_fuel_S, ret_left.
  cbn beta iota.
  unfold body.
  rewrite !bind_assoc.
  f_equal.
  extensionality b.
  destruct b.
  + rewrite bind_assoc.
    f_equal.
    extensionality u.
    exact IH.
  + rewrite raise_k, ret_left.
    reflexivity.
Qed.

Lemma loop_raise (p : Bounded 0 1) :
While ret (itree_monad G) true {{ body p }} =
do u <- i2 unit (While ffflip p {{ incr }}); i1 unit (fraise Stop).
Proof.
rewrite i2_while, !while_lub_while_fuel.
set (D := fun x => exists n,
  x = while_fuel (itree_monad G) n (i2 bool (ffflip p)) (i2 unit incr)).
assert (HD : is_directed D)
 by exact (iterate_directed _ (whileF_is_monotonic (itree_monad G)
   (i2 bool (ffflip p)) (i2 unit incr))).
destruct (@bind_continuous_fst (itree_monad G) unit unit
  (fun _ => i1 unit (fraise Stop)) D HD) as [_ Heq].
cbn beta in Heq.
rewrite Heq.
f_equal.
extensionality x.
apply propositional_extensionality.
split.
- intros [n ->].
  exists (while_fuel (itree_monad G) n (i2 bool (ffflip p)) (i2 unit incr)).
  split; [exists n; reflexivity | apply fuel_eq].
- intros (y & [n ->] & ->).
  exists n.
  symmetry.
  apply fuel_eq.
Qed.

(* in State + Probability: get; ret tt is equivalent to ret tt *)
Lemma get_discard :
pequivSP (do _ <- ffget; ret (itree_monad SP) tt) (ret (itree_monad SP) tt).
Proof.
assert (H1 := lemma2 nat AxP unit (fret tt)).
pose (sigma := fun st : nat * nat =>
  fbind (inj1 (stateT_effect nat) prob_effect unit (fput (snd st))) (fun _ => @fret SP _ tt)).
assert (H4 := @eq1 nat prob_effect AxP (nat * nat)
  (fbind fget (fun s => fbind fget (fun t => fret (s, t))))
  (fbind fget (fun s => fret (s, s))) unit sigma
  (fun a Ha => or_intror (or_intror (or_intror (or_introl Ha))))).
assert (E1 : fbind (inj1 (stateT_effect nat) prob_effect _
    (fbind fget (fun s => fbind fget (fun t => fret (s, t))))) sigma =
  fbind (inj1 (stateT_effect nat) prob_effect nat fget) (fun _ =>
    fbind (inj1 (stateT_effect nat) prob_effect nat fget) (fun t =>
      fbind (inj1 (stateT_effect nat) prob_effect unit (fput t)) (fun _ => fret tt)))).
{ rewrite (inj1_bind nat prob_effect), fbind_assoc.
  f_equal.
  extensionality s.
  rewrite (inj1_bind nat prob_effect), fbind_assoc.
  f_equal.
  extensionality t.
  rewrite (inj1_ret nat prob_effect), fbind_fret_left.
  reflexivity. }
assert (E2 : fbind (inj1 (stateT_effect nat) prob_effect _
    (fbind fget (fun s => fret (s, s)))) sigma =
  fbind (inj1 (stateT_effect nat) prob_effect nat fget) (fun s =>
    fbind (inj1 (stateT_effect nat) prob_effect unit (fput s)) (fun _ => fret tt))).
{ rewrite (inj1_bind nat prob_effect), fbind_assoc.
  f_equal.
  extensionality s.
  rewrite (inj1_ret nat prob_effect), fbind_fret_left.
  reflexivity. }
rewrite E1, E2 in H4.
assert (H : gequiv (comb_inst (AxS (S:=nat)) AxP (commuting (stateT_effect nat) prob_effect))
  (do _ <- ffget; ret (itree_monad SP) tt) (ret (itree_monad SP) tt)).
{ eapply gequiv_trans.
  { apply gequiv_bind; [apply gequiv_refl | ].
    intro s.
    exact H1. }
  eapply gequiv_trans; [exact H4 | ].
  apply gequiv_sym.
  exact H1. }
destruct H as [Ha Hb].
split; apply comb_prec_iff; assumption.
Qed.

(* T2 of [N], in State + Probability as one effect *)
Lemma T2_SP (p : Bounded 0 1) :
pequivSP (fflip_incr_while_true p) (ffput 0;; geom p 0).
Proof.
destruct (General.StateProbTests.T2 p) as [Ha Hb].
split; apply comb_prec_iff; assumption.
Qed.

(* the example *)
Theorem count_correct (p : Bounded 0 1) :
pequivG (count p) (do n <- i2 nat (ffput 0;; geom p 0); i1 unit (fraise Stop)).
Proof.
set (A := (ffput 0;; While ffflip p {{ incr }}) : itree_monad SP unit).
set (B := (do n <- (ffput 0;; geom p 0); ret (itree_monad SP) tt) : itree_monad SP unit).
(* in State + Probability: A is equivalent to B *)
assert (HAB : pequivSP A B).
{ apply gequiv_trans with (m2 := do x <- A; (do _ <- ffget; ret (itree_monad SP) tt)).
  { eapply gequiv_trans.
    { apply gequiv_eq.
      symmetry.
      exact (@ret_right (itree_monad SP) unit A). }
    apply gequiv_bind; [apply gequiv_refl | ].
    intros [].
    apply gequiv_sym, get_discard. }
  eapply gequiv_trans.
  { apply gequiv_eq.
    transitivity (do n <- fflip_incr_while_true p; ret (itree_monad SP) tt).
    - unfold A, fflip_incr_while_true.
      rewrite !bind_assoc.
      reflexivity.
    - reflexivity. }
  apply gequiv_bind; [apply T2_SP | ].
  intro n.
  apply gequiv_refl. }
(* carried to the combination by Lemma 1 *)
assert (Hi : pequivG (i2 unit A) (i2 unit B)).
{ destruct HAB as [Ha Hb].
  split; apply lemma1; assumption. }
(* the derivation *)
eapply gequiv_trans.
{ apply gequiv_eq.
  unfold count.
  rewrite loop_raise.
  transitivity (do u <- i2 unit A; i1 unit (fraise Stop)).
  - unfold A.
    rewrite i2_bind, !bind_assoc.
    reflexivity.
  - reflexivity. }
eapply gequiv_trans.
{ apply gequiv_bind; [exact Hi | ].
  intro u.
  apply gequiv_refl. }
apply gequiv_eq.
unfold B, inj2.
cbn [bind ret itree_monad].
rewrite itree_in_right_fbind, fbind_assoc.
f_equal.
extensionality n.
rewrite itree_in_right_fret, fbind_fret_left.
reflexivity.
Qed.
