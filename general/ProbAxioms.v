From Stdlib Require Import Lra FunctionalExtensionality.
From Prob Require Export Itree.
From General Require Export Soundness.
From General Require Export Lib.

Local Open Scope R_scope.

(* the trees of Probability *)
Abbreviation PT := (itree prob_effect).

(* x +_p y *)
Definition choice [X : Type] (p : Bounded 0 1) (x y : PT X) : PT X :=
fbind (fflip p) (fun b => if b then x else y).

(* three variables *)
Inductive var3 : Type := vx | vy | vz.

(* the axiom (Cont) *)
Definition ax_cont : axiom prob_effect := {|
  ax_vars := bool;
  ax_index := {r : Bounded 0 1 | r < 1};
  ax_prem_l := fun j => choice (proj1_sig j) (fret true) fbot;
  ax_prem_r := fun _ => fret false;
  ax_concl_l := fret true;
  ax_concl_r := fret false
|}.

(* the axioms of Probability: (B1), (B2), (SC), (SA) and (Cont) *)
Definition AxP (a : axiom prob_effect) : Prop :=
equation bool (choice pr_1 (fret true) (fret false)) (fret true) a \/
(exists p, equation unit (choice p (fret tt) (fret tt)) (fret tt) a) \/
(exists p, equation bool (choice p (fret true) (fret false))
  (choice (pr_opp p) (fret false) (fret true)) a) \/
(exists p r q : Bounded 0 1, p < 1 /\ r < 1 /\ q * (1 - p * r) = r - p * r /\
 equation var3 (choice r (choice p (fret vx) (fret vy)) (fret vz))
  (choice (pr_mult p r) (fret vx) (choice q (fret vy) (fret vz))) a) \/
a = ax_cont.

Definition InstP : forall X, clause prob_effect X -> Prop :=
instances (fun Y (m : PT Y) => m) AxP.

Abbreviation precP := (gprec InstP).

Abbreviation pequivP := (gequiv InstP).

(* the congruence rules, for the precongruence of Probability *)

Lemma precP_refl (X : Type) (m : PT X) : precP m m.
Proof.
apply gp_refl.
Qed.

Lemma precP_trans (X : Type) (m1 m2 m3 : PT X) :
precP m1 m2 -> precP m2 m3 -> precP m1 m3.
Proof.
apply gp_trans.
Qed.

Lemma precP_bind (X Y : Type) (m m' : PT Y) (f f' : Y -> PT X) :
precP m m' -> (forall y, precP (f y) (f' y)) ->
precP (fbind m f) (fbind m' f').
Proof.
apply gp_bind.
Qed.

Lemma precP_bot (X : Type) (m : PT X) : precP fbot m.
Proof.
apply gp_bot.
Qed.

Lemma precP_eq (X : Type) (m m' : PT X) : m = m' -> precP m m'.
Proof.
apply gp_eq.
Qed.

Lemma pequivP_refl (X : Type) (m : PT X) : pequivP m m.
Proof.
apply gequiv_refl.
Qed.

Lemma pequivP_eq (X : Type) (m m' : PT X) : m = m' -> pequivP m m'.
Proof.
apply gequiv_eq.
Qed.

Lemma pequivP_sym (X : Type) (m m' : PT X) : pequivP m m' -> pequivP m' m.
Proof.
apply gequiv_sym.
Qed.

Lemma pequivP_trans (X : Type) (m1 m2 m3 : PT X) :
pequivP m1 m2 -> pequivP m2 m3 -> pequivP m1 m3.
Proof.
apply gequiv_trans.
Qed.

Lemma pequivP_prec (X : Type) (m m' : PT X) : pequivP m m' -> precP m m'.
Proof.
apply gequiv_prec.
Qed.

(* the substitution of variables in a choice *)

Lemma choice_bind (X Y : Type) (p : Bounded 0 1) (x y : PT Y) (f : Y -> PT X) :
fbind (choice p x y) f = choice p (fbind x f) (fbind y f).
Proof.
unfold choice.
rewrite fbind_assoc.
f_equal.
extensionality b.
now destruct b.
Qed.

(* the instances of the axioms *)

Lemma B1_ax (X : Type) (x y : PT X) : pequivP (choice pr_1 x y) x.
Proof.
pose (sigma := fun b : bool => if b then x else y).
assert (H := equation_gequiv AxP bool (choice pr_1 (fret true) (fret false))
  (fret true) sigma (fun a Ha => or_introl Ha)).
rewrite choice_bind, !fbind_fret_left in H.
exact H.
Qed.

Lemma B2_ax (X : Type) (p : Bounded 0 1) (x : PT X) : pequivP (choice p x x) x.
Proof.
pose (sigma := fun _ : unit => x).
assert (H := equation_gequiv AxP unit (choice p (fret tt) (fret tt))
  (fret tt) sigma (fun a Ha => or_intror (or_introl (ex_intro _ p Ha)))).
rewrite choice_bind, !fbind_fret_left in H.
exact H.
Qed.

Lemma SC_ax (X : Type) (p : Bounded 0 1) (x y : PT X) :
pequivP (choice p x y) (choice (pr_opp p) y x).
Proof.
pose (sigma := fun b : bool => if b then x else y).
assert (H := equation_gequiv AxP bool (choice p (fret true) (fret false))
  (choice (pr_opp p) (fret false) (fret true)) sigma
  (fun a Ha => or_intror (or_intror (or_introl (ex_intro _ p Ha))))).
rewrite !choice_bind, !fbind_fret_left in H.
exact H.
Qed.

Lemma SA_ax (X : Type) (p r q : Bounded 0 1) (x y z : PT X) :
p < 1 -> r < 1 -> q * (1 - p * r) = r - p * r ->
pequivP (choice r (choice p x y) z) (choice (pr_mult p r) x (choice q y z)).
Proof.
intros Hp Hr Hq.
pose (sigma := fun v => match v with vx => x | vy => y | vz => z end).
assert (H := equation_gequiv AxP var3
  (choice r (choice p (fret vx) (fret vy)) (fret vz))
  (choice (pr_mult p r) (fret vx) (choice q (fret vy) (fret vz))) sigma).
rewrite !choice_bind, !fbind_fret_left in H.
apply H.
intros a Ha.
right; right; right; left.
exists p, r, q.
repeat split; assumption.
Qed.

Lemma cont_rule (X : Type) (x m : PT X) :
(forall r : Bounded 0 1, r < 1 -> precP (choice r x fbot) m) -> precP x m.
Proof.
intro H.
pose (sigma := fun b : bool => if b then x else m).
assert (Hc := inst_prec AxP ax_cont sigma).
cbn [ax_cont ax_concl_l ax_concl_r ax_prem_l ax_prem_r ax_vars ax_index] in Hc.
rewrite !fbind_fret_left in Hc.
apply Hc.
- right; right; right; right; reflexivity.
- intros [r Hr].
  cbn [proj1_sig].
  rewrite choice_bind, fbind_fret_left, fbind_fbot.
  apply H, Hr.
Qed.

(* the denotation of Probability, from the report *)

Definition semP [X : Type] (u : PT X) : prob_monad X := denote_prob_mmor X u.

Lemma semP_ret (X : Type) (x : X) : semP (fret x) = ret prob_monad x.
Proof.
exact (mmor_ret denote_prob_mmor x).
Qed.

Lemma semP_bot (X : Type) : semP (fbot : PT X) = bot.
Proof.
exact (mmor_strict denote_prob_mmor X).
Qed.

Lemma semP_bind (X Y : Type) (m : PT Y) (f : Y -> PT X) :
semP (fbind m f) = do y <- semP m; semP (f y).
Proof.
exact (mmor_bind denote_prob_mmor X m f).
Qed.

Lemma semP_flip (p : Bounded 0 1) : semP (fflip p) = flip p.
Proof.
unfold semP, denote_prob_mmor, fflip, trigger.
cbn [mmor denote_monad_mmor].
rewrite denote_monad_impure.
cbn [denote_prob_effect].
etransitivity.
{ apply f_equal.
  extensionality b.
  apply denote_monad_fret. }
apply ret_right.
Qed.

Arguments semP : simpl never.

(* values of denotations *)

Lemma pval_bind (X Y : Type) (m : prob_monad Y) (f : Y -> prob_monad X)
  (k : X -> Bounded 0 1) :
fonc (do y <- m; f y) k = fonc m (fun y => fonc (f y) k).
Proof.
reflexivity.
Qed.

Lemma val_bind (X Y : Type) (m : PT Y) (f : Y -> PT X) (k : X -> Bounded 0 1) :
fonc (semP (fbind m f)) k = fonc (semP m) (fun y => fonc (semP (f y)) k).
Proof.
rewrite semP_bind.
reflexivity.
Qed.

Lemma val_ret (X : Type) (x : X) (k : X -> Bounded 0 1) :
fonc (semP (fret x)) k = k x.
Proof.
rewrite semP_ret.
reflexivity.
Qed.

Lemma val_bot (X : Type) (k : X -> Bounded 0 1) :
bounded_val (fonc (semP (fbot : PT X)) k) = 0.
Proof.
rewrite semP_bot.
reflexivity.
Qed.

Lemma val_flip (p : Bounded 0 1) (k : bool -> Bounded 0 1) :
bounded_val (fonc (semP (fflip p)) k) = p * k true + (1 - p) * k false.
Proof.
rewrite semP_flip.
reflexivity.
Qed.

Lemma val_choice (X : Type) (p : Bounded 0 1) (x y : PT X) (k : X -> Bounded 0 1) :
bounded_val (fonc (semP (choice p x y)) k) =
p * fonc (semP x) k + (1 - p) * fonc (semP y) k.
Proof.
unfold choice.
rewrite val_bind, val_flip.
reflexivity.
Qed.

(* the order of the model is pointwise *)
Lemma ord_prob (X : Type) (u v : prob_monad X) :
ord u v <-> forall k : X -> Bounded 0 1, bounded_val (fonc u k) <= fonc v k.
Proof.
split; intros H k; exact (H k).
Qed.

Lemma eq_prob (X : Type) (u v : prob_monad X) :
(forall k : X -> Bounded 0 1, bounded_val (fonc u k) = fonc v k) -> u = v.
Proof.
intro H.
apply CONT_equal.
extensionality k.
apply bounded_equal, H.
Qed.

(* the axioms of Probability are sound for every substitution *)
Lemma AxP_sound (a : axiom prob_effect) : AxP a -> axiom_sound denote_prob_mmor a.
Proof.
intros [H | [[p H] | [[p H] | [(p & r & q & Hp & Hr & Hq & H) | ->]]]];
 try (eapply equation_sound; [ | exact H]; apply eq_prob; intro k;
      fold (@semP bool); fold (@semP unit); fold (@semP var3);
      rewrite ?val_choice, ?val_ret).
- (* B1 *)
  cbn [pr_1 bounded_val]; ring.
- (* B2 *)
  ring.
- (* SC *)
  cbn [pr_opp bounded_val]; ring.
- (* SA *)
  cbn [pr_mult bounded_val].
  apply SA_real.
  exact Hq.
- (* Cont *)
  intros Y g Hp.
  cbn [ax_cont ax_concl_l ax_concl_r ax_prem_l ax_prem_r ax_vars] in *.
  change (denote_prob_mmor bool ?u) with (semP u) in *.
  rewrite !semP_ret, !ret_left.
  apply ord_prob.
  intro k.
  apply cont_real.
  + apply bounded_prop.
  + apply bounded_prop.
  + intros r Hr.
    specialize (Hp (exist _ r Hr)).
    cbn [proj1_sig] in Hp.
    rewrite semP_ret, ret_left in Hp.
    apply ord_prob with (k := k) in Hp.
    rewrite pval_bind, val_choice, val_ret, val_bot in Hp.
    lra.
Qed.

(* soundness *)
Theorem precP_sound (X : Type) (u u' : PT X) : precP u u' -> ord (semP u) (semP u').
Proof.
apply (gprec_sound denote_prob_mmor InstP).
apply instances_sound.
exact AxP_sound.
Qed.

Lemma pequivP_sem (X : Type) (u u' : PT X) : pequivP u u' -> semP u = semP u'.
Proof.
intros [H H'].
apply antisym; apply precP_sound; assumption.
Qed.
