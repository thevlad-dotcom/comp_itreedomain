From General Require Export StateProbReport.
From Stdlib Require Import Lra Lia.

Local Open Scope R_scope.

(* continuity into a function space, argument by argument *)
Lemma exp_cont (P : DCPO) (Z : Type) (Q : DCPO) (G : P -> Z -> Q) :
(forall z, is_continuous (fun x => G x z)) ->
@is_continuous P (EXP_DCPO Z Q) G.
Proof.
intros Hc D Hd.
assert (Hm : @is_monotonic P (EXP_Poset Z Q) G).
{ intros x y Hxy z.
  exact (continuous_implies_monotonic _ (Hc z) x y Hxy). }
assert (Hd' : is_directed (P := EXP_Poset Z Q) (fmap D G))
 by (apply (monotonic_directed (P2 := EXP_Poset Z Q)); assumption).
split; [exact Hd' | ].
rewrite is_directed_lub by exact Hd'.
extensionality z.
destruct (Hc z D Hd) as [_ Heq].
rewrite Heq.
f_equal.
unfold proj.
rewrite <- fmap_comp.
reflexivity.
Qed.

Section Loops.

Variable S : Type.

Lemma choice_cont (P : DCPO) (X : Type) (p : Bounded 0 1) (u v : P -> T S X) :
is_continuous u -> is_continuous v ->
is_continuous (fun x => choice p (u x) (v x)).
Proof.
intros Hu Hv.
assert (H1 : @is_continuous (EXP_DCPO bool (T S X)) (T S X)
  (fun k : bool -> T S X => do b <- pflip p; k b))
 by apply (bind_continuous_snd (itree_monad (E S))).
assert (H2 : @is_continuous P (EXP_DCPO bool (T S X))
  (fun x (b : bool) => if b then u x else v x))
 by (apply if_continuous; assumption).
exact (comp_is_continuous _ _ H1 H2).
Qed.

(* the least fixpoint is above its approximations *)
Lemma iterate_le_ffix (X : Type) (f : T S X -> T S X) (n : nat) :
is_monotonic f -> ord (iterate n bot f) (ffix f).
Proof.
intro Hm.
apply (lub_is_lub _ (iterate_directed f Hm)).
now exists n.
Qed.

Lemma prec_ffix (X : Type) (f : T S X -> T S X) (m : T S X) :
is_monotonic f -> (forall n, prec (iterate n bot f) m) -> prec (ffix f) m.
Proof.
intros Hm H.
apply prec_lub; [apply (iterate_directed f Hm) | ].
intros d [n ->].
apply H.
Qed.

(* x +_r bot is below x +_w bot when r <= w *)
Lemma weight_mono (X : Type) (r w : Bounded 0 1) (x : T S X) :
r <= w -> prec (choice r x bot) (choice w x bot).
Proof.
intro Hrw.
assert (Hr := bounded_prop r).
assert (Hw := bounded_prop w).
destruct (Req_EM_T r w) as [Heq | Hne].
{ apply prec_eq, choice_val, Heq. }
destruct (Req_EM_T w 1) as [Hw1 | Hw1].
{ eapply prec_trans; [ | apply pequiv_prec, pequiv_sym, B1, Hw1].
  eapply prec_trans; [apply choice_prec; [apply prec_refl | apply prec_bot] | ].
  apply pequiv_prec, B2. }
(* 0 <= r < w < 1: x +_r bot is (x +_w bot) +_(r/w) bot *)
assert (Hw0 : 0 < w) by lra.
assert (Ht : 0 <= r / w <= 1) by (apply div_bounds; lra).
set (t := {| bounded_val := _; bounded_prop := Ht |} : Bounded 0 1).
assert (Hrw' : r < w) by lra.
assert (Hiw : 0 < / w) by (apply Rinv_0_lt_compat; lra).
assert (Hww : w * / w = 1) by (field; lra).
assert (Hq : 0 <= (r / w - r) / (1 - r) <= 1)
 by (apply div_bounds; [unfold Rdiv; nra | unfold Rdiv; nra | lra]).
set (q0 := {| bounded_val := _; bounded_prop := Hq |} : Bounded 0 1).
eapply prec_trans.
{ apply pequiv_prec.
  eapply pequiv_trans; [ | apply pequiv_sym].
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
  apply choice_pequiv; [apply pequiv_refl | ].
  apply pequiv_sym, B2. }
eapply prec_trans; [apply choice_prec; [apply prec_refl | apply prec_bot] | ].
apply pequiv_prec, B2.
Qed.

(* put through get, put and choice *)

Lemma put_get_bind (X : Type) (s : S) (K : S -> T S X) :
pequiv (pput s;; (do t <- pget; K t)) (pput s;; K s).
Proof.
apply pequiv_trans with (m2 := do t <- (pput s;; pget); K t).
{ apply pequiv_eq.
  symmetry.
  apply (bind_assoc (itree_monad (E S))). }
apply pequiv_trans with (m2 := do t <- (pput s;; ret _ s); K t).
{ apply pequiv_bind; [ | intro; apply pequiv_refl].
  apply ax_pequiv, ax_S2. }
apply pequiv_eq.
rewrite (bind_assoc (itree_monad (E S))).
f_equal.
extensionality u.
apply (ret_left (itree_monad (E S))).
Qed.

Lemma put_put_bind (X : Type) (s t : S) (m : T S X) :
pequiv (pput s;; (pput t;; m)) (pput t;; m).
Proof.
apply pequiv_trans with (m2 := (pput s;; pput t);; m).
{ apply pequiv_eq.
  symmetry.
  apply (bind_assoc (itree_monad (E S))). }
apply pequiv_bind; [ | intro; apply pequiv_refl].
apply ax_pequiv, ax_S1.
Qed.

Lemma put_choice (X : Type) (s : S) (p : Bounded 0 1) (x y : T S X) :
pequiv (pput s;; choice p x y) (choice p (pput s;; x) (pput s;; y)).
Proof.
unfold choice at 1.
set (g := fun b : bool => if b then x else y).
apply pequiv_trans with (m2 := do b <- (pput s;; pflip p); g b).
{ apply pequiv_eq.
  symmetry.
  apply (bind_assoc (itree_monad (E S))). }
apply pequiv_trans with (m2 := do b <- (do b <- pflip p; pput s;; ret _ b); g b).
{ apply pequiv_bind; [ | intro; apply pequiv_refl].
  apply pequiv_sym, ax_pequiv, ax_C2. }
apply pequiv_eq.
rewrite (bind_assoc (itree_monad (E S))).
unfold choice.
f_equal.
extensionality b.
rewrite (bind_assoc (itree_monad (E S))).
transitivity (pput s;; g b).
- f_equal.
  extensionality z.
  apply (ret_left (itree_monad (E S))).
- now destruct b.
Qed.

Lemma choice_bind (X Y : Type) (p : Bounded 0 1) (x y : T S Y) (f : Y -> T S X) :
do z <- choice p x y; f z = choice p (do z <- x; f z) (do z <- y; f z).
Proof.
unfold choice.
rewrite (bind_assoc (itree_monad (E S))).
f_equal.
extensionality b.
now destruct b.
Qed.

(* c +_q (c +_w bot) with the weights combined *)
Lemma combine (X : Type) (q w w' : Bounded 0 1) (x : T S X) :
bounded_val w' = (1 - q) + q * w ->
pequiv (choice q (choice w x bot) x) (choice w' x bot).
Proof.
intro Hw'.
assert (Hq := bounded_prop q).
assert (Hw := bounded_prop w).
destruct (Req_EM_T q 0) as [Hq0 | Hq0].
{ eapply pequiv_trans; [apply C0, Hq0 | ].
  apply pequiv_sym, B1.
  rewrite Hw', Hq0.
  ring. }
eapply pequiv_trans; [apply SC with (p' := pr_opp q); reflexivity | ].
apply I1.
- cbn [pr_opp bounded_val].
  lra.
- cbn [pr_opp bounded_val].
  rewrite Hw'.
  ring.
Qed.

(* T1: von Neumann's trick *)

Lemma half_bounds : 0 <= 1 / 2 <= 1.
Proof.
lra.
Qed.

Definition half : Bounded 0 1 := {| bounded_val := _; bounded_prop := half_bounds |}.

Definition vNF (x : T S bool) : T S bool :=
do a <- pflip half; do b <- pflip half;
if negb (Bool.eqb a b) then ret _ a else x.

Lemma vNF_choice (x : T S bool) :
vNF x = choice half (choice half x (ret _ true)) (choice half (ret _ false) x).
Proof.
unfold vNF.
rewrite !flip_choice.
reflexivity.
Qed.

Lemma vNF_cont : is_continuous vNF.
Proof.
replace vNF with (fun x => choice half (choice half x (ret (itree_monad (E S)) true))
  (choice half (ret (itree_monad (E S)) false) x))
 by (extensionality x; symmetry; apply vNF_choice).
apply choice_cont; apply choice_cont;
 first [apply id_is_continuous | apply cst_is_continuous].
Qed.

(* the least tree with vN = vNF vN *)
Definition vN : T S bool := ffix vNF.

Lemma vN_least : is_least_fixpoint vNF vN.
Proof.
exact (Kleene vNF vNF_cont).
Qed.

Lemma vNF_mono : is_monotonic vNF.
Proof.
exact (continuous_implies_monotonic _ vNF_cont).
Qed.

Lemma vNF_prec (x y : T S bool) : prec x y -> prec (vNF x) (vNF y).
Proof.
intro H.
rewrite !vNF_choice.
apply choice_prec; apply choice_prec; (exact H || apply prec_refl).
Qed.

Lemma vNF_pequiv (x y : T S bool) : pequiv x y -> pequiv (vNF x) (vNF y).
Proof.
intros [H H'].
split; apply vNF_prec; assumption.
Qed.

(* vNF y is y +_1/2 Flip 1/2 *)
Lemma vNF_flip (y : T S bool) :
pequiv (vNF y) (choice half y (pflip half)).
Proof.
rewrite vNF_choice.
eapply pequiv_trans.
{ apply choice_pequiv; [apply pequiv_refl | ].
  apply SC with (p' := half).
  cbn [half bounded_val].
  lra. }
eapply pequiv_trans; [apply entropic | ].
apply choice_pequiv; [apply B2 | ].
apply pequiv_eq.
symmetry.
apply pflip_choice.
Qed.

Lemma vNF_fix : pequiv (vNF (pflip half)) (pflip half).
Proof.
eapply pequiv_trans; [apply vNF_flip | apply B2].
Qed.

Lemma wv_bounds (n : nat) : 0 <= 1 - (1 / 2) ^ n <= 1.
Proof.
assert (H : 0 <= (1 / 2) ^ n <= 1).
{ induction n as [ | n IH]; cbn [pow]; lra. }
lra.
Qed.

Definition wv (n : nat) : Bounded 0 1 :=
{| bounded_val := _; bounded_prop := wv_bounds n |}.

(* the approximations of vN *)
Lemma vN_iterate (n : nat) :
pequiv (iterate n bot vNF) (choice (wv n) (pflip half) bot).
Proof.
induction n as [ | n IH].
- apply pequiv_sym, C0.
  cbn [wv bounded_val pow].
  ring.
- cbn [iterate].
  eapply pequiv_trans; [apply vNF_pequiv, IH | ].
  eapply pequiv_trans; [apply vNF_flip | ].
  eapply pequiv_trans; [apply SC with (p' := half); cbn [half bounded_val]; lra | ].
  apply I1.
  + cbn [half bounded_val].
    lra.
  + cbn [wv half bounded_val pow].
    generalize ((1 / 2) ^ n).
    intro x.
    field.
Qed.

Theorem T1 : pequiv vN (pflip half).
Proof.
split.
- apply prec_ffix; [exact vNF_mono | ].
  induction n as [ | n IH].
  + apply prec_bot.
  + eapply prec_trans; [apply vNF_prec, IH | ].
    apply pequiv_prec, vNF_fix.
- apply prec_cont.
  intros r Hr.
  assert (Hr0 := bounded_prop r).
  destruct (pow_lt_1_zero (1 / 2) ltac:(rewrite Rabs_pos_eq; lra)
    (1 - r) ltac:(lra)) as [N HN].
  specialize (HN N (Nat.le_refl N)).
  rewrite Rabs_pos_eq in HN by (apply pow_le; lra).
  eapply prec_trans.
  { apply weight_mono with (w := wv N).
    cbn [wv bounded_val].
    lra. }
  eapply prec_trans; [apply pequiv_prec, pequiv_sym, vN_iterate | ].
  apply lemma1, iterate_le_ffix, vNF_mono.
Qed.

End Loops.

(* T3: stopping probability 1/(n+1) in state n *)

Section T3.

Lemma q_bounds (n : nat) : 0 <= INR n / INR (n + 1) <= 1.
Proof.
apply div_bounds.
- apply pos_INR.
- apply le_INR.
  lia.
- apply lt_0_INR.
  lia.
Qed.

Definition q (n : nat) : Bounded 0 1 :=
{| bounded_val := _; bounded_prop := q_bounds n |}.

Definition LF (x : T nat unit) : T nat unit :=
do n <- pget; do b <- pflip (q n);
if b then (pput (n + 1)%nat;; x) else ret _ tt.

Lemma LF_choice (x : T nat unit) :
LF x = do n <- pget; choice (q n) (pput (n + 1)%nat;; x) (ret _ tt).
Proof.
reflexivity.
Qed.

Lemma LF_cont : is_continuous LF.
Proof.
replace LF with (fun x => do n <- pget;
  choice (q n) (pput (n + 1)%nat;; x) (ret (itree_monad (E nat)) tt))
 by (extensionality x; symmetry; apply LF_choice).
assert (H1 : @is_continuous (EXP_DCPO nat (T nat unit)) (T nat unit)
  (fun k : nat -> T nat unit => do n <- pget; k n))
 by apply (bind_continuous_snd (itree_monad (E nat))).
assert (H2 : @is_continuous (T nat unit) (EXP_DCPO nat (T nat unit))
  (fun x n => choice (q n) (pput (n + 1)%nat;; x)
                (ret (itree_monad (E nat)) tt))).
{ apply exp_cont.
  intro n.
  apply choice_cont.
  - apply (seq_continuous_snd (itree_monad (E nat))).
  - apply cst_is_continuous. }
exact (comp_is_continuous _ _ H1 H2).
Qed.

(* the least tree with L = LF L *)
Definition L : T nat unit := ffix LF.

Lemma L_least : is_least_fixpoint LF L.
Proof.
exact (Kleene LF LF_cont).
Qed.

Lemma LF_mono : is_monotonic LF.
Proof.
exact (continuous_implies_monotonic _ LF_cont).
Qed.

(* one unfolding of L, after put n and before put 0 *)
Lemma LF_step (n : nat) (y : T nat unit) :
pequiv (pput n;; (LF y;; pput 0%nat))
       (choice (q n) (pput (n + 1)%nat;; (y;; pput 0%nat)) (pput 0%nat)).
Proof.
rewrite LF_choice.
rewrite (bind_assoc (itree_monad (E nat))).
eapply pequiv_trans; [apply put_get_bind | ].
cbn beta.
rewrite choice_bind.
eapply pequiv_trans; [apply put_choice | ].
apply choice_pequiv.
- rewrite (bind_assoc (itree_monad (E nat))).
  apply put_put_bind.
- rewrite (ret_left (itree_monad (E nat))).
  apply ax_pequiv, ax_S1.
Qed.

Lemma wl_bounds (j n : nat) : 0 <= INR j / INR (n + j) <= 1.
Proof.
destruct j as [ | j].
- cbn [INR].
  unfold Rdiv.
  rewrite Rmult_0_l.
  lra.
- apply div_bounds.
  + apply pos_INR.
  + apply le_INR.
    lia.
  + apply lt_0_INR.
    lia.
Qed.

Definition wl (j n : nat) : Bounded 0 1 :=
{| bounded_val := _; bounded_prop := wl_bounds j n |}.

(* the approximations of L, after put n and before put 0 *)
Lemma L_iterate (j n : nat) :
pequiv (pput n;; (iterate j bot LF;; pput 0%nat))
       (choice (wl j n) (pput 0%nat) bot).
Proof.
revert n.
induction j as [ | j IH]; intro n.
- cbn [iterate].
  rewrite (bind_strict (itree_monad (E nat))).
  eapply pequiv_trans; [apply ax_pequiv, ax_S5 | ].
  apply pequiv_sym, C0.
  cbn [wl bounded_val INR].
  unfold Rdiv.
  ring.
- cbn [iterate].
  eapply pequiv_trans; [apply LF_step | ].
  eapply pequiv_trans.
  { apply choice_pequiv; [apply IH | apply pequiv_refl]. }
  apply combine.
  cbn [wl q bounded_val].
  rewrite !plus_INR, S_INR.
  cbn [INR].
  assert (Hn := pos_INR n).
  assert (Hj := pos_INR j).
  field.
  split; lra.
Qed.

Theorem T3 : pequiv (L;; pput 0%nat) (pput 0%nat).
Proof.
assert (Hd := iterate_directed LF LF_mono).
split.
- unfold L, ffix.
  destruct (bind_continuous_fst (itree_monad (E nat)) unit
    (fun _ : unit => pput 0%nat) Hd) as [Hd' Heq].
  eapply prec_trans; [apply prec_eq; exact Heq | ].
  apply prec_lub; [exact Hd' | ].
  intros d (m & [j ->] & ->).
  apply lemma2_prec.
  intro n.
  eapply prec_trans; [apply pequiv_prec, L_iterate | ].
  eapply prec_trans; [apply choice_prec; [apply prec_refl | apply prec_bot] | ].
  eapply prec_trans; [apply pequiv_prec, B2 | ].
  apply pequiv_prec, pequiv_sym, ax_pequiv, ax_S1.
- apply lemma2_prec.
  intro n.
  eapply prec_trans; [apply pequiv_prec, ax_pequiv, ax_S1 | ].
  apply prec_cont.
  intros r Hr.
  assert (Hr0 := bounded_prop r).
  destruct (INR_unbounded (INR n * r / (1 - r))) as [j Hj].
  assert (Hn := pos_INR n).
  assert (Hjpos : 0 < INR j).
  { apply Rle_lt_trans with (r2 := INR n * r / (1 - r)); [ | lra].
    unfold Rdiv.
    apply Rmult_le_pos; [nra | ].
    left.
    apply Rinv_0_lt_compat.
    lra. }
  eapply prec_trans.
  { apply weight_mono with (w := wl j n).
    cbn [wl bounded_val].
    rewrite plus_INR.
    apply Rmult_le_reg_r with (r := INR n + INR j); [lra | ].
    field_simplify; [ | lra].
    apply Rmult_lt_compat_r with (r := 1 - r) in Hj; [ | lra].
    field_simplify in Hj; [ | lra].
    lra. }
  eapply prec_trans; [apply pequiv_prec, pequiv_sym, L_iterate | ].
  apply prec_bind; [apply prec_refl | intros _].
  apply prec_bind; [ | intros _; apply prec_refl].
  apply lemma1, iterate_le_ffix, LF_mono.
Qed.

End T3.
