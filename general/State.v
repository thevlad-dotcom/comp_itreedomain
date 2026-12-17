From Stdlib Require Import FunctionalExtensionality.
From StateT Require Export Left.
From General Require Export MainTheorem Soundness.

Local Close Scope nat_scope.

(* State over any effect E2 *)
Section State.

Variable S : Type.

(* the axioms of State: (S1)-(S5) of [N] *)
Definition AxS (a : axiom (stateT_effect S)) : Prop :=
(exists s t : S, equation unit (fbind (fput s) (fun _ => fput t)) (fput t) a) \/
(exists s : S, equation S (fbind (fput s) (fun _ => fget))
  (fbind (fput s) (fun _ => fret s)) a) \/
equation unit (fbind fget (fun s => fput s)) (fret tt) a \/
equation (S * S) (fbind fget (fun s => fbind fget (fun t => fret (s, t))))
  (fbind fget (fun s => fret (s, s))) a \/
(exists s : S, equation Empty_set (fbind (fput s) (fun _ => fbot)) fbot a).

(* the leaves of the normal form: put t; ret x *)
Definition ell [X : Type] (a : X * S) : itree (stateT_effect S) X :=
fbind (fput (snd a)) (fun _ => fret (fst a)).

(* the normal form: get on top, E2 in the middle, put t; ret x at the leaves *)
Definition nf_state : normal_form (stateT_effect S) := {|
  nf_C := S;
  nf_p := fget;
  nf_L := fun X => (X * S)%type;
  nf_ell := fun X a => ell a
|}.

Variable F2 : Type -> Type.

Variable Ax2 : axiom F2 -> Prop.

(* the injections, as binds *)

Lemma inj1_bind (X Y : Type) (m : itree (stateT_effect S) Y)
  (f : Y -> itree (stateT_effect S) X) :
inj1 _ F2 X (fbind m f) = fbind (inj1 _ F2 Y m) (fun y => inj1 _ F2 X (f y)).
Proof.
apply itree_in_left_fbind.
Qed.

Lemma inj1_ret (X : Type) (x : X) : inj1 (stateT_effect S) F2 X (fret x) = fret x.
Proof.
apply itree_in_left_fret.
Qed.

Lemma inj1_bot (X : Type) : inj1 (stateT_effect S) F2 X fbot = fbot.
Proof.
apply itree_in_left_fbot.
Qed.

Lemma inj2_bind (X Y : Type) (m : itree F2 Y) (f : Y -> itree F2 X) :
inj2 (stateT_effect S) F2 X (fbind m f) =
fbind (inj2 (stateT_effect S) F2 Y m) (fun y => inj2 (stateT_effect S) F2 X (f y)).
Proof.
apply itree_in_right_fbind.
Qed.

Lemma inj2_ret (X : Type) (x : X) : inj2 (stateT_effect S) F2 X (fret x) = fret x.
Proof.
apply itree_in_right_fret.
Qed.

Lemma inj2_bot (X : Type) : inj2 (stateT_effect S) F2 X fbot = fbot.
Proof.
apply itree_in_right_fbot.
Qed.

Lemma impure_inl (X Y : Type) (fy : stateT_effect S Y)
  (k : Y -> itree (stateT_effect S + F2) X) :
impure (inl fy) k = fbind (inj1 _ F2 Y (trigger fy)) k.
Proof.
rewrite impure_trigger.
f_equal.
unfold inj1, trigger.
rewrite itree_in_left_impure.
f_equal.
extensionality y.
symmetry.
apply itree_in_left_fret.
Qed.

Lemma impure_inr (X Y : Type) (fy : F2 Y) (k : Y -> itree (stateT_effect S + F2) X) :
impure (inr fy) k = fbind (inj2 (stateT_effect S) F2 Y (trigger fy)) k.
Proof.
rewrite impure_trigger.
f_equal.
unfold inj2, trigger.
rewrite itree_in_right_impure.
f_equal.
extensionality y.
symmetry.
apply itree_in_right_fret.
Qed.

(* the instances of the axioms of State and of the commuting equations *)

Lemma eq1 (V : Type) (l r : itree (stateT_effect S) V) (X : Type)
  (sigma : V -> itree (stateT_effect S + F2) X) :
(forall a, equation V l r a -> AxS a) ->
gequiv (comb_inst AxS Ax2 (commuting (stateT_effect S) F2))
  (fbind (inj1 _ F2 V l) sigma) (fbind (inj1 _ F2 V r) sigma).
Proof.
apply equation_gequiv_inj.
intros Y c Hc.
left; exact Hc.
Qed.

Arguments eq1 V l r [X] sigma _.

Lemma eq12 (V : Type) (l r : itree (stateT_effect S + F2) V) (X : Type)
  (sigma : V -> itree (stateT_effect S + F2) X) :
(forall a, equation V l r a -> commuting (stateT_effect S) F2 a) ->
gequiv (comb_inst AxS Ax2 (commuting (stateT_effect S) F2))
  (fbind l sigma) (fbind r sigma).
Proof.
apply (equation_gequiv_inj (fun Y m => m)).
intros Y c Hc.
right; right; exact Hc.
Qed.

Arguments eq12 V l r [X] sigma _.

(* running a tree from a state: get and put are answered, E2 is kept *)

Definition run_mmor :
MONAD_MORPHISM (itree_monad (stateT_effect S + F2)) (stateT_monad S (itree_monad F2)) :=
itree_from_coproduct_mmor (denote_stateT_mmor S (itree_monad F2))
  (stateT_lift_mmor S (itree_monad F2)).

Definition run [X : Type] (m : itree (stateT_effect S + F2) X) (s : S) :
itree F2 (X * S) :=
run_mmor X m s.

Lemma run_ret (X : Type) (x : X) (s : S) : run (fret x) s = fret (x, s).
Proof.
exact (f_equal (fun f => f s) (mmor_ret run_mmor x)).
Qed.

Lemma run_bot (X : Type) (s : S) : run (fbot : itree _ X) s = fbot.
Proof.
exact (f_equal (fun f => f s) (mmor_strict run_mmor X)).
Qed.

Lemma run_bind (X Y : Type) (m : itree (stateT_effect S + F2) Y)
  (f : Y -> itree (stateT_effect S + F2) X) (s : S) :
run (fbind m f) s = fbind (run m s) (fun ys => run (f (fst ys)) (snd ys)).
Proof.
exact (f_equal (fun g => g s) (mmor_bind run_mmor X m f)).
Qed.

Lemma run_inj1 (X : Type) (m : itree (stateT_effect S) X) (s : S) :
run (inj1 _ F2 X m) s = denote_stateT (itree_monad F2) m s.
Proof.
unfold run, inj1.
exact (f_equal (fun g => g s)
  (itree_in_left_law (denote_stateT_mmor S (itree_monad F2))
    (stateT_lift_mmor S (itree_monad F2)) X m)).
Qed.

Lemma run_inj2 (X : Type) (m : itree F2 X) (s : S) :
run (inj2 (stateT_effect S) F2 X m) s = fbind m (fun x => fret (x, s)).
Proof.
unfold run, inj2.
exact (f_equal (fun g => g s)
  (itree_in_right_law (denote_stateT_mmor S (itree_monad F2))
    (stateT_lift_mmor S (itree_monad F2)) X m)).
Qed.

Lemma run_get (X : Type) (k : S -> itree (stateT_effect S + F2) X) (s : S) :
run (fbind (inj1 _ F2 S fget) k) s = run (k s) s.
Proof.
rewrite run_bind, run_inj1, denote_fget.
exact (fbind_fret_left (s, s) (fun ys => run (k (fst ys)) (snd ys))).
Qed.

Lemma run_put (X : Type) (k : unit -> itree (stateT_effect S + F2) X) (t s : S) :
run (fbind (inj1 _ F2 unit (fput t)) k) s = run (k tt) t.
Proof.
rewrite run_bind, run_inj1, denote_fput.
exact (fbind_fret_left (tt, t) (fun ys => run (k (fst ys)) (snd ys))).
Qed.

Lemma run_op (X B : Type) (o : F2 B) (k : B -> itree (stateT_effect S + F2) X)
  (s : S) :
run (fbind (inj2 (stateT_effect S) F2 B (trigger o)) k) s =
fbind (trigger o) (fun b => run (k b) s).
Proof.
rewrite run_bind, run_inj2, fbind_assoc.
f_equal.
extensionality b.
rewrite fbind_fret_left.
reflexivity.
Qed.

(* the middle and the leaves of the normal form, from a state *)
Definition mid [X : Type] (s : S) (m : itree (stateT_effect S + F2) X) :
itree (stateT_effect S + F2) X :=
fbind (inj2 (stateT_effect S) F2 _ (run m s)) (fun a => inj1 _ F2 X (ell a)).

Ltac norm_in H :=
repeat progress (rewrite ?inj1_bind, ?inj2_bind, ?inj1_ret, ?inj2_ret, ?inj1_bot,
  ?inj2_bot, ?fbind_assoc, ?fbind_fret_left, ?fbind_fbot in H; cbn beta in H).

(* Lemma 2 of [N] *)
Lemma lemma2 (X : Type) (m : itree (stateT_effect S + F2) X) :
gequiv (comb_inst AxS Ax2 (commuting (stateT_effect S) F2)) m
  (fbind (inj1 _ F2 S fget) (fun s => fbind (inj1 _ F2 unit (fput s)) (fun _ => m))).
Proof.
assert (H := eq1 unit (fbind fget (fun s => fput s)) (fret tt) (fun _ => m)
  (fun a Ha => or_intror (or_intror (or_introl Ha)))).
norm_in H.
apply gequiv_sym.
exact H.
Qed.

(* Lemma 3 of [N], for trees of finite depth *)
Lemma lemma3 (n : nat) (X : Type) (m : itree (stateT_effect S + F2) X) :
depth_le n m -> forall s,
gequiv (comb_inst AxS Ax2 (commuting (stateT_effect S) F2))
  (fbind (inj1 _ F2 unit (fput s)) (fun _ => m)) (mid s m).
Proof.
revert m.
induction n as [ | n IH]; intros m Hd s.
- destruct Hd as [-> | [x ->]].
  + (* bot *)
    unfold mid.
    rewrite run_bot, inj2_bot, fbind_fbot.
    assert (H := eq1 Empty_set (fbind (fput s) (fun _ => fbot)) fbot
      (fun v : Empty_set => match v with end : itree _ X)
      (fun a Ha => or_intror (or_intror (or_intror (or_intror (ex_intro _ s Ha)))))).
    norm_in H.
    exact H.
  + (* ret x *)
    unfold mid, ell.
    rewrite run_ret, inj2_ret, fbind_fret_left.
    cbn [fst snd].
    rewrite inj1_bind.
    apply gequiv_eq.
    f_equal.
    extensionality u.
    symmetry.
    apply inj1_ret.
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]].
  + (* bot *)
    unfold mid.
    rewrite run_bot, inj2_bot, fbind_fbot.
    assert (H := eq1 Empty_set (fbind (fput s) (fun _ => fbot)) fbot
      (fun v : Empty_set => match v with end : itree _ X)
      (fun a Ha => or_intror (or_intror (or_intror (or_intror (ex_intro _ s Ha)))))).
    norm_in H.
    exact H.
  + (* ret x *)
    unfold mid, ell.
    rewrite run_ret, inj2_ret, fbind_fret_left.
    cbn [fst snd].
    rewrite inj1_bind.
    apply gequiv_eq.
    f_equal.
    extensionality u.
    symmetry.
    apply inj1_ret.
  + destruct fy as [f1 | o].
    * destruct f1 as [ | t].
      -- (* get *)
         rewrite impure_inl.
         change (trigger (Get S)) with (@fget S).
         unfold mid.
         rewrite run_get.
         eapply gequiv_trans; [ | exact (IH (k s) (Hk s) s)].
         assert (H := eq1 S (fbind (fput s) (fun _ => fget))
           (fbind (fput s) (fun _ => fret s)) k
           (fun a Ha => or_intror (or_introl (ex_intro _ s Ha)))).
         norm_in H.
         exact H.
      -- (* put t *)
         rewrite impure_inl.
         change (trigger (Put t)) with (fput t).
         unfold mid.
         rewrite run_put.
         eapply gequiv_trans; [ | exact (IH (k tt) (Hk tt) t)].
         assert (H := eq1 unit (fbind (fput s) (fun _ => fput t)) (fput t) k
           (fun a Ha => or_introl (ex_intro _ s (ex_intro _ t Ha)))).
         norm_in H.
         eapply gequiv_trans; [exact H | ].
         apply gequiv_eq.
         f_equal.
         extensionality u.
         now destruct u.
    * (* an operation of E2 *)
      rewrite impure_inr.
      unfold mid.
      rewrite run_op, inj2_bind, fbind_assoc.
      cbn beta.
      eapply gequiv_trans;
       [ | apply gequiv_bind; [apply gequiv_refl | intro b; exact (IH (k b) (Hk b) s)]].
      assert (H := eq12 (unit * Y)
        (fbind (inj1 _ F2 unit (trigger (Put s))) (fun x =>
          fbind (inj2 (stateT_effect S) F2 Y (trigger o)) (fun y => fret (x, y))))
        (fbind (inj2 (stateT_effect S) F2 Y (trigger o)) (fun y =>
          fbind (inj1 _ F2 unit (trigger (Put s))) (fun x => fret (x, y))))
        (fun xy => k (snd xy))
        (fun a Ha => ltac:(exists unit, Y, (Put s), o; exact Ha))).
      replace (fbind (fbind (inj1 _ F2 unit (trigger (Put s))) (fun x =>
          fbind (inj2 (stateT_effect S) F2 Y (trigger o)) (fun y => fret (x, y))))
          (fun xy => k (snd xy)))
       with (fbind (inj1 _ F2 unit (fput s)) (fun _ =>
          fbind (inj2 (stateT_effect S) F2 Y (trigger o)) k)) in H.
      2: { symmetry.
           rewrite fbind_assoc.
           f_equal.
           extensionality x.
           rewrite fbind_assoc.
           f_equal.
           extensionality y.
           rewrite fbind_fret_left.
           reflexivity. }
      replace (fbind (fbind (inj2 (stateT_effect S) F2 Y (trigger o)) (fun y =>
          fbind (inj1 _ F2 unit (trigger (Put s))) (fun x => fret (x, y))))
          (fun xy => k (snd xy)))
       with (fbind (inj2 (stateT_effect S) F2 Y (trigger o)) (fun y =>
          fbind (inj1 _ F2 unit (fput s)) (fun _ => k y))) in H.
      2: { symmetry.
           rewrite fbind_assoc.
           f_equal.
           extensionality y.
           rewrite fbind_assoc.
           f_equal.
           extensionality x.
           rewrite fbind_fret_left.
           reflexivity. }
      exact H.
Qed.

(* mid s is continuous *)
Lemma mid_cont (X : Type) (s : S) :
is_continuous (fun m : itree (stateT_effect S + F2) X => mid s m).
Proof.
unfold mid, run, inj2.
exact (comp_is_continuous _ _
  (@bind_continuous_fst (itree_monad (stateT_effect S + F2)) (X * S) X
    (fun a => inj1 _ F2 X (ell a)))
  (comp_is_continuous _ _
    (itree_in_right_is_continuous (stateT_effect S) F2 (X * S))
    (comp_is_continuous _ _ (apply_exp_cont (B := itree_monad F2 (X * S)%type) s)
      (mmor_continuous run_mmor X)))).
Qed.

Lemma mid_mono (X : Type) (s : S) (m m' : itree (stateT_effect S + F2) X) :
ord m m' -> ord (mid s m) (mid s m').
Proof.
intro H.
exact (continuous_implies_monotonic _ (mid_cont X s) _ _ H).
Qed.

Lemma put_mono (X : Type) (s : S) (m m' : itree (stateT_effect S + F2) X) :
ord m m' ->
ord (fbind (inj1 _ F2 unit (fput s)) (fun _ => m))
    (fbind (inj1 _ F2 unit (fput s)) (fun _ => m')).
Proof.
intro H.
apply (bind_mono (itree_monad (stateT_effect S + F2))); [apply refl | ].
intros _.
exact H.
Qed.

Lemma nf_mono (X : Type) (m m' : itree (stateT_effect S + F2) X) :
ord m m' ->
ord (fbind (inj1 _ F2 S fget) (fun s => mid s m))
    (fbind (inj1 _ F2 S fget) (fun s => mid s m')).
Proof.
intro H.
apply (bind_mono (itree_monad (stateT_effect S + F2))); [apply refl | ].
intro s.
apply mid_mono, H.
Qed.

(* (B) for trees of finite depth *)
Lemma B_finite (n : nat) (X : Type) (m : itree (stateT_effect S + F2) X) :
depth_le n m ->
gequiv (comb_inst AxS Ax2 (commuting (stateT_effect S) F2)) m
  (fbind (inj1 _ F2 S fget) (fun s => mid s m)).
Proof.
intro Hd.
eapply gequiv_trans; [apply lemma2 | ].
apply gequiv_bind; [apply gequiv_refl | ].
intro s.
apply (lemma3 n), Hd.
Qed.

(* (B) for all trees, by (Lub) and Lemma 1 of [N] *)
Lemma B_all (X : Type) (m : itree (stateT_effect S + F2) X) :
gequiv (comb_inst AxS Ax2 (commuting (stateT_effect S) F2)) m
  (fbind (inj1 _ F2 S fget) (fun s => mid s m)).
Proof.
split.
- eapply gp_trans; [apply gp_eq, (trunc_lub m) | ].
  apply gp_lub; [apply truncs_directed | ].
  intros d [n ->].
  eapply gp_trans; [apply gequiv_prec, (B_finite n), trunc_depth | ].
  apply le_prec, nf_mono, trunc_le.
- eapply gp_trans; [ | apply gequiv_prec, gequiv_sym, lemma2].
  apply gp_bind; [apply gp_refl | ].
  intro s.
  apply gp_trans with (m2 := mid s (lub (truncs m))).
  { apply gp_eq.
    f_equal.
    apply trunc_lub. }
  destruct (mid_cont X s (truncs_directed m)) as [Hd Heq].
  rewrite Heq.
  apply gp_lub; [exact Hd | ].
  intros d Hmd.
  apply inv_member_fmap in Hmd.
  destruct Hmd as [d0 [-> [n ->]]].
  eapply gp_trans; [apply gequiv_prec, gequiv_sym, (lemma3 n), trunc_depth | ].
  apply le_prec, put_mono, trunc_le.
Qed.

Theorem state_B : hyp_B AxS Ax2 (commuting (stateT_effect S) F2) nf_state.
Proof.
intros X m.
exists (fun s => run m s).
exact (B_all X m).
Qed.

(* the model: State over the model M2 of E2 *)

Variable M2 : MONAD.

Variable den2 : MONAD_MORPHISM (itree_monad F2) M2.

Definition den_state :
MONAD_MORPHISM (itree_monad (stateT_effect S + F2)) (stateT_monad S M2) :=
itree_from_coproduct_mmor (denote_stateT_mmor S M2)
  (mmor_comp (stateT_lift_mmor S M2) den2).

Lemma den_inj1 (X : Type) (m : itree (stateT_effect S) X) :
den_state X (inj1 _ F2 X m) = denote_stateT M2 m.
Proof.
exact (itree_in_left_law (denote_stateT_mmor S M2)
  (mmor_comp (stateT_lift_mmor S M2) den2) X m).
Qed.

Lemma den_inj2 (X : Type) (m : itree F2 X) :
den_state X (inj2 (stateT_effect S) F2 X m) = stateT_lift (den2 X m).
Proof.
exact (itree_in_right_law (denote_stateT_mmor S M2)
  (mmor_comp (stateT_lift_mmor S M2) den2) X m).
Qed.

Lemma st_bind_at (X Y : Type) (m : stateT_monad S M2 Y)
  (f : Y -> stateT_monad S M2 X) (s : S) :
(do y <- m; f y) s = do ys <- m s; f (fst ys) (snd ys).
Proof.
reflexivity.
Qed.

Lemma st_lift_bind_at (Y V : Type) (m : M2 V) (g : V -> stateT_monad S M2 Y) (s : S) :
(do v <- stateT_lift m; g v) s = do v <- m; g v s.
Proof.
rewrite st_bind_at.
unfold stateT_lift.
rewrite bind_assoc.
f_equal.
extensionality v.
rewrite ret_left.
reflexivity.
Qed.

(* (C): the denotation of a normal form, at s, is that of its middle at s *)
Lemma den_N (X : Type) (u : S -> itree F2 (X * S)) :
den_state X (nf_N F2 nf_state u) = fun s => den2 _ (u s).
Proof.
extensionality s.
unfold nf_N.
cbn [nf_p nf_ell nf_state].
rewrite (den_bind den_state), den_inj1, denote_fget, st_bind_at.
change (@get S M2 s) with (ret M2 (s, s)).
rewrite ret_left.
cbn [fst snd].
rewrite (den_bind den_state), den_inj2, st_lift_bind_at.
transitivity (do v <- den2 _ (u s); ret M2 v); [ | apply ret_right].
f_equal.
extensionality v.
rewrite den_inj1.
unfold ell.
rewrite denote_stateT_fbind, denote_fput, st_bind_at.
change (put (snd v) s) with (ret M2 (tt, snd v)).
rewrite ret_left.
cbn [fst snd].
rewrite denote_stateT_fret.
destruct v.
reflexivity.
Qed.

Theorem state_C : hyp_C den2 den_state nf_state.
Proof.
intros X u u' H s.
rewrite !den_N in H.
exact (H s).
Qed.

(* (S) *)

Lemma AxS_sound (a : axiom (stateT_effect S)) :
AxS a -> axiom_sound (denote_stateT_mmor S M2) a.
Proof.
intros [(s & t & H) | [(s & H) | [H | [H | (s & H)]]]];
 eapply equation_sound; try exact H;
 change (mmor (denote_stateT_mmor S M2) ?V ?u) with (denote_stateT M2 u).
- (* S1 *)
  rewrite denote_stateT_fbind, !denote_fput.
  apply put_put.
- (* S2 *)
  rewrite !denote_stateT_fbind, denote_fput, denote_fget, denote_stateT_fret.
  apply put_get.
- (* S3 *)
  rewrite denote_stateT_fbind, denote_fget, denote_stateT_fret.
  etransitivity; [ | apply get_put].
  f_equal.
  extensionality x.
  apply denote_fput.
- (* S4 *)
  transitivity (do x <- @get S M2; do y <- @get S M2;
                ret (stateT_monad S M2) (x, y)).
  { rewrite denote_stateT_fbind, denote_fget.
    f_equal.
    extensionality x.
    rewrite denote_stateT_fbind, denote_fget.
    f_equal.
    extensionality y.
    apply denote_stateT_fret. }
  rewrite get_get.
  symmetry.
  rewrite denote_stateT_fbind, denote_fget.
  f_equal.
  extensionality x.
  apply denote_stateT_fret.
- (* S5 *)
  rewrite denote_stateT_fbind, denote_fput.
  assert (Hb : denote_stateT M2 (fbot : itree (stateT_effect S) Empty_set) = bot)
   by exact (mmor_strict (denote_stateT_mmor S M2) Empty_set).
  rewrite Hb.
  extensionality s'.
  rewrite st_bind_at.
  change (put s s') with (ret M2 (tt, s)).
  rewrite ret_left.
  reflexivity.
Qed.

(* the axioms of E2, sound in M2 for every substitution, stay sound after lifting *)
Lemma lift_axiom_sound (a : axiom F2) :
axiom_sound den2 a -> axiom_sound (mmor_comp (stateT_lift_mmor S M2) den2) a.
Proof.
intros H Y g Hp s.
change (mmor (mmor_comp (stateT_lift_mmor S M2) den2) ?V ?u)
 with (@stateT_lift S M2 V (den2 V u)) in *.
rewrite !st_lift_bind_at.
apply (H _ (fun v => g v s)).
intro j.
specialize (Hp j s).
rewrite !st_lift_bind_at in Hp.
exact Hp.
Qed.

(* the commuting equations are sound *)
Lemma comm_sound (a : axiom (stateT_effect S + F2)) :
commuting (stateT_effect S) F2 a -> axiom_sound den_state a.
Proof.
intros (A & B & o1 & o2 & H).
eapply equation_sound; [ | exact H].
assert (Hd1 : exists h : S -> A * S,
  den_state A (inj1 _ F2 A (trigger o1)) = fun s => ret M2 (h s)).
{ destruct o1 as [ | t].
  - exists (fun s => (s, s)).
    rewrite den_inj1.
    change (trigger (Get S)) with (@fget S).
    rewrite denote_fget.
    reflexivity.
  - exists (fun _ => (tt, t)).
    rewrite den_inj1.
    change (trigger (Put t)) with (fput t).
    rewrite denote_fput.
    reflexivity. }
destruct Hd1 as [h Hh].
set (m2 := den2 B (trigger o2)).
set (d1 := (fun s => ret M2 (h s)) : stateT_monad S M2 A).
transitivity (do x <- d1; do y <- stateT_lift m2; ret (stateT_monad S M2) (x, y)).
{ rewrite (den_bind den_state), Hh.
  f_equal.
  extensionality x.
  rewrite (den_bind den_state), den_inj2.
  f_equal.
  extensionality y.
  apply (mmor_ret den_state). }
transitivity (do y <- stateT_lift m2; do x <- d1; ret (stateT_monad S M2) (x, y)).
2: { symmetry.
     rewrite (den_bind den_state), den_inj2.
     f_equal.
     extensionality y.
     rewrite (den_bind den_state), Hh.
     f_equal.
     extensionality x.
     apply (mmor_ret den_state). }
extensionality s.
rewrite st_bind_at.
change (d1 s) with (ret M2 (h s)).
rewrite ret_left, !st_lift_bind_at.
f_equal.
extensionality y.
rewrite st_bind_at.
change (d1 s) with (ret M2 (h s)).
rewrite ret_left.
reflexivity.
Qed.

Theorem state_S :
(forall a, Ax2 a -> axiom_sound den2 a) ->
hyp_S AxS Ax2 (commuting (stateT_effect S) F2) den_state.
Proof.
intros H2 X m m'.
apply (gprec_sound den_state).
intros Y c [Hc | [Hc | Hc]].
- exact (instances_sound_inj den_state (denote_stateT_mmor S M2) (inj1 _ F2)
    den_inj1 AxS AxS_sound Y c Hc).
- exact (instances_sound_inj den_state (mmor_comp (stateT_lift_mmor S M2) den2)
    (inj2 _ F2) den_inj2 Ax2 (fun a Ha => lift_axiom_sound (H2 a Ha)) Y c Hc).
- exact (instances_sound den_state _ comm_sound Y c Hc).
Qed.

(* State over E2 is complete when E2 is complete and its axioms are sound *)
Theorem state_complete :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
completeness AxS Ax2 (commuting (stateT_effect S) F2) den_state.
Proof.
intros HA H2.
exact (@main_theorem _ _ AxS Ax2 (commuting (stateT_effect S) F2) _ den2 _ den_state
  (state_S H2) HA nf_state state_B state_C).
Qed.

End State.
