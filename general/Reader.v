From Stdlib Require Import FunctionalExtensionality.
From Itree Require Export Denote.
From General Require Export MainTheorem Soundness ReaderT.
From General Require Import ExceptT.

Local Close Scope nat_scope.

(* the effect Reader: ask, with a result in R *)
Inductive reader_effect (R : Type) : Type -> Type :=
| Ask : reader_effect R R.

Arguments Ask {R}.

(* Reader over any effect E2 *)
Section Reader.

Variable R : Type.

Definition fask : itree (reader_effect R) R := trigger Ask.

(* the axioms of Reader *)
Definition AxR (a : axiom (reader_effect R)) : Prop :=
equation (R * R) (fbind fask (fun r => fbind fask (fun r' => fret (r, r'))))
  (fbind fask (fun r => fret (r, r))) a \/
equation unit (fbind fask (fun _ => fret tt)) (fret tt) a.

(* the normal form: ask on top, E2 in the middle, ret x at the leaves *)
Definition nf_reader : normal_form (reader_effect R) := {|
  nf_C := R;
  nf_p := fask;
  nf_L := fun X => X;
  nf_ell := fun X x => fret x
|}.

(* the denotation of trees of Reader in the reader monad over M *)
Section Denote.

Variable M : MONAD.

Definition denote_reader_effect (X Y : Type) (fy : reader_effect R Y)
  (k : Y -> readerT_monad M R X) : readerT_monad M R X :=
match fy in reader_effect _ Y0
  return (Y0 -> readerT_monad M R X) -> readerT_monad M R X with
| Ask => fun k r => k r r
end k.

Arguments denote_reader_effect [X Y] fy k.

Lemma denote_reader_effect_bind (X Y Z : Type) (fz : reader_effect R Z)
  (m : Z -> readerT_monad M R X) (f : X -> readerT_monad M R Y) :
denote_reader_effect fz (fun z => do x <- m z; f x) =
do x <- denote_reader_effect fz (fun z => m z); f x.
Proof.
destruct fz.
reflexivity.
Qed.

Lemma denote_reader_effect_is_continuous (X Y : Type) (fy : reader_effect R Y) :
@is_continuous (EXP_DCPO Y (readerT_monad M R X)) (readerT_monad M R X)
  (denote_reader_effect fy).
Proof.
destruct fy.
apply (exp_pointwise_continuous (C := M X)).
intro r.
exact (comp_is_continuous _ _ (apply_exp_cont (B := M X) r)
  (apply_exp_cont (B := readerT_monad M R X) r)).
Qed.

Definition denote_reader_mmor :
MONAD_MORPHISM (itree_monad (reader_effect R)) (readerT_monad M R) :=
denote_monad_mmor _ _ denote_reader_effect
  (fun X Y Z fz m f => @denote_reader_effect_bind X Y Z fz m f)
  denote_reader_effect_is_continuous.

(* ask; k is denoted by k at the environment *)
Lemma denote_ask_bind (X : Type) (k : R -> itree (reader_effect R) X) :
denote_reader_mmor X (fbind fask k) = fun r => denote_reader_mmor X (k r) r.
Proof.
unfold fask, trigger.
rewrite fbind_impure.
cbn [mmor denote_reader_mmor denote_monad_mmor].
rewrite denote_monad_impure.
extensionality r.
cbn [denote_reader_effect].
rewrite fbind_fret_left.
reflexivity.
Qed.

Lemma denote_fask : denote_reader_mmor R fask = @ask M R.
Proof.
transitivity (denote_reader_mmor R (fbind fask fret)).
{ f_equal.
  symmetry.
  apply fbind_fret_right. }
rewrite denote_ask_bind.
extensionality r.
exact (f_equal (fun f => f r) (mmor_ret denote_reader_mmor r)).
Qed.

End Denote.

Variable F2 : Type -> Type.

Variable Ax2 : axiom F2 -> Prop.

Local Abbreviation CI := (comb_inst AxR Ax2 (commuting (reader_effect R) F2)).

(* the injections, as binds *)

Lemma inj1_bind (X Y : Type) (m : itree (reader_effect R) Y)
  (f : Y -> itree (reader_effect R) X) :
inj1 _ F2 X (fbind m f) = fbind (inj1 _ F2 Y m) (fun y => inj1 _ F2 X (f y)).
Proof.
apply itree_in_left_fbind.
Qed.

Lemma inj1_ret (X : Type) (x : X) : inj1 (reader_effect R) F2 X (fret x) = fret x.
Proof.
apply itree_in_left_fret.
Qed.

Lemma inj2_bind (X Y : Type) (m : itree F2 Y) (f : Y -> itree F2 X) :
inj2 (reader_effect R) F2 X (fbind m f) =
fbind (inj2 (reader_effect R) F2 Y m) (fun y => inj2 (reader_effect R) F2 X (f y)).
Proof.
apply itree_in_right_fbind.
Qed.

Lemma inj2_ret (X : Type) (x : X) : inj2 (reader_effect R) F2 X (fret x) = fret x.
Proof.
apply itree_in_right_fret.
Qed.

Lemma inj2_bot (X : Type) : inj2 (reader_effect R) F2 X fbot = fbot.
Proof.
apply itree_in_right_fbot.
Qed.

Lemma impure_inl (X Y : Type) (fy : reader_effect R Y)
  (k : Y -> itree (reader_effect R + F2) X) :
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

Lemma impure_inr (X Y : Type) (fy : F2 Y) (k : Y -> itree (reader_effect R + F2) X) :
impure (inr fy) k = fbind (inj2 (reader_effect R) F2 Y (trigger fy)) k.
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

(* the instances of the axioms of Reader and of the commuting equations *)

Lemma ask_ask (X : Type) (f : R -> R -> itree (reader_effect R + F2) X) :
gequiv CI (fbind (inj1 _ F2 R fask) (fun r => fbind (inj1 _ F2 R fask) (fun r' => f r r')))
  (fbind (inj1 _ F2 R fask) (fun r => f r r)).
Proof.
assert (H := equation_gequiv_inj (inj1 _ F2) CI AxR (R * R)
  (fbind fask (fun r => fbind fask (fun r' => fret (r, r'))))
  (fbind fask (fun r => fret (r, r))) (fun p => f (fst p) (snd p))
  (fun Y c Hc => or_introl Hc) (fun a Ha => or_introl Ha)).
rewrite !inj1_bind, !fbind_assoc in H.
replace (fbind (inj1 _ F2 R fask) (fun r =>
  fbind (inj1 _ F2 (R * R) (fbind fask (fun r' => fret (r, r'))))
    (fun p => f (fst p) (snd p))))
 with (fbind (inj1 _ F2 R fask) (fun r => fbind (inj1 _ F2 R fask) (fun r' => f r r')))
 in H.
2: { f_equal.
     extensionality r.
     rewrite inj1_bind, fbind_assoc.
     f_equal.
     extensionality r'.
     rewrite inj1_ret, fbind_fret_left.
     reflexivity. }
replace (fbind (inj1 _ F2 R fask) (fun r =>
  fbind (inj1 _ F2 (R * R) (fret (r, r))) (fun p => f (fst p) (snd p))))
 with (fbind (inj1 _ F2 R fask) (fun r => f r r)) in H.
2: { f_equal.
     extensionality r.
     rewrite inj1_ret, fbind_fret_left.
     reflexivity. }
exact H.
Qed.

Lemma ask_discard (X : Type) (m : itree (reader_effect R + F2) X) :
gequiv CI (fbind (inj1 _ F2 R fask) (fun _ => m)) m.
Proof.
assert (H := equation_gequiv_inj (inj1 _ F2) CI AxR unit
  (fbind fask (fun _ => fret tt)) (fret tt) (fun _ => m)
  (fun Y c Hc => or_introl Hc) (fun a Ha => or_intror Ha)).
rewrite inj1_bind, fbind_assoc, inj1_ret, fbind_fret_left in H.
replace (fbind (inj1 _ F2 R fask) (fun r =>
  fbind (inj1 _ F2 unit (fret tt)) (fun _ : unit => m)))
 with (fbind (inj1 _ F2 R fask) (fun _ => m)) in H.
2: { f_equal.
     extensionality r.
     rewrite inj1_ret, fbind_fret_left.
     reflexivity. }
exact H.
Qed.

Lemma ask_op (X B : Type) (o : F2 B) (f : R -> B -> itree (reader_effect R + F2) X) :
gequiv CI
  (fbind (inj1 _ F2 R fask) (fun r =>
    fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun b => f r b)))
  (fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun b =>
    fbind (inj1 _ F2 R fask) (fun r => f r b))).
Proof.
assert (H := equation_gequiv_inj (fun Y m => m) CI
  (commuting (reader_effect R) F2) (R * B)
  (fbind (inj1 _ F2 R (trigger Ask)) (fun x =>
    fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun y => fret (x, y))))
  (fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun y =>
    fbind (inj1 _ F2 R (trigger Ask)) (fun x => fret (x, y))))
  (fun p => f (fst p) (snd p))
  (fun Y c Hc => or_intror (or_intror Hc))
  (fun a Ha => ltac:(exists R, B, Ask, o; exact Ha))).
cbn beta in H.
rewrite !fbind_assoc in H.
replace (fbind (inj1 _ F2 R (trigger Ask)) (fun x =>
  fbind (fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun y => fret (x, y)))
    (fun p => f (fst p) (snd p))))
 with (fbind (inj1 _ F2 R fask) (fun r =>
    fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun b => f r b))) in H.
2: { f_equal.
     extensionality r.
     rewrite fbind_assoc.
     f_equal.
     extensionality b.
     rewrite fbind_fret_left.
     reflexivity. }
replace (fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun y =>
  fbind (fbind (inj1 _ F2 R (trigger Ask)) (fun x => fret (x, y)))
    (fun p => f (fst p) (snd p))))
 with (fbind (inj2 (reader_effect R) F2 B (trigger o)) (fun b =>
    fbind (inj1 _ F2 R fask) (fun r => f r b))) in H.
2: { f_equal.
     extensionality b.
     rewrite fbind_assoc.
     f_equal.
     extensionality r.
     rewrite fbind_fret_left.
     reflexivity. }
exact H.
Qed.

(* running a tree in an environment: ask is answered, E2 is kept *)

Definition run_mmor :
MONAD_MORPHISM (itree_monad (reader_effect R + F2)) (readerT_monad (itree_monad F2) R) :=
itree_from_coproduct_mmor (denote_reader_mmor (itree_monad F2))
  (readerT_lift_mmor (itree_monad F2) R).

Definition run [X : Type] (m : itree (reader_effect R + F2) X) (r : R) : itree F2 X :=
run_mmor X m r.

Lemma run_ret (X : Type) (x : X) (r : R) : run (fret x) r = fret x.
Proof.
exact (f_equal (fun f => f r) (mmor_ret run_mmor x)).
Qed.

Lemma run_bot (X : Type) (r : R) : run (fbot : itree (reader_effect R + F2) X) r = fbot.
Proof.
exact (f_equal (fun f => f r) (mmor_strict run_mmor X)).
Qed.

Lemma run_bind (X Y : Type) (m : itree (reader_effect R + F2) Y)
  (f : Y -> itree (reader_effect R + F2) X) (r : R) :
run (fbind m f) r = fbind (run m r) (fun y => run (f y) r).
Proof.
exact (f_equal (fun g => g r) (mmor_bind run_mmor X m f)).
Qed.

Lemma run_inj1 (X : Type) (m : itree (reader_effect R) X) (r : R) :
run (inj1 _ F2 X m) r = denote_reader_mmor (itree_monad F2) X m r.
Proof.
unfold run, inj1.
exact (f_equal (fun g => g r)
  (itree_in_left_law (denote_reader_mmor (itree_monad F2))
    (readerT_lift_mmor (itree_monad F2) R) X m)).
Qed.

Lemma run_inj2 (X : Type) (m : itree F2 X) (r : R) :
run (inj2 (reader_effect R) F2 X m) r = m.
Proof.
unfold run, inj2.
exact (f_equal (fun g => g r)
  (itree_in_right_law (denote_reader_mmor (itree_monad F2))
    (readerT_lift_mmor (itree_monad F2) R) X m)).
Qed.

Lemma run_ask (X : Type) (k : R -> itree (reader_effect R + F2) X) (r : R) :
run (fbind (inj1 _ F2 R fask) k) r = run (k r) r.
Proof.
rewrite run_bind, run_inj1, denote_fask.
exact (fbind_fret_left r (fun y => run (k y) r)).
Qed.

Lemma run_op (X B : Type) (o : F2 B) (k : B -> itree (reader_effect R + F2) X)
  (r : R) :
run (fbind (inj2 (reader_effect R) F2 B (trigger o)) k) r =
fbind (trigger o) (fun b => run (k b) r).
Proof.
rewrite run_bind, run_inj2.
reflexivity.
Qed.

(* the middle of the normal form, in an environment, and the normal form *)
Definition mid [X : Type] (r : R) (m : itree (reader_effect R + F2) X) :
itree (reader_effect R + F2) X :=
fbind (inj2 (reader_effect R) F2 _ (run m r)) (fun x => inj1 _ F2 X (fret x)).

Definition nf [X : Type] (m : itree (reader_effect R + F2) X) :
itree (reader_effect R + F2) X :=
fbind (inj1 _ F2 R fask) (fun r => mid r m).

(* (B) for trees of finite depth *)
Lemma B_finite (n : nat) (X : Type) (m : itree (reader_effect R + F2) X) :
depth_le n m -> gequiv CI m (nf m).
Proof.
assert (Hbot : gequiv CI (fbot : itree (reader_effect R + F2) X) (nf fbot)).
{ unfold nf.
  replace (fun r => mid r (fbot : itree (reader_effect R + F2) X))
   with (fun _ : R => fbot : itree (reader_effect R + F2) X).
  2: { extensionality r.
       unfold mid.
       rewrite run_bot, inj2_bot, fbind_fbot.
       reflexivity. }
  apply gequiv_sym, ask_discard. }
assert (Hret : forall x : X, gequiv CI (fret x) (nf (fret x))).
{ intro x.
  unfold nf.
  replace (fun r => mid r (fret x)) with (fun _ : R => fret x : itree (reader_effect R + F2) X).
  2: { extensionality r.
       unfold mid.
       rewrite run_ret, inj2_ret, fbind_fret_left, inj1_ret.
       reflexivity. }
  apply gequiv_sym, ask_discard. }
revert m.
induction n as [ | n IH]; intros m Hd.
- destruct Hd as [-> | [x ->]]; [exact Hbot | exact (Hret x)].
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]];
   [exact Hbot | exact (Hret x) | ].
  destruct fy as [fy | o].
  + (* ask *)
    destruct fy.
    rewrite impure_inl.
    change (trigger Ask) with fask.
    eapply gequiv_trans;
     [apply gequiv_bind; [apply gequiv_refl | intro r'; exact (IH (k r') (Hk r'))] | ].
    unfold nf at 1.
    eapply gequiv_trans; [apply (@ask_ask X (fun r' r => mid r (k r'))) | ].
    unfold nf.
    apply gequiv_eq.
    f_equal.
    extensionality r.
    unfold mid.
    rewrite run_ask.
    reflexivity.
  + (* an operation of E2 *)
    rewrite impure_inr.
    eapply gequiv_trans;
     [apply gequiv_bind; [apply gequiv_refl | intro b; exact (IH (k b) (Hk b))] | ].
    unfold nf at 1.
    eapply gequiv_trans; [apply gequiv_sym, (@ask_op X Y o (fun r b => mid r (k b))) | ].
    unfold nf.
    apply gequiv_eq.
    f_equal.
    extensionality r.
    unfold mid.
    rewrite run_op, inj2_bind, fbind_assoc.
    reflexivity.
Qed.

(* nf is continuous *)
Lemma mid_cont (X : Type) (r : R) :
is_continuous (fun m : itree (reader_effect R + F2) X => mid r m).
Proof.
unfold mid, run, inj2.
exact (comp_is_continuous _ _
  (@bind_continuous_fst (itree_monad (reader_effect R + F2)) X X
    (fun x => inj1 _ F2 X (fret x)))
  (comp_is_continuous _ _
    (itree_in_right_is_continuous (reader_effect R) F2 X)
    (comp_is_continuous _ _ (apply_exp_cont (B := itree_monad F2 X) r)
      (mmor_continuous run_mmor X)))).
Qed.

Lemma mids_cont (X : Type) :
@is_continuous (itree_monad (reader_effect R + F2) X)
  (EXP_DCPO R (itree_monad (reader_effect R + F2) X)) (fun m r => mid r m).
Proof.
apply (exp_pointwise_continuous (C := itree_monad (reader_effect R + F2) X)).
intro r.
exact (mid_cont X r).
Qed.

Lemma nf_cont (X : Type) :
is_continuous (fun m : itree (reader_effect R + F2) X => nf m).
Proof.
exact (comp_is_continuous _ _
  (@bind_continuous_snd (itree_monad (reader_effect R + F2)) R X (inj1 _ F2 R fask))
  (mids_cont X)).
Qed.

(* (B) for all trees, by (Lub) and Lemma 1 of [N] *)
Lemma B_all (X : Type) (m : itree (reader_effect R + F2) X) : gequiv CI m (nf m).
Proof.
destruct (nf_cont X (truncs_directed m)) as [Hd Heq].
assert (Hm : nf m = lub (fmap (truncs m) (fun m0 => nf m0))).
{ rewrite <- Heq.
  f_equal.
  apply trunc_lub. }
split.
- eapply gp_trans; [apply gp_eq, (trunc_lub m) | ].
  apply gp_lub; [apply truncs_directed | ].
  intros d [n ->].
  eapply gp_trans; [apply gequiv_prec, (B_finite n), trunc_depth | ].
  apply le_prec.
  exact (continuous_implies_monotonic _ (nf_cont X) _ _ (trunc_le n m)).
- rewrite Hm.
  apply gp_lub; [exact Hd | ].
  intros d Hmd.
  apply inv_member_fmap in Hmd.
  destruct Hmd as [d0 [-> [n ->]]].
  eapply gp_trans; [apply gequiv_prec, gequiv_sym, (B_finite n), trunc_depth | ].
  apply le_prec, trunc_le.
Qed.

Theorem reader_B : hyp_B AxR Ax2 (commuting (reader_effect R) F2) nf_reader.
Proof.
intros X m.
exists (fun r => run m r).
exact (B_all X m).
Qed.

(* the model: Reader over the model M2 of E2 *)

Variable M2 : MONAD.

Variable den2 : MONAD_MORPHISM (itree_monad F2) M2.

Definition den_reader :
MONAD_MORPHISM (itree_monad (reader_effect R + F2)) (readerT_monad M2 R) :=
itree_from_coproduct_mmor (denote_reader_mmor M2)
  (mmor_comp (readerT_lift_mmor M2 R) den2).

Lemma den_inj1 (X : Type) (m : itree (reader_effect R) X) :
den_reader X (inj1 _ F2 X m) = denote_reader_mmor M2 X m.
Proof.
exact (itree_in_left_law (denote_reader_mmor M2)
  (mmor_comp (readerT_lift_mmor M2 R) den2) X m).
Qed.

Lemma den_inj2 (X : Type) (m : itree F2 X) :
den_reader X (inj2 (reader_effect R) F2 X m) = readerT_lift (den2 X m).
Proof.
exact (itree_in_right_law (denote_reader_mmor M2)
  (mmor_comp (readerT_lift_mmor M2 R) den2) X m).
Qed.

(* (C): the denotation of a normal form, in r, is that of its middle at r *)
Lemma den_N (X : Type) (u : R -> itree F2 X) :
den_reader X (nf_N F2 nf_reader u) = fun r => den2 _ (u r).
Proof.
extensionality r.
unfold nf_N.
cbn [nf_p nf_ell nf_reader].
rewrite (den_bind den_reader), den_inj1, denote_fask, readerT_bind_at.
change (@ask M2 R r) with (ret M2 r).
rewrite ret_left.
rewrite (den_bind den_reader), den_inj2, readerT_bind_at.
transitivity (do v <- den2 _ (u r); ret M2 v); [ | apply ret_right].
f_equal.
extensionality v.
rewrite den_inj1.
exact (f_equal (fun f => f r) (mmor_ret (denote_reader_mmor M2) v)).
Qed.

Theorem reader_C : hyp_C den2 den_reader nf_reader.
Proof.
intros X u u' H r.
rewrite !den_N in H.
exact (H r).
Qed.

(* (S) *)

Lemma AxR_sound (a : axiom (reader_effect R)) :
AxR a -> axiom_sound (denote_reader_mmor M2) a.
Proof.
intros [H | H]; eapply equation_sound; try exact H; rewrite !denote_ask_bind.
- extensionality r.
  rewrite denote_ask_bind.
  reflexivity.
- reflexivity.
Qed.

(* the axioms of E2, sound in M2 for every substitution, stay sound after lifting *)
Lemma lift_axiom_sound (a : axiom F2) :
axiom_sound den2 a -> axiom_sound (mmor_comp (readerT_lift_mmor M2 R) den2) a.
Proof.
intros H Y g Hp r.
apply (H _ (fun v => g v r)).
intro j.
exact (Hp j r).
Qed.

(* the commuting equations are sound *)
Lemma comm_sound (a : axiom (reader_effect R + F2)) :
commuting (reader_effect R) F2 a -> axiom_sound den_reader a.
Proof.
intros (A & B & o1 & o2 & H).
destruct o1.
eapply equation_sound; [ | exact H].
rewrite !(den_bind den_reader), den_inj1.
change (trigger Ask) with fask.
rewrite denote_fask.
extensionality r.
rewrite !readerT_bind_at.
change (@ask M2 R r) with (ret M2 r).
rewrite ret_left.
rewrite (den_bind den_reader), den_inj2, readerT_bind_at.
f_equal.
extensionality y.
rewrite (den_bind den_reader), den_inj1, denote_fask, readerT_bind_at.
change (@ask M2 R r) with (ret M2 r).
rewrite ret_left.
reflexivity.
Qed.

Theorem reader_S :
(forall a, Ax2 a -> axiom_sound den2 a) ->
hyp_S AxR Ax2 (commuting (reader_effect R) F2) den_reader.
Proof.
intros H2 X m m'.
apply (gprec_sound den_reader).
intros Y c [Hc | [Hc | Hc]].
- exact (instances_sound_inj den_reader (denote_reader_mmor M2) (inj1 _ F2)
    den_inj1 AxR AxR_sound Y c Hc).
- exact (instances_sound_inj den_reader (mmor_comp (readerT_lift_mmor M2 R) den2)
    (inj2 _ F2) den_inj2 Ax2 (fun a Ha => lift_axiom_sound (H2 a Ha)) Y c Hc).
- exact (instances_sound den_reader _ comm_sound Y c Hc).
Qed.

(* Reader over E2 is complete when E2 is complete and its axioms are sound *)
Theorem reader_complete :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
completeness AxR Ax2 (commuting (reader_effect R) F2) den_reader.
Proof.
intros HA H2.
exact (@main_theorem _ _ AxR Ax2 (commuting (reader_effect R) F2) _ den2 _ den_reader
  (reader_S H2) HA nf_reader reader_B reader_C).
Qed.

End Reader.
