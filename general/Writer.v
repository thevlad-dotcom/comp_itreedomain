From Stdlib Require Import FunctionalExtensionality.
From Itree Require Export Denote.
From General Require Export MainTheorem Soundness WriterT.

Local Close Scope nat_scope.

(* the effect Writer: tell w, with a result in unit *)
Inductive writer_effect (W : Type) : Type -> Type :=
| Tell : W -> writer_effect W unit.

Arguments Tell [W] w.

(* Writer over any effect E2, for a monoid W *)
Section Writer.

Variable W : monoid.

Definition ftell (w : W) : itree (writer_effect W) unit := trigger (Tell w).

(* the axioms of Writer *)
Definition AxW (a : axiom (writer_effect W)) : Prop :=
(exists w w' : W,
  equation unit (fbind (ftell w) (fun _ => ftell w')) (ftell (mop w w')) a) \/
equation unit (ftell munit) (fret tt) a \/
(exists w : W, equation Empty_set (fbind (ftell w) (fun _ => fbot)) fbot a).

(* the leaves of the normal form: tell w; ret x *)
Definition ell [X : Type] (a : X * W) : itree (writer_effect W) X :=
fbind (ftell (snd a)) (fun _ => fret (fst a)).

(* the normal form: nothing on top, E2 in the middle, tell w; ret x at the leaves *)
Definition nf_writer : normal_form (writer_effect W) := {|
  nf_C := unit;
  nf_p := fret tt;
  nf_L := fun X => (X * W)%type;
  nf_ell := fun X a => ell a
|}.

(* the denotation of trees of Writer in the writer monad over M *)
Section Denote.

Variable M : MONAD.

Definition denote_writer_effect (X Y : Type) (fy : writer_effect W Y)
  (k : Y -> writerT_monad M W X) : writerT_monad M W X :=
match fy in writer_effect _ Y0
  return (Y0 -> writerT_monad M W X) -> writerT_monad M W X with
| Tell w => fun k => do u <- tell w; k u
end k.

Arguments denote_writer_effect [X Y] fy k.

Lemma denote_writer_effect_bind (X Y Z : Type) (fz : writer_effect W Z)
  (m : Z -> writerT_monad M W X) (f : X -> writerT_monad M W Y) :
denote_writer_effect fz (fun z => do x <- m z; f x) =
do x <- denote_writer_effect fz (fun z => m z); f x.
Proof.
destruct fz as [w].
symmetry.
apply bind_assoc.
Qed.

Lemma denote_writer_effect_is_continuous (X Y : Type) (fy : writer_effect W Y) :
@is_continuous (EXP_DCPO Y (writerT_monad M W X)) (writerT_monad M W X)
  (denote_writer_effect fy).
Proof.
destruct fy as [w].
exact (@bind_continuous_snd (writerT_monad M W) unit X (tell w)).
Qed.

Definition denote_writer_mmor :
MONAD_MORPHISM (itree_monad (writer_effect W)) (writerT_monad M W) :=
denote_monad_mmor _ _ denote_writer_effect
  (fun X Y Z fz m f => @denote_writer_effect_bind X Y Z fz m f)
  denote_writer_effect_is_continuous.

(* tell w; k is denoted by tell w followed by k *)
Lemma denote_tell_bind (X : Type) (w : W) (k : unit -> itree (writer_effect W) X) :
denote_writer_mmor X (fbind (ftell w) k) =
do u <- tell w; denote_writer_mmor X (k u).
Proof.
unfold ftell, trigger.
rewrite fbind_impure.
cbn [mmor denote_writer_mmor denote_monad_mmor].
rewrite denote_monad_impure.
cbn [denote_writer_effect].
f_equal.
extensionality u.
rewrite fbind_fret_left.
reflexivity.
Qed.

Lemma denote_ftell (w : W) : denote_writer_mmor unit (ftell w) = tell w.
Proof.
transitivity (denote_writer_mmor unit (fbind (ftell w) fret)).
{ f_equal.
  symmetry.
  apply fbind_fret_right. }
rewrite denote_tell_bind.
transitivity (do u <- tell w; ret (writerT_monad M W) u); [ | apply ret_right].
f_equal.
extensionality u.
exact (mmor_ret denote_writer_mmor u).
Qed.

Lemma denote_ell (X : Type) (a : X * W) : denote_writer_mmor X (ell a) = ret M a.
Proof.
unfold ell.
rewrite denote_tell_bind, tell_bind.
assert (Hr : denote_writer_mmor X (fret (fst a)) = ret (writerT_monad M W) (fst a))
 by exact (mmor_ret denote_writer_mmor (fst a)).
rewrite Hr.
cbn [ret writerT_monad].
unfold writerT_ret.
rewrite ret_left.
cbn [fst snd].
rewrite munit_r.
now destruct a.
Qed.

End Denote.

Variable F2 : Type -> Type.

Variable Ax2 : axiom F2 -> Prop.

Local Abbreviation CI := (comb_inst AxW Ax2 (commuting (writer_effect W) F2)).

(* the injections, as binds *)

Lemma inj1_bind (X Y : Type) (m : itree (writer_effect W) Y)
  (f : Y -> itree (writer_effect W) X) :
inj1 _ F2 X (fbind m f) = fbind (inj1 _ F2 Y m) (fun y => inj1 _ F2 X (f y)).
Proof.
apply itree_in_left_fbind.
Qed.

Lemma inj1_ret (X : Type) (x : X) : inj1 (writer_effect W) F2 X (fret x) = fret x.
Proof.
apply itree_in_left_fret.
Qed.

Lemma inj1_bot (X : Type) : inj1 (writer_effect W) F2 X fbot = fbot.
Proof.
apply itree_in_left_fbot.
Qed.

Lemma inj2_bind (X Y : Type) (m : itree F2 Y) (f : Y -> itree F2 X) :
inj2 (writer_effect W) F2 X (fbind m f) =
fbind (inj2 (writer_effect W) F2 Y m) (fun y => inj2 (writer_effect W) F2 X (f y)).
Proof.
apply itree_in_right_fbind.
Qed.

Lemma inj2_ret (X : Type) (x : X) : inj2 (writer_effect W) F2 X (fret x) = fret x.
Proof.
apply itree_in_right_fret.
Qed.

Lemma inj2_bot (X : Type) : inj2 (writer_effect W) F2 X fbot = fbot.
Proof.
apply itree_in_right_fbot.
Qed.

Lemma impure_inl (X Y : Type) (fy : writer_effect W Y)
  (k : Y -> itree (writer_effect W + F2) X) :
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

Lemma impure_inr (X Y : Type) (fy : F2 Y) (k : Y -> itree (writer_effect W + F2) X) :
impure (inr fy) k = fbind (inj2 (writer_effect W) F2 Y (trigger fy)) k.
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

(* the instances of the axioms of Writer and of the commuting equations *)

Lemma tell_tell (X : Type) (w w' : W) (m : itree (writer_effect W + F2) X) :
gequiv CI
  (fbind (inj1 _ F2 unit (ftell w)) (fun _ => fbind (inj1 _ F2 unit (ftell w')) (fun _ => m)))
  (fbind (inj1 _ F2 unit (ftell (mop w w'))) (fun _ => m)).
Proof.
assert (H := equation_gequiv_inj (inj1 _ F2) CI AxW unit
  (fbind (ftell w) (fun _ => ftell w')) (ftell (mop w w')) (fun _ => m)
  (fun Y c Hc => or_introl Hc)
  (fun a Ha => or_introl (ex_intro _ w (ex_intro _ w' Ha)))).
rewrite inj1_bind, fbind_assoc in H.
exact H.
Qed.

Lemma tell_unit (X : Type) (m : itree (writer_effect W + F2) X) :
gequiv CI (fbind (inj1 _ F2 unit (ftell munit)) (fun _ => m)) m.
Proof.
assert (H := equation_gequiv_inj (inj1 _ F2) CI AxW unit
  (ftell munit) (fret tt) (fun _ => m)
  (fun Y c Hc => or_introl Hc) (fun a Ha => or_intror (or_introl Ha))).
rewrite inj1_ret, fbind_fret_left in H.
exact H.
Qed.

Lemma tell_bot (X : Type) (w : W) :
gequiv CI (fbind (inj1 _ F2 unit (ftell w)) (fun _ => fbot))
  (fbot : itree (writer_effect W + F2) X).
Proof.
assert (H := equation_gequiv_inj (inj1 _ F2) CI AxW Empty_set
  (fbind (ftell w) (fun _ => fbot)) fbot
  (fun v : Empty_set => match v with end : itree (writer_effect W + F2) X)
  (fun Y c Hc => or_introl Hc)
  (fun a Ha => or_intror (or_intror (ex_intro _ w Ha)))).
rewrite inj1_bind, fbind_assoc, inj1_bot, fbind_fbot in H.
replace (fun _ : unit => fbind (inj1 _ F2 Empty_set fbot)
  (fun v : Empty_set => match v with end : itree (writer_effect W + F2) X))
 with (fun _ : unit => fbot : itree (writer_effect W + F2) X) in H.
2: { extensionality u.
     rewrite inj1_bot, fbind_fbot.
     reflexivity. }
exact H.
Qed.

Lemma tell_op (X B : Type) (w : W) (o : F2 B) (k : B -> itree (writer_effect W + F2) X) :
gequiv CI
  (fbind (inj1 _ F2 unit (ftell w)) (fun _ =>
    fbind (inj2 (writer_effect W) F2 B (trigger o)) k))
  (fbind (inj2 (writer_effect W) F2 B (trigger o)) (fun b =>
    fbind (inj1 _ F2 unit (ftell w)) (fun _ => k b))).
Proof.
assert (H := equation_gequiv_inj (fun Y m => m) CI
  (commuting (writer_effect W) F2) (unit * B)
  (fbind (inj1 _ F2 unit (trigger (Tell w))) (fun x =>
    fbind (inj2 (writer_effect W) F2 B (trigger o)) (fun y => fret (x, y))))
  (fbind (inj2 (writer_effect W) F2 B (trigger o)) (fun y =>
    fbind (inj1 _ F2 unit (trigger (Tell w))) (fun x => fret (x, y))))
  (fun p => k (snd p))
  (fun Y c Hc => or_intror (or_intror Hc))
  (fun a Ha => ltac:(exists unit, B, (Tell w), o; exact Ha))).
cbn beta in H.
rewrite !fbind_assoc in H.
replace (fbind (inj1 _ F2 unit (trigger (Tell w))) (fun x =>
  fbind (fbind (inj2 (writer_effect W) F2 B (trigger o)) (fun y => fret (x, y)))
    (fun p => k (snd p))))
 with (fbind (inj1 _ F2 unit (ftell w)) (fun _ =>
    fbind (inj2 (writer_effect W) F2 B (trigger o)) k)) in H.
2: { f_equal.
     extensionality x.
     rewrite fbind_assoc.
     f_equal.
     extensionality b.
     rewrite fbind_fret_left.
     reflexivity. }
replace (fbind (inj2 (writer_effect W) F2 B (trigger o)) (fun y =>
  fbind (fbind (inj1 _ F2 unit (trigger (Tell w))) (fun x => fret (x, y)))
    (fun p => k (snd p))))
 with (fbind (inj2 (writer_effect W) F2 B (trigger o)) (fun b =>
    fbind (inj1 _ F2 unit (ftell w)) (fun _ => k b))) in H.
2: { f_equal.
     extensionality b.
     rewrite fbind_assoc.
     f_equal.
     extensionality x.
     rewrite fbind_fret_left.
     reflexivity. }
exact H.
Qed.

(* running a tree: tell is answered, E2 is kept *)

Definition run_mmor :
MONAD_MORPHISM (itree_monad (writer_effect W + F2)) (writerT_monad (itree_monad F2) W) :=
itree_from_coproduct_mmor (denote_writer_mmor (itree_monad F2))
  (writerT_lift_mmor (itree_monad F2) W).

Definition run [X : Type] (m : itree (writer_effect W + F2) X) : itree F2 (X * W) :=
run_mmor X m.

Lemma run_ret (X : Type) (x : X) : run (fret x) = fret (x, munit).
Proof.
exact (mmor_ret run_mmor x).
Qed.

Lemma run_bot (X : Type) : run (fbot : itree (writer_effect W + F2) X) = fbot.
Proof.
exact (mmor_strict run_mmor X).
Qed.

Lemma run_inj1 (X : Type) (m : itree (writer_effect W) X) :
run (inj1 _ F2 X m) = denote_writer_mmor (itree_monad F2) X m.
Proof.
exact (itree_in_left_law (denote_writer_mmor (itree_monad F2))
  (writerT_lift_mmor (itree_monad F2) W) X m).
Qed.

Lemma run_inj2 (X : Type) (m : itree F2 X) :
run (inj2 (writer_effect W) F2 X m) = writerT_lift (M := itree_monad F2) m.
Proof.
exact (itree_in_right_law (denote_writer_mmor (itree_monad F2))
  (writerT_lift_mmor (itree_monad F2) W) X m).
Qed.

Lemma run_tell (X : Type) (w : W) (k : unit -> itree (writer_effect W + F2) X) :
run (fbind (inj1 _ F2 unit (ftell w)) k) =
fbind (run (k tt)) (fun q => fret (fst q, mop w (snd q))).
Proof.
unfold run.
rewrite (mmor_bind run_mmor).
fold (run (inj1 _ F2 unit (ftell w))).
rewrite run_inj1, denote_ftell, tell_bind.
reflexivity.
Qed.

Lemma run_op (X B : Type) (o : F2 B) (k : B -> itree (writer_effect W + F2) X) :
run (fbind (inj2 (writer_effect W) F2 B (trigger o)) k) =
fbind (trigger o) (fun b => run (k b)).
Proof.
unfold run.
rewrite (mmor_bind run_mmor).
fold (run (inj2 (writer_effect W) F2 B (trigger o))).
rewrite run_inj2, lift_bind.
reflexivity.
Qed.

(* the middle of the normal form, after an output w *)
Definition mid [X : Type] (w : W) (m : itree (writer_effect W + F2) X) :
itree (writer_effect W + F2) X :=
fbind (inj2 (writer_effect W) F2 _ (run m))
  (fun a => inj1 _ F2 X (ell (fst a, mop w (snd a)))).

(* tell w; m is its normal form, for trees of finite depth *)
Lemma tell_mid (n : nat) (X : Type) (m : itree (writer_effect W + F2) X) :
depth_le n m -> forall w,
gequiv CI (fbind (inj1 _ F2 unit (ftell w)) (fun _ => m)) (mid w m).
Proof.
assert (Hbot : forall w, gequiv CI
  (fbind (inj1 _ F2 unit (ftell w)) (fun _ => fbot)) (mid w (fbot : itree _ X))).
{ intro w.
  unfold mid.
  rewrite run_bot, inj2_bot, fbind_fbot.
  apply tell_bot. }
assert (Hret : forall (x : X) w, gequiv CI
  (fbind (inj1 _ F2 unit (ftell w)) (fun _ => fret x)) (mid w (fret x))).
{ intros x w.
  unfold mid, ell.
  rewrite run_ret, inj2_ret, fbind_fret_left.
  cbn [fst snd].
  rewrite munit_r, inj1_bind.
  apply gequiv_eq.
  f_equal.
  extensionality u.
  symmetry.
  apply inj1_ret. }
revert m.
induction n as [ | n IH]; intros m Hd w.
- destruct Hd as [-> | [x ->]]; [exact (Hbot w) | exact (Hret x w)].
- destruct Hd as [-> | [[x ->] | (Y & fy & k & -> & Hk)]];
   [exact (Hbot w) | exact (Hret x w) | ].
  destruct fy as [fy | o].
  + (* tell w' *)
    destruct fy as [w'].
    rewrite impure_inl.
    change (trigger (Tell w')) with (ftell w').
    replace k with (fun _ : unit => k tt) by (extensionality u; now destruct u).
    eapply gequiv_trans; [apply tell_tell | ].
    eapply gequiv_trans; [exact (IH (k tt) (Hk tt) (mop w w')) | ].
    apply gequiv_eq.
    unfold mid.
    rewrite run_tell, inj2_bind, fbind_assoc.
    f_equal.
    extensionality q.
    rewrite inj2_ret, fbind_fret_left.
    cbn [fst snd].
    rewrite mop_assoc.
    reflexivity.
  + (* an operation of E2 *)
    rewrite impure_inr.
    eapply gequiv_trans; [apply tell_op | ].
    eapply gequiv_trans;
     [apply gequiv_bind; [apply gequiv_refl | intro b; exact (IH (k b) (Hk b) w)] | ].
    apply gequiv_eq.
    unfold mid.
    rewrite run_op, inj2_bind, fbind_assoc.
    reflexivity.
Qed.

(* mid w is continuous *)
Lemma mid_cont (X : Type) (w : W) :
is_continuous (fun m : itree (writer_effect W + F2) X => mid w m).
Proof.
unfold mid, run, inj2.
exact (comp_is_continuous _ _
  (@bind_continuous_fst (itree_monad (writer_effect W + F2)) (X * W) X
    (fun a => inj1 _ F2 X (ell (fst a, mop w (snd a)))))
  (comp_is_continuous _ _
    (itree_in_right_is_continuous (writer_effect W) F2 (X * W))
    (mmor_continuous run_mmor X))).
Qed.

(* (B) for all trees, by (Lub) and Lemma 1 of [N] *)
Lemma B_all (X : Type) (m : itree (writer_effect W + F2) X) :
gequiv CI m (mid munit m).
Proof.
assert (Hfin : forall n, gequiv CI (trunc n m) (mid munit (trunc n m))).
{ intro n.
  eapply gequiv_trans; [apply gequiv_sym, tell_unit | ].
  apply (tell_mid n), trunc_depth. }
destruct (mid_cont X munit (truncs_directed m)) as [Hd Heq].
assert (Hm : mid munit m = lub (fmap (truncs m) (fun m0 => mid munit m0))).
{ rewrite <- Heq.
  f_equal.
  apply trunc_lub. }
split.
- eapply gp_trans; [apply gp_eq, (trunc_lub m) | ].
  apply gp_lub; [apply truncs_directed | ].
  intros d [n ->].
  eapply gp_trans; [apply gequiv_prec, Hfin | ].
  apply le_prec.
  exact (continuous_implies_monotonic _ (mid_cont X munit) _ _ (trunc_le n m)).
- rewrite Hm.
  apply gp_lub; [exact Hd | ].
  intros d Hmd.
  apply inv_member_fmap in Hmd.
  destruct Hmd as [d0 [-> [n ->]]].
  eapply gp_trans; [apply gequiv_prec, gequiv_sym, Hfin | ].
  apply le_prec, trunc_le.
Qed.

Theorem writer_B : hyp_B AxW Ax2 (commuting (writer_effect W) F2) nf_writer.
Proof.
intros X m.
exists (fun _ => run m).
eapply gequiv_trans; [exact (B_all X m) | ].
apply gequiv_eq.
unfold nf_N, mid.
cbn [nf_p nf_ell nf_writer].
rewrite inj1_ret, fbind_fret_left.
f_equal.
extensionality a.
rewrite munit_l.
now destruct a.
Qed.

(* the model: Writer over the model M2 of E2 *)

Variable M2 : MONAD.

Variable den2 : MONAD_MORPHISM (itree_monad F2) M2.

Definition den_writer :
MONAD_MORPHISM (itree_monad (writer_effect W + F2)) (writerT_monad M2 W) :=
itree_from_coproduct_mmor (denote_writer_mmor M2)
  (mmor_comp (writerT_lift_mmor M2 W) den2).

Lemma den_inj1 (X : Type) (m : itree (writer_effect W) X) :
den_writer X (inj1 _ F2 X m) = denote_writer_mmor M2 X m.
Proof.
exact (itree_in_left_law (denote_writer_mmor M2)
  (mmor_comp (writerT_lift_mmor M2 W) den2) X m).
Qed.

Lemma den_inj2 (X : Type) (m : itree F2 X) :
den_writer X (inj2 (writer_effect W) F2 X m) = writerT_lift (den2 X m).
Proof.
exact (itree_in_right_law (denote_writer_mmor M2)
  (mmor_comp (writerT_lift_mmor M2 W) den2) X m).
Qed.

(* (C): the denotation of a normal form is that of its middle *)
Lemma den_N (X : Type) (u : unit -> itree F2 (X * W)) :
den_writer X (nf_N F2 nf_writer u) = den2 _ (u tt).
Proof.
unfold nf_N.
cbn [nf_C nf_L nf_p nf_ell nf_writer].
rewrite (den_bind den_writer), den_inj1.
assert (Hr : denote_writer_mmor M2 unit (fret tt) = ret (writerT_monad M2 W) tt)
 by exact (mmor_ret (denote_writer_mmor M2) tt).
rewrite Hr, ret_left.
rewrite (den_bind den_writer), den_inj2, lift_bind.
transitivity (do a <- den2 _ (u tt); ret M2 a);
 [ | exact (@ret_right M2 (X * W) (den2 _ (u tt)))].
f_equal.
extensionality a.
rewrite den_inj1.
apply denote_ell.
Qed.

Theorem writer_C : hyp_C den2 den_writer nf_writer.
Proof.
intros X u u' H [].
rewrite !den_N in H.
exact H.
Qed.

(* (S) *)

Lemma AxW_sound (a : axiom (writer_effect W)) :
AxW a -> axiom_sound (denote_writer_mmor M2) a.
Proof.
intros [(w & w' & H) | [H | (w & H)]]; eapply equation_sound; try exact H.
- rewrite denote_tell_bind, !denote_ftell, tell_bind.
  unfold tell.
  rewrite ret_left.
  reflexivity.
- rewrite denote_ftell.
  symmetry.
  exact (mmor_ret (denote_writer_mmor M2) tt).
- rewrite denote_tell_bind, tell_bind.
  assert (Hb : denote_writer_mmor M2 Empty_set fbot = bot)
   by exact (mmor_strict (denote_writer_mmor M2) Empty_set).
  rewrite Hb.
  exact (@bind_strict M2 (Empty_set * W) (Empty_set * W) _).
Qed.

(* the axioms of E2, sound in M2 for every substitution, stay sound after lifting *)
Lemma lift_axiom_sound (a : axiom F2) :
axiom_sound den2 a -> axiom_sound (mmor_comp (writerT_lift_mmor M2 W) den2) a.
Proof.
intros H Y g Hp.
change (mmor (mmor_comp (writerT_lift_mmor M2 W) den2) ?V ?u)
 with (writerT_lift (W := W) (den2 V u)) in *.
rewrite !lift_bind.
apply (H (Y * W)%type g).
intro j.
specialize (Hp j).
rewrite !lift_bind in Hp.
exact Hp.
Qed.

(* the commuting equations are sound *)
Lemma comm_sound (a : axiom (writer_effect W + F2)) :
commuting (writer_effect W) F2 a -> axiom_sound den_writer a.
Proof.
intros (A & B & o1 & o2 & H).
destruct o1 as [w].
eapply equation_sound; [ | exact H].
rewrite !(den_bind den_writer), den_inj1.
change (trigger (Tell w)) with (ftell w).
rewrite denote_ftell, tell_bind, (den_bind den_writer), den_inj2, !lift_bind.
rewrite bind_assoc.
f_equal.
extensionality y.
rewrite (den_bind den_writer), den_inj1, denote_ftell, tell_bind.
rewrite !(mmor_ret den_writer).
reflexivity.
Qed.

Theorem writer_S :
(forall a, Ax2 a -> axiom_sound den2 a) ->
hyp_S AxW Ax2 (commuting (writer_effect W) F2) den_writer.
Proof.
intros H2 X m m'.
apply (gprec_sound den_writer).
intros Y c [Hc | [Hc | Hc]].
- exact (instances_sound_inj den_writer (denote_writer_mmor M2) (inj1 _ F2)
    den_inj1 AxW AxW_sound Y c Hc).
- exact (instances_sound_inj den_writer (mmor_comp (writerT_lift_mmor M2 W) den2)
    (inj2 _ F2) den_inj2 Ax2 (fun a Ha => lift_axiom_sound (H2 a Ha)) Y c Hc).
- exact (instances_sound den_writer _ comm_sound Y c Hc).
Qed.

(* Writer over E2 is complete when E2 is complete and its axioms are sound *)
Theorem writer_complete :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
completeness AxW Ax2 (commuting (writer_effect W) F2) den_writer.
Proof.
intros HA H2.
exact (@main_theorem _ _ AxW Ax2 (commuting (writer_effect W) F2) _ den2 _ den_writer
  (writer_S H2) HA nf_writer writer_B writer_C).
Qed.

End Writer.
