From Stdlib Require Import FunctionalExtensionality.
From General Require Import ExceptT.
From General Require Export Conservative Reader.

Local Close Scope nat_scope.

(* Reader over any E2 is conservative over E2 (A2) and over Reader (A3) *)
Section ConsReader.

Variable R : Type.

(* A2: the lift reflects the order, when there is an environment *)
Lemma readerT_lift_reflects (r0 : R) (M2 : MONAD) (X : Type) (a b : M2 X) :
ord (readerT_lift (R:=R) a) (readerT_lift (R:=R) b) -> ord a b.
Proof.
intro H.
exact (H r0).
Qed.

Theorem reader_conservative2 (r0 : R) [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree F2 X),
prec (AxR (R:=R)) Ax2 (commuting (reader_effect R) F2)
  (inj2 (reader_effect R) F2 X u) (inj2 (reader_effect R) F2 X u') <->
prec2 Ax2 u u'.
Proof.
intros HA H2.
apply (@conservative2_lift _ _ (AxR (R:=R)) Ax2 (commuting (reader_effect R) F2) M2 _
  den2 (den_reader R den2) (readerT_lift_mmor M2 R)).
- exact (@reader_S R F2 Ax2 M2 den2 H2).
- exact (@readerT_lift_reflects r0 M2).
- exact (den_inj2 R den2).
- exact HA.
Qed.

(* A3: the reader transformer applied to a morphism *)
Section Map.

Variables MA MB : MONAD.

Variable phi : MONAD_MORPHISM MA MB.

Definition readerT_map (X : Type) (m : readerT_monad MA R X) : readerT_monad MB R X :=
fun r => phi _ (m r).

Arguments readerT_map [X] m _.

Lemma readerT_map_is_continuous (X : Type) : is_continuous (@readerT_map X).
Proof.
apply (exp_pointwise_continuous (C := MB X)).
intro r.
exact (comp_is_continuous _ _ (mmor_continuous phi _) (apply_exp_cont (B := MA X) r)).
Qed.

Lemma readerT_map_strict (X : Type) : readerT_map (bot : readerT_monad MA R X) = bot.
Proof.
extensionality r.
exact (mmor_strict phi _).
Qed.

Lemma readerT_map_ret (X : Type) (x : X) :
readerT_map (ret (readerT_monad MA R) x) = ret (readerT_monad MB R) x.
Proof.
extensionality r.
exact (mmor_ret phi x).
Qed.

Lemma readerT_map_bind (X Y : Type) (m : readerT_monad MA R X)
  (f : X -> readerT_monad MA R Y) :
readerT_map (do x <- m; f x) = do x <- readerT_map m; readerT_map (f x).
Proof.
extensionality r.
apply (mmor_bind phi).
Qed.

Definition readerT_map_mmor : MONAD_MORPHISM (readerT_monad MA R) (readerT_monad MB R) := {|
  mmor := readerT_map;
  mmor_continuous := readerT_map_is_continuous;
  mmor_strict := readerT_map_strict;
  mmor_ret := readerT_map_ret;
  mmor_bind := readerT_map_bind
|}.

Lemma readerT_map_reflects :
(forall X (a b : MA X), ord (phi X a) (phi X b) -> ord a b) ->
forall X (a b : readerT_monad MA R X), ord (readerT_map a) (readerT_map b) -> ord a b.
Proof.
intros Hr X a b H r.
apply Hr, (H r).
Qed.

(* by uniqueness: the denotation in the image monad is the image of the denotation *)
Lemma denote_reader_map (X : Type) (u : itree (reader_effect R) X) :
denote_reader_mmor R MB X u = readerT_map (denote_reader_mmor R MA X u).
Proof.
apply (mmor_trigger_unique (denote_reader_mmor R MB)
  (mmor_comp readerT_map_mmor (denote_reader_mmor R MA))).
intros Y o.
destruct o.
change (trigger Ask) with (fask R).
rewrite (denote_fask R MB).
cbn [mmor mmor_comp readerT_map_mmor comp].
rewrite (denote_fask R MA).
extensionality r.
unfold readerT_map, ask.
symmetry.
exact (mmor_ret phi r).
Qed.

End Map.

Arguments readerT_map [MA MB] phi [X] m _.
Arguments readerT_map_mmor [MA MB] phi.

Theorem reader_conservative1 [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
separates M2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree (reader_effect R) X),
prec (AxR (R:=R)) Ax2 (commuting (reader_effect R) F2)
  (inj1 (reader_effect R) F2 X u) (inj1 (reader_effect R) F2 X u') <->
gprec (instances (fun Y m => m) (AxR (R:=R))) u u'.
Proof.
intros Hsep H2.
apply (@conservative1_transfer _ _ (AxR (R:=R)) Ax2 (commuting (reader_effect R) F2)
  (commuting (reader_effect R) no_effect) _ _
  (den_reader R den0) (den_reader R den2) (readerT_map_mmor (phi0 M2))).
- exact (@reader_S R F2 Ax2 M2 den2 H2).
- intros a (A & B & o1 & o2 & _).
  destruct o2.
- exact (reader_complete R no_effect_A no_effect_sound).
- exact (@readerT_map_reflects _ _ (phi0 M2) (@phi0_reflects M2 Hsep)).
- intros X u.
  rewrite (den_inj1 R den2), (den_inj1 R den0).
  apply denote_reader_map.
Qed.

End ConsReader.
