From Stdlib Require Import FunctionalExtensionality.
From General Require Import ExceptT.
From General Require Export Conservative State.

Local Close Scope nat_scope.

(* State over any E2 is conservative over E2 (A2) and over State (A3) *)
Section ConsState.

Variable S : Type.

(* A2: the lift reflects the order, when there is a state *)
Lemma stateT_lift_reflects (s0 : S) (M2 : MONAD) (X : Type) (a b : M2 X) :
ord (stateT_lift (S:=S) a) (stateT_lift (S:=S) b) -> ord a b.
Proof.
intro H.
assert (Hback : forall c : M2 X, c = do p <- stateT_lift (S:=S) c s0; ret M2 (fst p)).
{ intro c.
  unfold stateT_lift.
  rewrite bind_assoc.
  transitivity (do x <- c; ret M2 x); [symmetry; apply ret_right | ].
  f_equal.
  extensionality x.
  rewrite ret_left.
  reflexivity. }
rewrite (Hback a), (Hback b).
apply bind_mono; [exact (H s0) | intro p; apply refl].
Qed.

Theorem state_conservative2 (s0 : S) [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree F2 X),
prec (AxS (S:=S)) Ax2 (commuting (stateT_effect S) F2)
  (inj2 (stateT_effect S) F2 X u) (inj2 (stateT_effect S) F2 X u') <->
prec2 Ax2 u u'.
Proof.
intros HA H2.
apply (@conservative2_lift _ _ (AxS (S:=S)) Ax2 (commuting (stateT_effect S) F2) M2 _
  den2 (den_state S den2) (stateT_lift_mmor S M2)).
- exact (@state_S S F2 Ax2 M2 den2 H2).
- exact (@stateT_lift_reflects s0 M2).
- exact (den_inj2 S den2).
- exact HA.
Qed.

(* A3: the state transformer applied to a morphism *)
Section Map.

Variables MA MB : MONAD.

Variable phi : MONAD_MORPHISM MA MB.

Definition stateT_map (X : Type) (m : stateT_monad S MA X) : stateT_monad S MB X :=
fun s => phi _ (m s).

Lemma stateT_map_is_continuous (X : Type) : is_continuous (@stateT_map X).
Proof.
apply (exp_pointwise_continuous (C := MB (X * S)%type)).
intro s.
exact (comp_is_continuous _ _ (mmor_continuous phi _)
  (apply_exp_cont (B := MA (X * S)%type) s)).
Qed.

Lemma stateT_map_strict (X : Type) : stateT_map (bot : stateT_monad S MA X) = bot.
Proof.
extensionality s.
exact (mmor_strict phi _).
Qed.

Lemma stateT_map_ret (X : Type) (x : X) :
stateT_map (ret (stateT_monad S MA) x) = ret (stateT_monad S MB) x.
Proof.
extensionality s.
exact (mmor_ret phi (x, s)).
Qed.

Lemma stateT_map_bind (X Y : Type) (m : stateT_monad S MA X)
  (f : X -> stateT_monad S MA Y) :
stateT_map (do x <- m; f x) = do x <- stateT_map m; stateT_map (f x).
Proof.
extensionality s.
apply (mmor_bind phi).
Qed.

Definition stateT_map_mmor : MONAD_MORPHISM (stateT_monad S MA) (stateT_monad S MB) := {|
  mmor := stateT_map;
  mmor_continuous := stateT_map_is_continuous;
  mmor_strict := stateT_map_strict;
  mmor_ret := stateT_map_ret;
  mmor_bind := stateT_map_bind
|}.

Lemma stateT_map_reflects :
(forall X (a b : MA X), ord (phi X a) (phi X b) -> ord a b) ->
forall X (a b : stateT_monad S MA X), ord (stateT_map a) (stateT_map b) -> ord a b.
Proof.
intros Hr X a b H s.
apply Hr, (H s).
Qed.

(* by uniqueness: the denotation in the image monad is the image of the denotation *)
Lemma denote_stateT_map (X : Type) (u : itree (stateT_effect S) X) :
denote_stateT MB u = stateT_map (denote_stateT MA u).
Proof.
apply (mmor_trigger_unique (denote_stateT_mmor S MB)
  (mmor_comp stateT_map_mmor (denote_stateT_mmor S MA))).
intros Y o.
cbn [mmor mmor_comp stateT_map_mmor denote_stateT_mmor denote_monad_mmor comp].
unfold trigger.
rewrite !denote_monad_impure.
extensionality s.
unfold stateT_map.
destruct o; cbn [denote_stateT_effect]; rewrite !denote_monad_fret; cbn [ret stateT_monad];
 unfold stateT_ret; symmetry; apply (mmor_ret phi).
Qed.

End Map.

Arguments stateT_map [MA MB] phi [X] m _.
Arguments stateT_map_mmor [MA MB] phi.

Theorem state_conservative1 [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
separates M2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall X (u u' : itree (stateT_effect S) X),
prec (AxS (S:=S)) Ax2 (commuting (stateT_effect S) F2)
  (inj1 (stateT_effect S) F2 X u) (inj1 (stateT_effect S) F2 X u') <->
gprec (instances (fun Y m => m) (AxS (S:=S))) u u'.
Proof.
intros Hsep H2.
apply (@conservative1_transfer _ _ (AxS (S:=S)) Ax2 (commuting (stateT_effect S) F2)
  (commuting (stateT_effect S) no_effect) _ _
  (den_state S den0) (den_state S den2) (stateT_map_mmor (phi0 M2))).
- exact (@state_S S F2 Ax2 M2 den2 H2).
- intros a (A & B & o1 & o2 & _).
  destruct o2.
- exact (state_alone_complete S).
- exact (@stateT_map_reflects _ _ (phi0 M2) (@phi0_reflects M2 Hsep)).
- intros X u.
  rewrite (den_inj1 S den2), (den_inj1 S den0).
  apply denote_stateT_map.
Qed.

End ConsState.
