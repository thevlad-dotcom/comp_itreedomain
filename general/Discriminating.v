From General Require Import Consequences ProbComplete Nondet State Exceptions Reader Writer.
From General Require Import StateAlone StateProb StateProbE2 ExcStateProb StateExcProb.

Local Close Scope nat_scope.

(* A1: the standard models of the development are the most discriminating ones *)

(* the completeness of a combination gives the completeness of its precongruence *)
Lemma completeness_complete [F1 F2 : Type -> Type] [M : MONAD]
  (Ax1 : axiom F1 -> Prop) (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop)
  (den : MONAD_MORPHISM (itree_monad (F1 + F2)) M) :
completeness Ax1 Ax2 Ax12 den -> complete (comb_inst Ax1 Ax2 Ax12) den.
Proof.
intros Hc X m m'.
apply Hc.
Qed.

(* for a single effect: every model of the axioms identifies at least what the standard one does *)
Lemma effect_most_discriminating [G : Type -> Type] [M0 M : MONAD] (Ax : axiom G -> Prop)
  (den : MONAD_MORPHISM (itree_monad G) M0) (theta : MONAD_MORPHISM (itree_monad G) M) :
complete (instances (fun Y m => m) Ax) den -> (forall a, Ax a -> axiom_sound theta a) ->
forall X (m m' : itree G X), ord (den X m) (den X m') -> ord (theta X m) (theta X m').
Proof.
intros Hc Hs.
exact (@most_discriminating G M0 M _ den theta Hc (instances_sound theta Ax Hs)).
Qed.

(* for a combination *)
Lemma comb_most_discriminating [F1 F2 : Type -> Type] [M0 M : MONAD]
  (Ax1 : axiom F1 -> Prop) (Ax2 : axiom F2 -> Prop) (Ax12 : axiom (F1 + F2) -> Prop)
  (den : MONAD_MORPHISM (itree_monad (F1 + F2)) M0)
  (theta : MONAD_MORPHISM (itree_monad (F1 + F2)) M) :
completeness Ax1 Ax2 Ax12 den -> inst_sound theta (comb_inst Ax1 Ax2 Ax12) ->
forall X (m m' : itree (F1 + F2) X), ord (den X m) (den X m') -> ord (theta X m) (theta X m').
Proof.
intros Hc.
exact (@most_discriminating (F1 + F2) M0 M _ den theta
  (@completeness_complete F1 F2 M0 Ax1 Ax2 Ax12 den Hc)).
Qed.

(* Probability *)
Corollary prob_most_discriminating [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad prob_effect) M) :
(forall a, AxP a -> axiom_sound theta a) ->
forall X (m m' : itree prob_effect X),
ord (denote_prob_mmor X m) (denote_prob_mmor X m') -> ord (theta X m) (theta X m').
Proof.
exact (@effect_most_discriminating _ _ M AxP denote_prob_mmor theta probability_complete).
Qed.

(* Nondeterminism *)
Corollary nondet_most_discriminating [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad nondet_effect) M) :
(forall a, AxN a -> axiom_sound theta a) ->
forall X (m m' : itree nondet_effect X),
ord (den_nondet X m) (den_nondet X m') -> ord (theta X m) (theta X m').
Proof.
exact (@effect_most_discriminating _ _ M AxN den_nondet theta nondet_A).
Qed.

(* State over any complete E2 *)
Corollary state_most_discriminating (S : Type) [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall [M : MONAD] (theta : MONAD_MORPHISM (itree_monad (stateT_effect S + F2)) M),
inst_sound theta (comb_inst (AxS (S:=S)) Ax2 (commuting (stateT_effect S) F2)) ->
forall X (m m' : itree (stateT_effect S + F2) X),
ord (den_state S den2 X m) (den_state S den2 X m') -> ord (theta X m) (theta X m').
Proof.
intros HA H2 M theta.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (@state_complete S F2 Ax2 M2 den2 HA H2)).
Qed.

(* Exceptions over any complete E2 *)
Corollary exc_most_discriminating (Exc : Type) [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall [M : MONAD] (theta : MONAD_MORPHISM (itree_monad (exc_effect Exc + F2)) M),
inst_sound theta (comb_inst (AxE (Exc:=Exc)) Ax2 (@no_axioms12 Exc F2)) ->
forall X (m m' : itree (exc_effect Exc + F2) X),
ord (den_exc Exc den2 X m) (den_exc Exc den2 X m') -> ord (theta X m) (theta X m').
Proof.
intros HA H2 M theta.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (@exc_complete Exc F2 Ax2 M2 den2 HA H2)).
Qed.

(* Reader over any complete E2 *)
Corollary reader_most_discriminating (R : Type) [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall [M : MONAD] (theta : MONAD_MORPHISM (itree_monad (reader_effect R + F2)) M),
inst_sound theta (comb_inst (AxR (R:=R)) Ax2 (commuting (reader_effect R) F2)) ->
forall X (m m' : itree (reader_effect R + F2) X),
ord (den_reader R den2 X m) (den_reader R den2 X m') -> ord (theta X m) (theta X m').
Proof.
intros HA H2 M theta.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (@reader_complete R F2 Ax2 M2 den2 HA H2)).
Qed.

(* Writer over any complete E2 *)
Corollary writer_most_discriminating (W : monoid) [F2 : Type -> Type] (Ax2 : axiom F2 -> Prop)
  [M2 : MONAD] (den2 : MONAD_MORPHISM (itree_monad F2) M2) :
hyp_A Ax2 den2 -> (forall a, Ax2 a -> axiom_sound den2 a) ->
forall [M : MONAD] (theta : MONAD_MORPHISM (itree_monad (writer_effect W + F2)) M),
inst_sound theta (comb_inst (AxW W) Ax2 (commuting (writer_effect W) F2)) ->
forall X (m m' : itree (writer_effect W + F2) X),
ord (den_writer W den2 X m) (den_writer W den2 X m') -> ord (theta X m) (theta X m').
Proof.
intros HA H2 M theta.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (@writer_complete W F2 Ax2 M2 den2 HA H2)).
Qed.

(* State alone *)
Corollary state_alone_most_discriminating (S : Type) [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad (stateT_effect S + no_effect)) M) :
inst_sound theta (comb_inst (AxS (S:=S)) Ax0 (commuting (stateT_effect S) no_effect)) ->
forall X (m m' : itree (stateT_effect S + no_effect) X),
ord (den_state S den0 X m) (den_state S den0 X m') -> ord (theta X m) (theta X m').
Proof.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (state_alone_complete S)).
Qed.

(* State + Probability *)
Corollary state_prob_most_discriminating (S : Type) [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad (stateT_effect S + prob_effect)) M) :
inst_sound theta (comb_inst (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)) ->
forall X (m m' : itree (stateT_effect S + prob_effect) X),
ord (den_state S denote_prob_mmor X m) (den_state S denote_prob_mmor X m') ->
ord (theta X m) (theta X m').
Proof.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (state_prob_complete S)).
Qed.

(* Exceptions over (State + Probability) *)
Corollary exc_state_prob_most_discriminating (Exc S : Type) [M : MONAD]
  (theta : MONAD_MORPHISM
     (itree_monad (exc_effect Exc + (stateT_effect S + prob_effect)%monad)%monad) M) :
inst_sound theta (comb_inst (AxE (Exc:=Exc)) (@AxSP S)
  (@no_axioms12 Exc (stateT_effect S + prob_effect)%monad)) ->
forall X (m m' : itree (exc_effect Exc + (stateT_effect S + prob_effect)%monad)%monad X),
ord (den_exc Exc (den_SP S) X m) (den_exc Exc (den_SP S) X m') ->
ord (theta X m) (theta X m').
Proof.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (exc_state_prob_complete Exc S)).
Qed.

(* Exceptions + Probability *)
Corollary exc_prob_most_discriminating (Exc : Type) [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad (exc_effect Exc + prob_effect)) M) :
inst_sound theta (comb_inst (AxE (Exc:=Exc)) AxP (@no_axioms12 Exc prob_effect)) ->
forall X (m m' : itree (exc_effect Exc + prob_effect) X),
ord (den_EP Exc X m) (den_EP Exc X m') -> ord (theta X m) (theta X m').
Proof.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (exc_prob_complete Exc)).
Qed.

(* State over (Exceptions + Probability) *)
Corollary state_exc_prob_most_discriminating (Exc S : Type) [M : MONAD]
  (theta : MONAD_MORPHISM
     (itree_monad (stateT_effect S + (exc_effect Exc + prob_effect)%monad)%monad) M) :
inst_sound theta (comb_inst (AxS (S:=S)) (AxEP (Exc:=Exc))
  (commuting (stateT_effect S) (exc_effect Exc + prob_effect))) ->
forall X (m m' : itree (stateT_effect S + (exc_effect Exc + prob_effect)%monad)%monad X),
ord (den_state S (den_EP Exc) X m) (den_state S (den_EP Exc) X m') ->
ord (theta X m) (theta X m').
Proof.
exact (@comb_most_discriminating _ _ _ M _ _ _ _ theta (state_exc_prob_complete Exc S)).
Qed.
