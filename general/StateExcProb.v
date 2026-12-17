From General Require Export Exceptions State ProbComplete Iterate.

(* Exceptions + Probability as one effect E2, and State over it *)
Section StateExcProb.

Variable Exc : Type.

Definition AxEP : axiom (exc_effect Exc + prob_effect)%monad -> Prop :=
comb_axioms (AxE (Exc:=Exc)) AxP (@no_axioms12 Exc prob_effect).

Definition den_EP := den_exc Exc denote_prob_mmor.

(* Exceptions over Probability is complete *)
Theorem exc_prob_complete :
completeness (AxE (Exc:=Exc)) AxP (@no_axioms12 Exc prob_effect) den_EP.
Proof.
apply exc_complete.
- exact probability_complete.
- exact AxP_sound.
Qed.

(* (A) for Exceptions + Probability as one effect *)
Theorem exc_prob_A : hyp_A AxEP den_EP.
Proof.
apply comb_A.
exact exc_prob_complete.
Qed.

(* its axioms are sound for every substitution *)
Theorem exc_prob_axioms_sound (a : axiom (exc_effect Exc + prob_effect)%monad) :
AxEP a -> axiom_sound den_EP a.
Proof.
apply (@comb_axioms_sound _ _ _ _ _ _ den_EP (denote_exc_mmor Exc prob_monad)
  (mmor_comp (exceptT_lift_mmor prob_monad Exc) denote_prob_mmor)
  (General.Exceptions.den_inj1 Exc denote_prob_mmor)
  (General.Exceptions.den_inj2 Exc denote_prob_mmor)).
- intros a1 [].
- intros a2 Ha2.
  exact (General.Exceptions.lift_axiom_sound Exc (AxP_sound Ha2)).
- intros a12 [].
Qed.

Variable S : Type.

(* State over (Exceptions + Probability) is complete *)
Theorem state_exc_prob_complete :
completeness (AxS (S:=S)) AxEP (commuting (stateT_effect S) (exc_effect Exc + prob_effect))
  (den_state S den_EP).
Proof.
apply state_complete.
- exact exc_prob_A.
- exact exc_prob_axioms_sound.
Qed.

End StateExcProb.
