From General Require Export StateProb Iterate.

(* State + Probability as one effect E2, with one set of axioms *)
Section StateProbE2.

Variable S : Type.

Definition AxSP : axiom (stateT_effect S + prob_effect)%monad -> Prop :=
comb_axioms (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect).

Definition den_SP := den_state S denote_prob_mmor.

(* (A) for State + Probability, from its completeness *)
Theorem state_prob_A : hyp_A AxSP den_SP.
Proof.
apply comb_A.
exact (state_prob_complete S).
Qed.

(* its axioms are sound for every substitution *)
Theorem state_prob_axioms_sound (a : axiom (stateT_effect S + prob_effect)%monad) :
AxSP a -> axiom_sound den_SP a.
Proof.
apply (@comb_axioms_sound _ _ _ _ _ _ den_SP (denote_stateT_mmor S prob_monad)
  (mmor_comp (stateT_lift_mmor S prob_monad) denote_prob_mmor)
  (den_inj1 S denote_prob_mmor) (den_inj2 S denote_prob_mmor)).
- intros a1 Ha1.
  exact (AxS_sound Ha1).
- intros a2 Ha2.
  exact (lift_axiom_sound (AxP_sound Ha2)).
- intros a12 Ha12.
  exact (comm_sound Ha12).
Qed.

End StateProbE2.
