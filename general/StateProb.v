From General Require Export State ProbComplete.

(* State + Probability: the corollary of State over any E2 *)
Section StateProb.

Variable S : Type.

(* the corollary *)
Theorem state_prob_complete :
General.Setting.completeness (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)
  (den_state S denote_prob_mmor).
Proof.
exact (state_complete S probability_complete AxP_sound).
Qed.

End StateProb.
