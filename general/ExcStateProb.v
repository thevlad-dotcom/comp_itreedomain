From General Require Export Exceptions StateProbE2.

(* Exceptions over (State + Probability) is complete *)
Theorem exc_state_prob_complete (Exc S : Type) :
completeness (AxE (Exc:=Exc)) (@AxSP S)
  (@no_axioms12 Exc (stateT_effect S + prob_effect)%monad)
  (den_exc Exc (den_SP S)).
Proof.
apply exc_complete.
- exact (@state_prob_A S).
- exact (@state_prob_axioms_sound S).
Qed.
