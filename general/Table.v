From General Require Export Alone Free Nondet StateProbE2 StateExcProb.

Local Close Scope nat_scope.

(* each first effect combined with each second effect is complete *)

Corollary state_free_complete (S : Type) (F2 : Type -> Type) :
General.Setting.completeness (AxS (S:=S)) (@AxF F2)
  (commuting (stateT_effect S) F2)
  (den_state S (denF F2)).
Proof.
exact (@state_complete S _ _ _ _ (free_A F2) (@free_sound F2)).
Qed.

Corollary state_nondet_complete (S : Type) :
General.Setting.completeness (AxS (S:=S)) AxN
  (commuting (stateT_effect S) nondet_effect)
  (den_state S den_nondet).
Proof.
exact (@state_complete S _ _ _ _ nondet_A nondet_sound).
Qed.

Corollary state_state_prob_complete (S : Type) (S2 : Type) :
General.Setting.completeness (AxS (S:=S)) (@AxSP S2)
  (commuting (stateT_effect S) (stateT_effect S2 + prob_effect)%monad)
  (den_state S (den_SP S2)).
Proof.
exact (@state_complete S _ _ _ _ (@state_prob_A S2) (@state_prob_axioms_sound S2)).
Qed.

Corollary exc_free_complete (Exc : Type) (F2 : Type -> Type) :
General.Setting.completeness (AxE (Exc:=Exc)) (@AxF F2)
  (@no_axioms12 Exc F2)
  (den_exc Exc (denF F2)).
Proof.
exact (@exc_complete Exc _ _ _ _ (free_A F2) (@free_sound F2)).
Qed.

Corollary exc_nondet_complete (Exc : Type) :
General.Setting.completeness (AxE (Exc:=Exc)) AxN
  (@no_axioms12 Exc nondet_effect)
  (den_exc Exc den_nondet).
Proof.
exact (@exc_complete Exc _ _ _ _ nondet_A nondet_sound).
Qed.

Corollary exc_exc_prob_complete (Exc : Type) (Exc2 : Type) :
General.Setting.completeness (AxE (Exc:=Exc)) (@AxEP Exc2)
  (@no_axioms12 Exc (exc_effect Exc2 + prob_effect)%monad)
  (den_exc Exc (den_EP Exc2)).
Proof.
exact (@exc_complete Exc _ _ _ _ (@exc_prob_A Exc2) (@exc_prob_axioms_sound Exc2)).
Qed.

Corollary reader_free_complete (R : Type) (F2 : Type -> Type) :
General.Setting.completeness (AxR (R:=R)) (@AxF F2)
  (commuting (reader_effect R) F2)
  (den_reader R (denF F2)).
Proof.
exact (@reader_complete R _ _ _ _ (free_A F2) (@free_sound F2)).
Qed.

Corollary reader_nondet_complete (R : Type) :
General.Setting.completeness (AxR (R:=R)) AxN
  (commuting (reader_effect R) nondet_effect)
  (den_reader R den_nondet).
Proof.
exact (@reader_complete R _ _ _ _ nondet_A nondet_sound).
Qed.

Corollary reader_prob_complete (R : Type) :
General.Setting.completeness (AxR (R:=R)) AxP
  (commuting (reader_effect R) prob_effect)
  (den_reader R denote_prob_mmor).
Proof.
exact (@reader_complete R _ _ _ _ probability_complete AxP_sound).
Qed.

Corollary reader_state_prob_complete (R : Type) (S2 : Type) :
General.Setting.completeness (AxR (R:=R)) (@AxSP S2)
  (commuting (reader_effect R) (stateT_effect S2 + prob_effect)%monad)
  (den_reader R (den_SP S2)).
Proof.
exact (@reader_complete R _ _ _ _ (@state_prob_A S2) (@state_prob_axioms_sound S2)).
Qed.

Corollary reader_exc_prob_complete (R : Type) (Exc2 : Type) :
General.Setting.completeness (AxR (R:=R)) (@AxEP Exc2)
  (commuting (reader_effect R) (exc_effect Exc2 + prob_effect)%monad)
  (den_reader R (den_EP Exc2)).
Proof.
exact (@reader_complete R _ _ _ _ (@exc_prob_A Exc2) (@exc_prob_axioms_sound Exc2)).
Qed.

Corollary writer_free_complete (W : monoid) (F2 : Type -> Type) :
General.Setting.completeness (AxW W) (@AxF F2)
  (commuting (writer_effect W) F2)
  (den_writer W (denF F2)).
Proof.
exact (@writer_complete W _ _ _ _ (free_A F2) (@free_sound F2)).
Qed.

Corollary writer_nondet_complete (W : monoid) :
General.Setting.completeness (AxW W) AxN
  (commuting (writer_effect W) nondet_effect)
  (den_writer W den_nondet).
Proof.
exact (@writer_complete W _ _ _ _ nondet_A nondet_sound).
Qed.

Corollary writer_prob_complete (W : monoid) :
General.Setting.completeness (AxW W) AxP
  (commuting (writer_effect W) prob_effect)
  (den_writer W denote_prob_mmor).
Proof.
exact (@writer_complete W _ _ _ _ probability_complete AxP_sound).
Qed.

Corollary writer_state_prob_complete (W : monoid) (S2 : Type) :
General.Setting.completeness (AxW W) (@AxSP S2)
  (commuting (writer_effect W) (stateT_effect S2 + prob_effect)%monad)
  (den_writer W (den_SP S2)).
Proof.
exact (@writer_complete W _ _ _ _ (@state_prob_A S2) (@state_prob_axioms_sound S2)).
Qed.

Corollary writer_exc_prob_complete (W : monoid) (Exc2 : Type) :
General.Setting.completeness (AxW W) (@AxEP Exc2)
  (commuting (writer_effect W) (exc_effect Exc2 + prob_effect)%monad)
  (den_writer W (den_EP Exc2)).
Proof.
exact (@writer_complete W _ _ _ _ (@exc_prob_A Exc2) (@exc_prob_axioms_sound Exc2)).
Qed.
