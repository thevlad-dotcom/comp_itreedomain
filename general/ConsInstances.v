From General Require Import ConsState ConsExc ConsReader ConsWriter Separates.
From General Require Import ProbComplete Nondet StateProbE2 StateExcProb.
From Prob Require Import Prob.

Local Close Scope nat_scope.

(* A2 and A3 for the concrete combinations of the development *)

(* the effects as E2: complete, with sound axioms and a model that separates its returns *)

(* State + Probability *)
Corollary state_prob_conservative2 (S : Type) (s0 : S) (X : Type) (u u' : itree prob_effect X) :
prec (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)
  (inj2 (stateT_effect S) prob_effect X u) (inj2 (stateT_effect S) prob_effect X u') <->
prec2 AxP u u'.
Proof.
exact (state_conservative2 s0 probability_complete AxP_sound X u u').
Qed.

Corollary state_prob_conservative1 (S : Type) (X : Type) (u u' : itree (stateT_effect S) X) :
prec (AxS (S:=S)) AxP (commuting (stateT_effect S) prob_effect)
  (inj1 (stateT_effect S) prob_effect X u) (inj1 (stateT_effect S) prob_effect X u') <->
gprec (instances (fun Y m => m) (AxS (S:=S))) u u'.
Proof.
exact (state_conservative1 S AxP prob_separates AxP_sound X u u').
Qed.

(* State + Nondeterminism *)
Corollary state_nondet_conservative2 (S : Type) (s0 : S) (X : Type)
  (u u' : itree nondet_effect X) :
prec (AxS (S:=S)) AxN (commuting (stateT_effect S) nondet_effect)
  (inj2 (stateT_effect S) nondet_effect X u) (inj2 (stateT_effect S) nondet_effect X u') <->
prec2 AxN u u'.
Proof.
exact (state_conservative2 s0 nondet_A nondet_sound X u u').
Qed.

Corollary state_nondet_conservative1 (S : Type) (X : Type) (u u' : itree (stateT_effect S) X) :
prec (AxS (S:=S)) AxN (commuting (stateT_effect S) nondet_effect)
  (inj1 (stateT_effect S) nondet_effect X u) (inj1 (stateT_effect S) nondet_effect X u') <->
gprec (instances (fun Y m => m) (AxS (S:=S))) u u'.
Proof.
exact (state_conservative1 S AxN pset_separates nondet_sound X u u').
Qed.

(* Exceptions + Probability *)
Corollary exc_prob_conservative2 (Exc : Type) (X : Type) (u u' : itree prob_effect X) :
prec (AxE (Exc:=Exc)) AxP (no_axioms12 prob_effect)
  (inj2 (exc_effect Exc) prob_effect X u) (inj2 (exc_effect Exc) prob_effect X u') <->
prec2 AxP u u'.
Proof.
exact (exc_conservative2 Exc probability_complete AxP_sound X u u').
Qed.

Corollary exc_prob_conservative1 (Exc : Type) (X : Type) (u u' : itree (exc_effect Exc) X) :
prec (AxE (Exc:=Exc)) AxP (no_axioms12 prob_effect)
  (inj1 (exc_effect Exc) prob_effect X u) (inj1 (exc_effect Exc) prob_effect X u') <->
gprec (instances (fun Y m => m) (AxE (Exc:=Exc))) u u'.
Proof.
exact (exc_conservative1 Exc AxP prob_separates AxP_sound X u u').
Qed.

(* Exceptions + Nondeterminism *)
Corollary exc_nondet_conservative2 (Exc : Type) (X : Type) (u u' : itree nondet_effect X) :
prec (AxE (Exc:=Exc)) AxN (no_axioms12 nondet_effect)
  (inj2 (exc_effect Exc) nondet_effect X u) (inj2 (exc_effect Exc) nondet_effect X u') <->
prec2 AxN u u'.
Proof.
exact (exc_conservative2 Exc nondet_A nondet_sound X u u').
Qed.

Corollary exc_nondet_conservative1 (Exc : Type) (X : Type) (u u' : itree (exc_effect Exc) X) :
prec (AxE (Exc:=Exc)) AxN (no_axioms12 nondet_effect)
  (inj1 (exc_effect Exc) nondet_effect X u) (inj1 (exc_effect Exc) nondet_effect X u') <->
gprec (instances (fun Y m => m) (AxE (Exc:=Exc))) u u'.
Proof.
exact (exc_conservative1 Exc AxN pset_separates nondet_sound X u u').
Qed.

(* Reader + Probability *)
Corollary reader_prob_conservative2 (R : Type) (r0 : R) (X : Type)
  (u u' : itree prob_effect X) :
prec (AxR (R:=R)) AxP (commuting (reader_effect R) prob_effect)
  (inj2 (reader_effect R) prob_effect X u) (inj2 (reader_effect R) prob_effect X u') <->
prec2 AxP u u'.
Proof.
exact (reader_conservative2 r0 probability_complete AxP_sound X u u').
Qed.

Corollary reader_prob_conservative1 (R : Type) (X : Type) (u u' : itree (reader_effect R) X) :
prec (AxR (R:=R)) AxP (commuting (reader_effect R) prob_effect)
  (inj1 (reader_effect R) prob_effect X u) (inj1 (reader_effect R) prob_effect X u') <->
gprec (instances (fun Y m => m) (AxR (R:=R))) u u'.
Proof.
exact (reader_conservative1 R AxP prob_separates AxP_sound X u u').
Qed.

(* Reader + Nondeterminism *)
Corollary reader_nondet_conservative2 (R : Type) (r0 : R) (X : Type)
  (u u' : itree nondet_effect X) :
prec (AxR (R:=R)) AxN (commuting (reader_effect R) nondet_effect)
  (inj2 (reader_effect R) nondet_effect X u) (inj2 (reader_effect R) nondet_effect X u') <->
prec2 AxN u u'.
Proof.
exact (reader_conservative2 r0 nondet_A nondet_sound X u u').
Qed.

Corollary reader_nondet_conservative1 (R : Type) (X : Type) (u u' : itree (reader_effect R) X) :
prec (AxR (R:=R)) AxN (commuting (reader_effect R) nondet_effect)
  (inj1 (reader_effect R) nondet_effect X u) (inj1 (reader_effect R) nondet_effect X u') <->
gprec (instances (fun Y m => m) (AxR (R:=R))) u u'.
Proof.
exact (reader_conservative1 R AxN pset_separates nondet_sound X u u').
Qed.

(* Writer + Probability *)
Corollary writer_prob_conservative2 (W : monoid) (X : Type) (u u' : itree prob_effect X) :
prec (AxW W) AxP (commuting (writer_effect W) prob_effect)
  (inj2 (writer_effect W) prob_effect X u) (inj2 (writer_effect W) prob_effect X u') <->
prec2 AxP u u'.
Proof.
exact (writer_conservative2 W probability_complete AxP_sound X u u').
Qed.

Corollary writer_prob_conservative1 (W : monoid) (X : Type) (u u' : itree (writer_effect W) X) :
prec (AxW W) AxP (commuting (writer_effect W) prob_effect)
  (inj1 (writer_effect W) prob_effect X u) (inj1 (writer_effect W) prob_effect X u') <->
gprec (instances (fun Y m => m) (AxW W)) u u'.
Proof.
exact (writer_conservative1 W AxP prob_separates AxP_sound X u u').
Qed.

(* Writer + Nondeterminism *)
Corollary writer_nondet_conservative2 (W : monoid) (X : Type) (u u' : itree nondet_effect X) :
prec (AxW W) AxN (commuting (writer_effect W) nondet_effect)
  (inj2 (writer_effect W) nondet_effect X u) (inj2 (writer_effect W) nondet_effect X u') <->
prec2 AxN u u'.
Proof.
exact (writer_conservative2 W nondet_A nondet_sound X u u').
Qed.

Corollary writer_nondet_conservative1 (W : monoid) (X : Type)
  (u u' : itree (writer_effect W) X) :
prec (AxW W) AxN (commuting (writer_effect W) nondet_effect)
  (inj1 (writer_effect W) nondet_effect X u) (inj1 (writer_effect W) nondet_effect X u') <->
gprec (instances (fun Y m => m) (AxW W)) u u'.
Proof.
exact (writer_conservative1 W AxN pset_separates nondet_sound X u u').
Qed.

(* Exceptions over (State + Probability) *)
Corollary exc_state_prob_conservative2 (Exc S : Type) (X : Type)
  (u u' : itree (stateT_effect S + prob_effect) X) :
prec (AxE (Exc:=Exc)) (AxSP (S:=S)) (no_axioms12 (stateT_effect S + prob_effect))
  (inj2 (exc_effect Exc) _ X u) (inj2 (exc_effect Exc) _ X u') <->
prec2 (AxSP (S:=S)) u u'.
Proof.
exact (exc_conservative2 Exc (@state_prob_A S)
  (@state_prob_axioms_sound S) X u u').
Qed.

Corollary exc_state_prob_conservative1 (Exc S : Type) (s0 : S) (X : Type)
  (u u' : itree (exc_effect Exc) X) :
prec (AxE (Exc:=Exc)) (AxSP (S:=S)) (no_axioms12 (stateT_effect S + prob_effect))
  (inj1 (exc_effect Exc) _ X u) (inj1 (exc_effect Exc) _ X u') <->
gprec (instances (fun Y m => m) (AxE (Exc:=Exc))) u u'.
Proof.
exact (exc_conservative1 Exc (AxSP (S:=S))
  (stateT_separates s0 prob_separates) (@state_prob_axioms_sound S) X u u').
Qed.

(* State over (Exceptions + Probability) *)
Corollary state_exc_prob_conservative2 (Exc S : Type) (s0 : S) (X : Type)
  (u u' : itree (exc_effect Exc + prob_effect) X) :
prec (AxS (S:=S)) (AxEP (Exc:=Exc)) (commuting (stateT_effect S) (exc_effect Exc + prob_effect))
  (inj2 (stateT_effect S) _ X u) (inj2 (stateT_effect S) _ X u') <->
prec2 (AxEP (Exc:=Exc)) u u'.
Proof.
exact (state_conservative2 s0 (@exc_prob_A Exc)
  (@exc_prob_axioms_sound Exc) X u u').
Qed.

Corollary state_exc_prob_conservative1 (Exc S : Type) (X : Type)
  (u u' : itree (stateT_effect S) X) :
prec (AxS (S:=S)) (AxEP (Exc:=Exc)) (commuting (stateT_effect S) (exc_effect Exc + prob_effect))
  (inj1 (stateT_effect S) _ X u) (inj1 (stateT_effect S) _ X u') <->
gprec (instances (fun Y m => m) (AxS (S:=S))) u u'.
Proof.
exact (state_conservative1 S (AxEP (Exc:=Exc))
  (exceptT_separates Exc prob_separates) (@exc_prob_axioms_sound Exc) X u u').
Qed.
