From General Require Export Conservative Exceptions Reader Writer StateProb.

Local Close Scope nat_scope.

(* each first effect alone: the combination with the effect without operations *)

Theorem exc_alone_complete (Exc : Type) :
General.Setting.completeness (AxE (Exc:=Exc)) Ax0 (@no_axioms12 Exc no_effect) (den_exc Exc den0).
Proof.
apply exc_complete.
- exact no_effect_A.
- exact no_effect_sound.
Qed.

Theorem reader_alone_complete (R : Type) :
General.Setting.completeness (AxR (R:=R)) Ax0 (commuting (reader_effect R) no_effect)
  (den_reader R den0).
Proof.
apply reader_complete.
- exact no_effect_A.
- exact no_effect_sound.
Qed.

Theorem writer_alone_complete (W : monoid) :
General.Setting.completeness (AxW W) Ax0 (commuting (writer_effect W) no_effect)
  (den_writer W den0).
Proof.
apply writer_complete.
- exact no_effect_A.
- exact no_effect_sound.
Qed.

(* no commuting equation with the effect without operations *)
Lemma no_commuting (F1 : Type -> Type) (a : axiom (F1 + no_effect)) :
~ commuting F1 no_effect a.
Proof.
intros (A & B & o1 & o2 & _).
destruct o2.
Qed.

(* each first effect alone, with its own precongruence on its own trees *)

Theorem state_single_complete (S : Type) :
complete (instances (fun Y m => m) (AxS (S:=S)))
  (mmor_comp (den_state S den0) (itree_in_left_mmor (stateT_effect S) no_effect)).
Proof.
exact (alone_complete (AxS (S:=S)) (commuting (stateT_effect S) no_effect)
  (@no_commuting _) (den_state S den0) (state_alone_complete S)).
Qed.

Theorem exc_single_complete (Exc : Type) :
complete (instances (fun Y m => m) (AxE (Exc:=Exc)))
  (mmor_comp (den_exc Exc den0) (itree_in_left_mmor (exc_effect Exc) no_effect)).
Proof.
exact (alone_complete (AxE (Exc:=Exc)) (@no_axioms12 Exc no_effect)
  (fun a (H : @no_axioms12 Exc no_effect a) => H) (den_exc Exc den0) (exc_alone_complete Exc)).
Qed.

Theorem reader_single_complete (R : Type) :
complete (instances (fun Y m => m) (AxR (R:=R)))
  (mmor_comp (den_reader R den0) (itree_in_left_mmor (reader_effect R) no_effect)).
Proof.
exact (alone_complete (AxR (R:=R)) (commuting (reader_effect R) no_effect)
  (@no_commuting _) (den_reader R den0) (reader_alone_complete R)).
Qed.

Theorem writer_single_complete (W : monoid) :
complete (instances (fun Y m => m) (AxW W))
  (mmor_comp (den_writer W den0) (itree_in_left_mmor (writer_effect W) no_effect)).
Proof.
exact (alone_complete (AxW W) (commuting (writer_effect W) no_effect)
  (@no_commuting _) (den_writer W den0) (writer_alone_complete W)).
Qed.

(* a monad morphism below c on the approximations of a least fixpoint is below c on it *)
Lemma mmor_ffix_le [G : Type -> Type] [M : MONAD]
  (theta : MONAD_MORPHISM (itree_monad G) M) (X : Type)
  (f : itree_monad G X -> itree_monad G X) (c : M X) :
is_monotonic f -> (forall n, ord (theta X (iterate n bot f)) c) ->
ord (theta X (ffix f)) c.
Proof.
intros Hm H.
unfold ffix.
destruct (mmor_continuous theta X (iterate_directed f Hm)) as [Hd Heq].
rewrite Heq.
apply (lub_is_lub _ Hd).
intros y [d [[n ->] ->]].
apply H.
Qed.
