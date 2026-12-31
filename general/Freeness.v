From Stdlib Require Import FunctionalExtensionality ProofIrrelevance.
From Itree Require Export Denote.
From General Require Export Soundness.

Local Close Scope nat_scope.

(* the trees over a signature F form the free CPO-valued monad on F *)
Section Freeness.

Variable F : Type -> Type.

Variable M : MONAD.

(* a family of generic effects of F in M *)
Variable g : forall Y, F Y -> M Y.

(* the handler of a family of generic effects *)
Definition gen_handler (X Y : Type) (fy : F Y) (k : Y -> M X) : M X :=
do y <- @g Y fy; k y.

Arguments gen_handler [X Y] fy k.

Lemma gen_handler_bind (X Y Z : Type) (fz : F Z) (m : Z -> M X) (f : X -> M Y) :
gen_handler fz (fun z => do x <- m z; f x) = do x <- gen_handler fz (fun z => m z); f x.
Proof.
unfold gen_handler.
symmetry.
apply bind_assoc.
Qed.

Lemma gen_handler_is_continuous (X Y : Type) (fy : F Y) :
@is_continuous (EXP_DCPO Y (M X)) (M X) (gen_handler fy).
Proof.
exact (@bind_continuous_snd M Y X (@g Y fy)).
Qed.

(* the denotation of the trees by the family *)
Definition gen_mmor : MONAD_MORPHISM (itree_monad F) M :=
denote_monad_mmor _ _ gen_handler
  (fun X Y Z fz m f => @gen_handler_bind X Y Z fz m f)
  gen_handler_is_continuous.

Lemma gen_mmor_trigger (Y : Type) (fy : F Y) : gen_mmor Y (trigger fy) = @g Y fy.
Proof.
unfold trigger.
cbn [mmor gen_mmor denote_monad_mmor].
rewrite denote_monad_impure.
unfold gen_handler.
transitivity (do y <- @g Y fy; ret M y); [ | apply ret_right].
f_equal.
extensionality y.
exact (mmor_ret gen_mmor y).
Qed.

End Freeness.

(* two morphisms with the same functions are equal *)
Lemma mmor_eq (M1 M2 : MONAD) (h h' : MONAD_MORPHISM M1 M2) :
(forall X (m : M1 X), h X m = h' X m) -> h = h'.
Proof.
destruct h as [h Hc Hs Hr Hb], h' as [h' Hc' Hs' Hr' Hb'].
cbn.
intro H.
assert (Hh : h = h').
{ extensionality X.
  extensionality m.
  apply H. }
subst h'.
f_equal; apply proof_irrelevance.
Qed.

(* freeness: each family of generic effects extends to exactly one morphism *)
Theorem freeness (F : Type -> Type) (M : MONAD) (g : forall Y, F Y -> M Y) :
exists! h : MONAD_MORPHISM (itree_monad F) M,
  forall Y (fy : F Y), h Y (trigger fy) = g Y fy.
Proof.
exists (@gen_mmor F M g).
split; [exact (@gen_mmor_trigger F M g) | ].
intros h Hh.
apply mmor_eq.
apply mmor_trigger_unique.
intros Y fy.
rewrite Hh.
apply gen_mmor_trigger.
Qed.
