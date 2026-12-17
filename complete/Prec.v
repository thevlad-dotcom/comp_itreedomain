From Prob Require Export WithState.

Local Open Scope R_scope.

Section Prec.

Variable S : Type.

(* the signature of state and probability *)
Definition E : Type -> Type := fun X => (stateT_effect S X + prob_effect X)%type.

(* trees with values in X *)
Definition T (X : Type) : CPO := itree_monad E X.

Definition pget : T S := itree_in_left prob_effect (@fget S).

Definition pput (s : S) : T unit := itree_in_left prob_effect (fput s).

Definition pflip (p : Bounded 0 1) : T bool :=
itree_in_right (stateT_effect S) (fflip p).

(* x +_p y *)
Definition choice [X : Type] (p : Bounded 0 1) (x y : T X) : T X :=
do b <- pflip p; if b then x else y.

(* the pairs of rule (Ax) *)
Inductive ax : forall [X : Type], T X -> T X -> Prop :=
| ax_S1 : forall s t, ax (pput s;; pput t) (pput t)
| ax_S2 : forall s, ax (pput s;; pget) (pput s;; ret _ s)
| ax_S3 : ax (do s <- pget; pput s) (ret _ tt)
| ax_S4 : forall X (f : S -> S -> T X),
  ax (do s <- pget; do t <- pget; f s t) (do s <- pget; f s s)
| ax_S5 : forall X s, ax (pput s;; (bot : T X)) bot
| ax_B1 : forall X (x y : T X), ax (choice pr_1 x y) x
| ax_B2 : forall X p (x : T X), ax (choice p x x) x
| ax_SC : forall X p (x y : T X), ax (choice p x y) (choice (pr_opp p) y x)
| ax_SA : forall X (p r q : Bounded 0 1) (x y z : T X),
  p < 1 -> r < 1 -> q * (1 - p * r) = r - p * r ->
  ax (choice r (choice p x y) z) (choice (pr_mult p r) x (choice q y z))
| ax_C1 : forall p,
  ax (do b <- pflip p; do s <- pget; ret _ (b, s))
     (do s <- pget; do b <- pflip p; ret _ (b, s))
| ax_C2 : forall p s,
  ax (do b <- pflip p; pput s;; ret _ b) (pput s;; pflip p).

(* the precongruence of Definition 1 *)
Inductive prec : forall [X : Type], T X -> T X -> Prop :=
| prec_ax : forall X (m m' : T X), ax m m' -> prec m m'
| prec_ax_rev : forall X (m m' : T X), ax m m' -> prec m' m
| prec_refl : forall X (m : T X), prec m m
| prec_trans : forall X (m1 m2 m3 : T X),
  prec m1 m2 -> prec m2 m3 -> prec m1 m3
| prec_bind : forall X Y (m m' : T Y) (f f' : Y -> T X),
  prec m m' -> (forall y, prec (f y) (f' y)) ->
  prec (do y <- m; f y) (do y <- m'; f' y)
| prec_lub : forall X (D : Setof (T X)) (m : T X),
  is_directed D -> (forall d, member D d -> prec d m) -> prec (lub D) m
| prec_bot : forall X (m : T X), prec bot m
| prec_cont : forall X (x m : T X),
  (forall r : Bounded 0 1, r < 1 -> prec (choice r x bot) m) -> prec x m.

Definition pequiv [X : Type] (m m' : T X) : Prop := prec m m' /\ prec m' m.

(* the denotation *)
Definition sem [X : Type] (m : T X) : stateT_monad S prob_monad X :=
denote_probstate m.

(* Theorem 1 *)
Definition completeness_statement : Prop :=
forall X (m m' : T X), prec m m' <-> ord (sem m) (sem m').

(* the three facts from the report *)

Lemma sem_is_continuous (X : Type) : is_continuous (@sem X).
Proof.
exact (mmor_continuous
  (@denote_stateT_left_mmor S prob_effect prob_monad
    (@denote_prob_stateT_effect S) (@denote_prob_stateT_effect_bind S)
    (@denote_prob_stateT_effect_is_continuous S)) X).
Qed.

Lemma sem_is_monotonic (X : Type) : is_monotonic (@sem X).
Proof.
apply continuous_implies_monotonic, sem_is_continuous.
Qed.

Lemma sem_bind (X Y : Type) (m : T Y) (f : Y -> T X) :
sem (do y <- m; f y) = do y <- sem m; sem (f y).
Proof.
exact (mmor_bind
  (@denote_stateT_left_mmor S prob_effect prob_monad
    (@denote_prob_stateT_effect S) (@denote_prob_stateT_effect_bind S)
    (@denote_prob_stateT_effect_is_continuous S)) X m f).
Qed.

End Prec.

Arguments pget {S}.
Arguments pflip {S} p.
Arguments choice {S} [X] p x y.
Arguments ax {S} [X] _ _.
Arguments prec {S} [X] _ _.
Arguments pequiv {S} [X] m m'.
