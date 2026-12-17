From Itree Require Export Monad Coprod.

Local Close Scope nat_scope.

(* clauses: premises and conclusion between trees over G with values in X *)
Record clause (G : Type -> Type) (X : Type) : Type := {
  cl_index : Type;
  cl_prem_l : cl_index -> itree G X;
  cl_prem_r : cl_index -> itree G X;
  cl_concl_l : itree G X;
  cl_concl_r : itree G X
}.

Arguments cl_index [G X] c.
Arguments cl_prem_l [G X] c j.
Arguments cl_prem_r [G X] c j.
Arguments cl_concl_l [G X] c.
Arguments cl_concl_r [G X] c.

(* axioms over F: pairs of trees over a set of variables *)
Record axiom (F : Type -> Type) : Type := {
  ax_vars : Type;
  ax_index : Type;
  ax_prem_l : ax_index -> itree F ax_vars;
  ax_prem_r : ax_index -> itree F ax_vars;
  ax_concl_l : itree F ax_vars;
  ax_concl_r : itree F ax_vars
}.

Arguments ax_vars [F] a.
Arguments ax_index [F] a.
Arguments ax_prem_l [F] a j.
Arguments ax_prem_r [F] a j.
Arguments ax_concl_l [F] a.
Arguments ax_concl_r [F] a.

(* the instance of an axiom in G through inj, for a substitution sigma *)
Definition instance [F G : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (a : axiom F) [X : Type] (sigma : ax_vars a -> itree G X) : clause G X := {|
  cl_index := ax_index a;
  cl_prem_l := fun j => fbind (inj _ (ax_prem_l a j)) sigma;
  cl_prem_r := fun j => fbind (inj _ (ax_prem_r a j)) sigma;
  cl_concl_l := fbind (inj _ (ax_concl_l a)) sigma;
  cl_concl_r := fbind (inj _ (ax_concl_r a)) sigma
|}.

(* the instances of a set of axioms *)
Definition instances [F G : Type -> Type] (inj : forall Y, itree F Y -> itree G Y)
  (Ax : axiom F -> Prop) (X : Type) (c : clause G X) : Prop :=
exists a sigma, Ax a /\ c = instance inj a sigma.

Arguments instances [F G] inj Ax X c.

(* an equation: the two axioms without premises *)
Definition eq_axiom [F : Type -> Type] (V : Type) (l r : itree F V) : axiom F := {|
  ax_vars := V;
  ax_index := Empty_set;
  ax_prem_l := fun j => match j with end;
  ax_prem_r := fun j => match j with end;
  ax_concl_l := l;
  ax_concl_r := r
|}.

Definition equation [F : Type -> Type] (V : Type) (l r : itree F V)
  (a : axiom F) : Prop :=
a = eq_axiom V l r \/ a = eq_axiom V r l.

(* the least precongruence on trees over G closed under the clauses Inst *)
Section Precongruence.

Variable G : Type -> Type.

Variable Inst : forall X, clause G X -> Prop.

Inductive gprec : forall [X : Type], itree G X -> itree G X -> Prop :=
| gp_inst : forall X (c : clause G X), @Inst X c ->
  (forall j, gprec (cl_prem_l c j) (cl_prem_r c j)) ->
  gprec (cl_concl_l c) (cl_concl_r c)
| gp_refl : forall X (m : itree G X), gprec m m
| gp_trans : forall X (m1 m2 m3 : itree G X),
  gprec m1 m2 -> gprec m2 m3 -> gprec m1 m3
| gp_bind : forall X Y (m m' : itree G Y) (f f' : Y -> itree G X),
  gprec m m' -> (forall y, gprec (f y) (f' y)) ->
  gprec (fbind m f) (fbind m' f')
| gp_lub : forall X (D : Setof (itree G X)) (m : itree G X),
  is_directed D -> (forall d, member D d -> gprec d m) -> gprec (lub D) m
| gp_bot : forall X (m : itree G X), gprec fbot m.

Definition gequiv [X : Type] (m m' : itree G X) : Prop :=
gprec m m' /\ gprec m' m.

End Precongruence.

Arguments gprec [G] Inst [X] _ _.
Arguments gequiv [G] Inst [X] m m'.

(* the combination of two effects *)
Section Combination.

Variables F1 F2 : Type -> Type.

Definition inj1 (Y : Type) (m : itree F1 Y) : itree (F1 + F2) Y :=
itree_in_left F2 m.

Definition inj2 (Y : Type) (m : itree F2 Y) : itree (F1 + F2) Y :=
itree_in_right F1 m.

Variable Ax1 : axiom F1 -> Prop.

Variable Ax2 : axiom F2 -> Prop.

(* the axioms relating E1 and E2 *)
Variable Ax12 : axiom (F1 + F2) -> Prop.

(* the precongruence of E2 alone *)
Definition prec2 : forall [X : Type], itree F2 X -> itree F2 X -> Prop :=
gprec (instances (fun Y m => m) Ax2).

(* the precongruence of the combination *)
Definition comb_inst (X : Type) (c : clause (F1 + F2) X) : Prop :=
instances inj1 Ax1 X c \/ instances inj2 Ax2 X c \/
instances (fun Y m => m) Ax12 X c.

Definition prec : forall [X : Type], itree (F1 + F2) X -> itree (F1 + F2) X -> Prop :=
gprec comb_inst.

Definition pequiv [X : Type] (m m' : itree (F1 + F2) X) : Prop :=
gequiv comb_inst m m'.

(* the models: the denotations of E2 and of the combination *)
Variable M2 : MONAD.

Variable den2 : MONAD_MORPHISM (itree_monad F2) M2.

Variable M : MONAD.

Variable den : MONAD_MORPHISM (itree_monad (F1 + F2)) M.

(* (S) soundness *)
Definition hyp_S : Prop :=
forall X (m m' : itree (F1 + F2) X), prec m m' -> ord (den X m) (den X m').

(* (A) completeness of E2 *)
Definition hyp_A : Prop :=
forall X (u u' : itree F2 X), ord (den2 X u) (den2 X u') -> prec2 u u'.

(* the normal form: E1 on top (p), E2 in the middle (u c), E1 at the leaves (ell) *)
Record normal_form : Type := {
  nf_C : Type;
  nf_p : itree F1 nf_C;
  nf_L : Type -> Type;
  nf_ell : forall X, nf_L X -> itree F1 X
}.

Definition nf_N (nf : normal_form) [X : Type]
  (u : nf_C nf -> itree F2 (nf_L nf X)) : itree (F1 + F2) X :=
fbind (inj1 _ (nf_p nf))
  (fun c => fbind (inj2 _ (u c)) (fun a => inj1 _ (nf_ell nf X a))).

(* (B) every tree is equivalent to a normal form *)
Definition hyp_B (nf : normal_form) : Prop :=
forall X (m : itree (F1 + F2) X),
exists u : nf_C nf -> itree F2 (nf_L nf X), pequiv m (nf_N nf u).

(* (C) the model compares normal forms through their middles *)
Definition hyp_C (nf : normal_form) : Prop :=
forall X (u u' : nf_C nf -> itree F2 (nf_L nf X)),
ord (den X (nf_N nf u)) (den X (nf_N nf u')) ->
forall c, ord (den2 _ (u c)) (den2 _ (u' c)).

(* the conclusion: the precongruence is complete *)
Definition completeness : Prop :=
forall X (m m' : itree (F1 + F2) X), prec m m' <-> ord (den X m) (den X m').

(* the Theorem *)
Definition general_theorem : Prop :=
hyp_S -> hyp_A -> forall nf, hyp_B nf -> hyp_C nf -> completeness.

End Combination.

(* the commuting equations, for the tensor of E1 and E2 *)
Definition commuting (F1 F2 : Type -> Type) (a : axiom (F1 + F2)) : Prop :=
exists A B (o1 : F1 A) (o2 : F2 B),
equation (A * B)
  (fbind (@inj1 F1 F2 _ (trigger o1)) (fun x =>
   fbind (@inj2 F1 F2 _ (trigger o2)) (fun y => fret (x, y))))
  (fbind (@inj2 F1 F2 _ (trigger o2)) (fun y =>
   fbind (@inj1 F1 F2 _ (trigger o1)) (fun x => fret (x, y))))
  a.
