# Freeness, soundness and completeness: notes for the JLAMP paper

These notes come from the work on the LMCS paper (higher-order effects). They concern the JLAMP paper (first-order effects, sound and complete congruences for combinations of effects). The freeness theorem and the results of Sections 2 and 3 are now proved in Rocq, in folder `general/` of the development (repository thevlad-dotcom/comp_itreedomain). The Rocq versions are stated for the precongruence `≲` and the order `≤` of the models, which gives the statements below with equalities as corollaries.

## Setting and notation

- `itree F` is the monad of interaction trees over a first-order signature `F`.
- A *family of generic effects* `h` of `F` in a monad `M` gives, for every operation `a` of `F` with arguments `Arg a` and responses `Rsp a`, a function `h_a` from `Arg a` to `M (Rsp a)`.
- The *denotation* `D_h` is the fold over trees that interprets each operation `a` by `h_a` and bind by the bind of `M`.
- An *interpretation* of the trees over `F` in `M` is a strict continuous monad morphism from `itree F` to `M`.
- **Freeness.** `D_h` is an interpretation, `D_h (trigger a u) = h_a u`, and it is the only interpretation with this property. Hence every interpretation is the denotation of its generic effects.
- `R` is a set of axioms (equations between trees) of an effect, and `≡_R` the congruence that they generate: the least relation that contains the axioms and is an equivalence, closed under bind, and closed under least upper bounds of directed sets.
- An interpretation `θ` *satisfies* `R` if `θ m = θ m'` for every axiom `(m, m')` of `R`.

## 1. Why the trees must be free

The trees do not say what their operations do. So every interpretation of the operations must be possible, and it must determine the interpretation of every tree. Freeness is exactly this statement.

## 2. Freeness is what makes soundness easy

**Soundness.** If an interpretation `θ` satisfies `R`, then `m ≡_R m'` implies `θ m = θ m'`.

*Proof.* The relation "`θ m = θ m'`" contains the axioms because `θ` satisfies `R`; it is an equivalence; it is closed under bind because `θ` is a monad morphism; it is closed under least upper bounds of directed sets because `θ` is continuous. Since `≡_R` is the least such relation, it is contained in it.

The proof uses only that `θ` is a continuous monad morphism. It is done once, for all effects. The hard fact, that a denotation defined operation by operation commutes with bind and is continuous, is the content of freeness, and it is also proved once. Each concrete soundness result (State, Probability, a combination) is then one application.

This also explains the rules of the congruence: they are the properties of the morphisms for which the trees are free. The rule for least upper bounds is there because interpretations are continuous.

To be exact when writing: freeness does not produce the congruence. It says which morphisms to consider; their properties dictate the rules.

## 3. Two consequences of soundness, completeness and freeness together

Assume, for an effect with signature `F`, axioms `R` and standard denotation `D_h`:

- soundness, as in Section 2;
- **completeness:** `D_h m = D_h m'` implies `m ≡_R m'`.

### 3.1 The standard semantics is the most discriminating one

**Statement.** Let `θ` be any interpretation of the trees over `F` that satisfies `R`. If `D_h m = D_h m'`, then `θ m = θ m'`.

*Proof.* From `D_h m = D_h m'`, completeness gives `m ≡_R m'`. Soundness for `θ` gives `θ m = θ m'`.

So no model of the axioms distinguishes two programs that the standard semantics identifies: the axioms lose nothing.

In Rocq (`Consequences.v`, `Discriminating.v`): for any set of axioms, and one corollary for each completeness theorem of the development.

### 3.2 Combining effects is conservative over each effect

Let `F1` and `F2` be two signatures with axioms `R1` and `R2` and standard denotations `D_h1` and `D_h2` into a common monad `M`. Let `ι1` be the injection of `itree F1` into `itree (F1 + F2)`. Let `R` be the axioms of the combination: those of `R1` and `R2` through the injections, together with the axioms that relate the two effects. Let `θ` be the combined denotation.

By the coproduct property, which follows from freeness, `θ ∘ ι1 = D_h1`.

**Statement.** Assume that `θ` satisfies `R`, and that `≡_R1` is complete for `D_h1`. For all trees `m`, `m'` over `F1`: if `ι1 m ≡_R ι1 m'`, then `m ≡_R1 m'`.

*Proof.* Soundness for `θ` gives `θ (ι1 m) = θ (ι1 m')`. Since `θ ∘ ι1 = D_h1`, this is `D_h1 m = D_h1 m'`. Completeness for `F1` gives `m ≡_R1 m'`.

So the combination adds no equalities between programs of a single effect. The same holds for `F2`.

In Rocq (`Consequences.v`, `Conservative.v`, `ConsState.v`, `ConsExc.v`, `ConsReader.v`, `ConsWriter.v`, `ConsInstances.v`), the standard denotation of each effect lives in its own monad, not in the combined one, so two hypotheses are added:

- for `F2`, the effect kept: the lift from the monad of `F2` into the combined monad reflects the order. This holds for State and Reader when there is a state, resp. an environment, and always for Exceptions and Writer.
- for `F1`, the effect run away: `F1` alone is complete, and the monad of `F2` separates its returns (no return is bottom, and the returns of distinct values are not ordered). Then, by freeness, the denotation of `F1` in the combination is that of `F1` alone, mapped through the transformer. `F2` need not be complete. Probability and Nondeterminism separate their returns, and the four transformers keep this property.

This is proved for State, Exceptions, Reader and Writer over any `F2`, and for the concrete combinations of the development.

## 4. What freeness does not give

Completeness itself. Its proof needs normal forms, which are specific to each effect; that is where the axioms of State or of Probability are used. Freeness, or induction on trees, can then help to show that every tree is congruent to its normal form.

## 5. Status of the claims

- Freeness and the coproduct as its corollary are not new for first-order trees, and are not to be presented as contributions. They are an organising tool.
- The rule for least upper bounds in the congruence comes from the FROM'26 paper.
- Related literature not yet read: Adámek, Mekler, Nelson and Reiterman, "On the logic of continuous algebras", Notre Dame Journal of Formal Logic 29(3), 1988, pages 365–380, on deduction rules for inequalities in continuous algebras with completeness theorems. It should be read before the related work says anything about rules for limits.
- Sections 3.1 and 3.2 are proved in Rocq, as described above.
- The freeness theorem is stated and proved in Rocq (`Freeness.v`): for every CPO-valued monad and every family of generic effects there is exactly one strict continuous monad morphism out of the trees that extends it. The long FROM version does not state it; it defines the morphism out of a sum of signatures by a fold.
- Conservativity is not new. For the sum, it is known for consistent equational theories (Baader and Tinelli, Information and Computation 178(2), 2002, Prop. 4.14), for monads on sets (Adámek and Milius, "Coproducts of monads on Set", Corollary VI.6) and in Kammar's thesis (2014, Theorem 13.7). For the tensor, it fails in general (Eckmann-Hilton; Goncharov and Schröder, "Powermonads and tensors of unranked effects", 2011), and Kammar's thesis (Lemma 13.8) treats the tensor with global state and with an environment in a finitary, set-theoretic setting without recursion. What the development adds is the setting: infinite trees, bottom, least upper bounds, the order, and Writer for any monoid. It is a matter of presentation, not a contribution.
