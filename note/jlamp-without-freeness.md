# JLAMP paper: leave freeness out

Decision of 1 January 2027 (Vlad). This note replaces the note
`freeness-and-completeness.md` of 31 December 2026.

## Decision

The JLAMP paper (completeness for combinations of first-order effects) does
not state or use freeness. Freeness, and what is derived from it, belongs to
the LMCS paper (interaction trees with higher-order effects).

## Reason

In the LMCS paper, freeness is a contribution: the trees form a free monad,
and the combination of effects (coproduct) and the soundness of the congruence
are derived from it. Stating freeness again in the JLAMP paper would make the
two papers overlap. Without it, each paper has its own results:

- LMCS: freeness for higher-order trees, coproduct, sound congruence with
  conditional equations, program logics. No completeness.
- JLAMP: completeness of the congruence for combinations of first-order
  effects. No freeness.

## What this changes in the note "Completeness for a combination of two effects" (31 December 2026)

Sections 1 to 7 do not use freeness and are unchanged:

- the setting, the statement with hypotheses (S), (A), (B), (C), and its proof;
- Probability alone;
- State over any second effect;
- the scope: Reader, Writer, Exceptions; the effects kept as second effect;
  iteration;
- the program in two orders.

The equality used for (C) in the section on State, that the denotation of
`ι2 u` is `lift` applied to the denotation of `u`, is stated there directly,
without freeness.

Section 8, "Freeness and its consequences", is the only part concerned:

1. **Theorem 4 (Freeness)**: removed.
2. **The sentence "every interpretation is the denotation of its generic
   effects"**: removed with it.
3. **Theorem 5**, items (i) to (iv): none of the four proofs uses freeness.
   They use only that an interpretation is a monad morphism that is continuous
   and strict. They can stay, with "interpretation" defined as such a
   morphism, and with the section renamed (for instance "Consequences of
   completeness").
4. **Applications (conservativity)**: two equalities are justified there "by
   freeness":
   - the denotation of `ι2 u` is `lift` of the denotation of `u`;
   - the denotation of `ι1 u` is `T1 φ` of the denotation of `u` in the model
     of the first effect alone.

   If conservativity stays in the paper, these two equalities need a direct
   proof. A direct proof has the same shape as the uniqueness argument of
   Theorem 4: both sides are continuous monad morphisms that agree on each
   operation, so they agree on the trees of finite depth by induction on the
   depth, and then on all trees, which are least upper bounds of their
   truncations. If conservativity is dropped, nothing else in the note depends
   on it.

## To decide in the JLAMP chat

- Keep Theorem 5 (i) to (iii) (soundness for every interpretation, the
  standard model distinguishes as much as any model of the axioms, transfer
  along a morphism that reflects the order) without the word "freeness", or
  drop them.
- Keep conservativity, with direct proofs of the two equalities, or drop it.

## Not checked

- How the Rocq development (folder `general/`) proves the two equalities: by
  a freeness lemma or directly. If by a freeness lemma, that lemma can remain
  in the development as an unnamed auxiliary result, or the two proofs can be
  redone by induction on the depth and continuity.
- Whether the freeness theorem of the LMCS paper could simply be cited. Its
  setting differs (values in DCPOs and monads on DCPOs there; sets of values
  and monads on sets with CPOs of computations here), so a citation would not
  be enough without an argument that the theorem applies.
