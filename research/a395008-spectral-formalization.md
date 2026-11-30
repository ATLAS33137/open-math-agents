# Formal status of the A395008 shell estimate

The [final Lean theorem](A395008HurwitzPrime.lean) takes two integer inequalities, each depending only on the prime p, and concludes the exact H2 proposition in [PR #128726](https://github.com/lefttosolve2/open-math-agents/pull/128726). Its proof incorporates the earlier finite ranges. The two inequalities for arbitrary primes remain hypotheses. This is a reduction of the spectral gap in the formalization, not an unconditional Lean proof of H2.

## What Lean now proves

- The [Hurwitz shell](A395008HurwitzShell.lean) includes every quaternion of norm p with four integral or four half-integral coordinates. Membership is proved in both directions. The integer-frame formulas give the imaginary part of q v q̄. They preserve squared norm up to p² and provide an integral sorted triple. Positivity of the shell length follows in the final file from the pinned Mathlib theorem Nat.sum_four_squares.
- The [finite cubic projection](A395008CubicProjection.lean) proves two polynomial identities for every integral orthogonal frame, without any spectral assumption. Let H₄ = 5S−R² and H₆ = 1155F−21RH₄−11R³, where R=x²+y²+z², S=x²y²+y²z²+z²x² and F=x²y²z². Sum over the 24 signed permutations of the input modulo central inversion. The degree-four output sum equals −8 times H₄ of the input times the sum of H₄ over the three matrix rows. Five times the degree-six output sum equals 4 times H₆ of the input times the corresponding row sum.
- The [full-shell identities](A395008UniformTraces.lean) sum those frame identities over the actual shell. They eliminate all per-seed eigenfunction assumptions. The argument uses every signed permutation as a permissible input representation of the same m. It does not assume that the octahedral group is the Hurwitz unit group.
- The [Hecke and moment arithmetic](A395008HeckeBound.lean) proves the pointwise harmonic budget, the 1/16 attenuation at the cutoff p≥1022, and extraction of a narrow integer representation from the two harmonic sums. The squared normalized bound is the exact factor 4p/(p+1)² before applying the cutoff. Its derivation from a Ramanujan–Petersson coefficient bound is formalized.

## The two remaining scalar inequalities

Let K be the actual number of quaternions on the shell. Let U₄(p) and U₆(p) be the sums of H₄ and H₆ over all three rows of every frame on the shell, with multiplicity. For every prime p≥1022, the only analytic inputs to exceptionalH2 are

    (p+1)² U₄(p)² ≤ 4p (3K p⁴)²
    (p+1)² U₆(p)² ≤ 4p (30K p⁶)².

In particular, exceptionalH2 does not assume Jacobi’s count K=24(p+1). The alternative theorem estimates_of_newforms explains exactly how the classical modular proof would supply the two inputs. That route uses the count, identifies U₄=−72aₚ and U₆=720bₚ for the level-two eigenforms of weights 10 and 14, and uses aₚ²≤4p⁹ and bₚ²≤4p¹³. These analytic identifications and uniform coefficient inequalities have not been proved in the pinned Lean environment. [Magee, equations (10)–(11)](https://durham-repository.worktribe.com/OutputFile/1349833) · [Deligne, theorem (8.2)](https://numdam.org/item/10.1007/BF02684373.pdf)

## Checks

Mathlib was pinned to 0df444a360eaa60ab8c11dca51a86af692955474, Lean 4.33.1. A search of the pinned Mathlib Lean sources for the names Ramanujan–Petersson, Jacquet–Langlands, Hurwitz order, spherical harmonic, Hecke eigenform and Deligne’s bound/theorem found no text matches. The checkout contains quaternion algebra, a general Hecke ring, cusp forms and Petersson products. SumFourSquares proves existence, which is used above. I found no corresponding proved all-prime trace estimate to import. No missing result was added as an axiom.

The final theorem and its new dependencies compiled and were checked by standalone Lean kernel replay. A separate Lean file imported the finished theorem and assigned it to the two hypotheses followed by the verbatim H2 declaration extracted from the upstream PR diff. This type check and its standalone replay passed. The reported axioms of exceptionalH2 are propext, Classical.choice and Quot.sound. The scalar hypotheses are explicit arguments to that theorem. The earlier [paper argument](a395008-uniform-hurwitz-moment.md) uses Magee and Deligne for the remaining analytic step. The squarefree H1 and an unconditional root-level Lean proof remain open.
