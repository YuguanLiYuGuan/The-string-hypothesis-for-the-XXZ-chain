# Reading the Lean statements

Start with [the list of results](../Index/README.md). Each chapter has an import file and one file per numbered item. The paragraph at the top describes the result in the paper. The shorter comments give the scope of each Lean declaration. A theorem with several cases often needs more than one declaration.

## Symbols in the paper and the proofs

| Paper | In Lean | How to read the expression |
|---|---|---|
| Chain length L | `n + 2` in the limiting families | Starting the sequence at L = 2 leaves both end sites available. |
| Down spins M and density ν | `M`, `ν`, a sequence of sector indices | For a conditioned law, the sequence must satisfy M/L → ν. An index for the minority sector counts min(M,L−M). |
| Boundary convention r | `e.r` | r = 1 for periodic boundaries, r = 2 for open ends. A normalisation by rL and a restriction to positive centres go together. |
| Anisotropy Δ | `Δ`, or `Real.cos (Real.pi * α)` | In the easy plane α = t/π. The equilibrium equations above 1/2 use 1−α, reverse the sign of b and reverse the list of string members. |
| Pressure p(b,z) | `pressure b Δ z` in the fixed chain convention | b multiplies the reduced energy. The field couples to M−L/2. The matching equation uses the partial derivative with respect to z. |
| The exchange constant J | `J` in the chain hypotheses | Distinguish it from the last row J of a rational table and from a type indexing column states. |
| The Baxter polynomial Q | `Q` and a representative of its projective class | The representative is fixed up to a nonzero scalar. At resonance the prescription concerns the whole basis in a sector. |
| A string of type j | `string_length`, `member_height` | The k-th member has height θⱼ,ₖ. In the easy plane the functions are defined by the recursion in Definition 1.1. |
| Tⱼ, ρⱼ | total and occupied densities | The available positions and the occupied strings have different counting measures. Dividing by L doubles both centre densities for open ends. |
| Deterministic h_L | the sequence in `DeterministicStrings` | h_L → ∞, h_L/L → 0. The error in position is at most exp(−h_L) on the selected strings. The fraction of discarded roots tends to zero. |

### A worked example from Proposition 3.10

Open [the two fused column identities](../XXZString/Chapter03/Proposition10FusedColumnTransferMatrices.lean). In (3.27), `𝔱 D lam v` is the fused eigenvalue at spectral parameter v and displacement vector lam. The bounds are 1 ≤ j < D. In (3.28) there is no free j, and D = 1 is permitted.

| Role | Public statements | Underlying structure |
|---|---|---|
| Auxiliary dimension | D | D |
| Shift index in (3.27) | j | v |
| Spectral parameter | v | y |
| Site dimensions and centres | m, ζ | k, c |
| Fused eigenvalue | 𝔱 | T |
| Crossing parameter | W.η | W.η |

Both equalities take a `ColFusion` record. Read the preceding constructions of that record for each class of weights. The fields by themselves give identities under the record hypotheses. In the proof of the Plücker relation, the two consecutive identities are propagated directly in a commutative ring. The paper constructs two-dimensional vectors in [the paragraph indexed as I15](../Index/Find.html#I15). The ring argument avoids dividing by an adjacent minor.

### A common exponent at rational angles

In [Theorem 6.3](../XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean), start with `uniform_rational_rate_and_both_global_limits` for 0 < α ≤ 1/2. Above 1/2 use `uniform_rational_rate_with_original_roots` or `uniform_rational_rate_with_reflected_roots` according to the prescription.

Once the chain parameters and the matching field are fixed, the theorem chooses a positive function c of the interval endpoints. It then quantifies over the basis B, the prescribed roots w, the law P and the sequence h. One assignment S gives both accuracy estimates and the occupied measures. Available positions depend only on the chain and the roots. See the [three simultaneous statements](../Proofs/Chapter06/Endpoints/UniformRationalLimits.lean) and their proofs.

### Reading a main result across chapters

1. [Definition 1.1](../XXZString/Chapter01/Definition01StringTypes.lean) fixes the types and the order of their members.
2. [Proposition 2.3](../XXZString/Chapter02/Proposition03BaxterPolynomialSelection.lean) specifies the admissible basis and the simultaneous limit at resonance.
3. [Theorem 1.2](../XXZString/Chapter01/Theorem02StringHypothesis.lean) separates the parameter regimes and lists the additional bounds for a prescribed sequence h_L.
4. [Theorem 6.3](../XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean) gives the global weak limits in probability. At rational angles above 1/2 the versions for the reflected roots and for the original roots are separate.
5. [Theorem 7.3](../Index/Chapter07.md) treats the density equations and the logarithmic equations separately. Uniqueness identifies the densities almost everywhere.

## Fixed parameters and the scope of the limits

* [Corollary 5.8](../XXZString/Chapter05/Corollary08BaxterLogarithmicDerivative.lean) fixes w before the probability limit and requires Q(w−η₀) ≠ 0 for each length and sample. The zero sets for different lengths need not have discrete union.
* [Proposition 5.10](../XXZString/Chapter05/Proposition10TerminalPotential.lean) identifies the limiting potential at every point of the strip, including x₀ = 0, with the same additive constant for both signs. The finite-volume potentials need not converge pointwise.
* A declaration linked to a display can be an auxiliary estimate, a field of a structure, or one of several cases. The source links and recorded types give the exact hypotheses.

The public names use mathematical descriptions and the paper's indices where possible. Direct aliases preserve the original binder names so that Lean's named arguments remain usable. The three explicit declarations in Proposition 3.10 use paper-facing binder names. The checker compares their types and the original constants used in their bodies.
