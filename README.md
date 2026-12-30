# The string hypothesis for the XXZ chain

**Yuguan Li and Murray T. Batchelor**

Lean 4 formalization accompanying *The string hypothesis for the XXZ chain* ([arXiv:2612.46352v1](https://arxiv.org/abs/2612.46352v1)).

[Main theorem](XXZString/Chapter01/Theorem02StringHypothesis.lean) · [Theorem index](Index/README.md) · [Manuscript version](Index/Manuscript.json) · [Verification](Verification/Independent.md) · [Reproduction](#reproducing-the-checks) · [Citation](CITATION.cff)

## Verification status

| Check | Result |
|---|---:|
| Lean version | [4.36.0](lean-toolchain) |
| Independent compilation from an empty output directory | 4,833 / 4,833 modules |
| Lean kernel replay | 4,833 / 4,833 modules |
| [Public declarations](Index/EntryPoints.tsv) checked | 227 / 227 |
| [Indexed source declarations](Index/Declarations.tsv) checked | 2,596 / 2,596 |
| Distinct Lean theorem declarations | 73,145 |
| Additional axioms or admitted proofs | None |

The [axiom audit](Verification/Independent.json) found only `propext`, `Classical.choice` and `Quot.sound`. The paper has **52 numbered results and one definition**. The Lean count includes auxiliary theorems and separate cases. The 227 public declarations comprise 222 theorems and five definitions.

[Full verification report](Verification/Independent.md) · [Evidence archive](Verification/Independent.zip) · [Earlier incremental checks](Verification/README.md#earlier-incremental-checks)

## Mathematical results

Individual Bethe solutions can violate the string hypothesis even in the two-magnon sector. The paper asks how many roots of a typical eigenstate can be grouped into disjoint strings and how close those roots are to their predicted positions.

For the homogeneous spin-$1/2$ XXZ chain at fixed real anisotropy, choose the joint eigenbasis and Baxter polynomials as in [Proposition 2.3](XXZString/Chapter02/Proposition03BaxterPolynomialSelection.lean). The model allows open ends with real longitudinal fields or periodic boundary conditions with a diagonal twist. For a Gibbs eigenstate, the following statements hold with probability tending to one, also under conditioning on sectors with positive limiting densities of both spins.

* [Theorem 1.2](XXZString/Chapter01/Theorem02StringHypothesis.lean) and [Theorem 6.3](XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean). For any prescribed deterministic sequence $h_L\to\infty$ with $h_L=o(L)$, disjoint strings cover all but $o(L)$ physical roots with deviations at most $\exp(-h_L)$.
* [Corollary 1.3](XXZString/Chapter01/Corollary03ExponentialAccuracy.lean). If a fixed fraction $\varepsilon$ of the roots may be discarded, the deviation bound improves to $\exp(-c_\varepsilon L)$ for some $c_\varepsilon>0$ independent of $L$.

For each fixed string type, the counting measures of available and occupied positions converge weakly in probability on the whole space of centres. The paper derives the [thermodynamic Bethe ansatz and the Yang–Yang variational principle](Index/Chapter04.md) from the finite chain and gives the [Bethe–Takahashi equations](XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean).

## Reading the proofs

| Chapter | Mathematical topic | Lean entry |
|---|---|---|
| [1](Index/Chapter01.md) | String types, the main theorem and exponential accuracy | [Chapter01](XXZString/Chapter01.lean) |
| [2](Index/Chapter02.md) | Bethe eigenbases, the Baxter polynomial and fusion | [Chapter02](XXZString/Chapter02.lean) |
| [3](Index/Chapter03.md) | Gibbs states, pressure and column transfer matrices | [Chapter03](XXZString/Chapter03.lean) |
| [4](Index/Chapter04.md) | Equilibrium equations and the Yang–Yang variational principle | [Chapter04](XXZString/Chapter04.lean) |
| [5](Index/Chapter05.md) | Root measures, resonance and logarithmic potentials | [Chapter05](XXZString/Chapter05.lean) |
| [6](Index/Chapter06.md) | Available positions, disjoint strings and convergence | [Chapter06](XXZString/Chapter06.lean) |
| [7](Index/Chapter07.md) | Energy and the Bethe–Takahashi equations | [Chapter07](XXZString/Chapter07.lean) |
| [A](Index/AppendixA.md) | Zeros of 1 + Ψ | [AppendixA](XXZString/AppendixA.lean) |

The [chapter index](Index/README.md) follows the 70-page English manuscript at `513ffaa`. It covers 371 displays containing 149 numbered equations, two tables and 18 additional passages. The [revision table](Index/Revision.tsv) preserves the earlier identifiers. D001 records a historical conjecture. Some displays refer to several supporting lemmas. The [proof comparisons](Guide/ProofComparisons.md) explain where Lean uses a different argument or splits an estimate into several steps.

The [independent build](Verification/Independent.md) used the Lean files indexed against the [69-page edition](Index/History/Manuscript.json). The code is byte-for-byte unchanged. The `Paper:` comments in the Lean files retain the earlier locations. Use the chapter tables for the updated pages and lines, including the [endpoint estimates in Theorem 6.3(3)](Guide/ProofComparisons.md#endpoint-counts) and the [energy sign in Proposition 7.1(2)](Guide/ProofComparisons.md#negative-anisotropy).

For offline search, download the repository and open [Index/Find.html](Index/Find.html) locally in a browser. Try `(3.27)`, `6.3`, `D371` or `bare_mirror`. The Markdown tables work directly on GitHub.

### The main theorem in Lean

```lean
import XXZString.Chapter01.Theorem02StringHypothesis
import XXZString.Chapter06.Theorem03DisjointStringsAndCountingMeasures

open XXZ.StringHypothesis.Chapter01.EquilibriumAndStrings
open XXZ.StringHypothesis.Chapter06.DisjointStringsAndCountingMeasures

#check string_hypothesis_isotropic
#check string_hypothesis_easy_axis
#check string_hypothesis_easy_plane
#check string_hypothesis_obtuse_angle
#check deterministic_deviation_isotropic
#check isotropic_strings_and_global_limits
#print axioms string_hypothesis_isotropic
```

The four `string_hypothesis_*` declarations include convergence of the deviations to zero. For the prescribed rate and a deterministic bound on the discarded fraction, use the corresponding `deterministic_deviation_*` declarations. For rational angles the [uniform bounds in Theorem 6.3](XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean#L55) choose the exponent before the admissible basis and roots.

### From a statement to its proof for the chain

```lean
import XXZString.Chapter03.Proposition10FusedColumnTransferMatrices

open XXZ.StringHypothesis.Chapter03.FusedColumnTransferMatrices

#check fused_column_t_system
#check fused_column_three_term_recurrence
#check fusion_for_temperature_pairs
#print axioms plucker_from_three_term_recurrence
```

The first two declarations take a `ColFusion` argument. The table locates the proofs that supply the relevant identities and the two constructions that use them.

| Equation | Lean statement | Proof on a common eigenline |
|---|---|---|
| (3.27) | [T-system](XXZString/Chapter03/Proposition10FusedColumnTransferMatrices.lean#L60) | [`line_plucker`](Proofs/Chapter03/Bridge/FusedColumnTSystem.lean#L88) |
| (3.28) | [Three-term recurrence](XXZString/Chapter03/Proposition10FusedColumnTransferMatrices.lean#L72) | [`Frame.Line.forward`](Proofs/Chapter03/Strings/ImpReflect.lean#L56) |

[Temperature pairs](Proofs/Chapter03/Bridge/FusedColumnTSystem.lean#L124) · [Additional test pair](Proofs/Chapter03/Bridge/FusedColumnTSystem.lean#L301) · [Hypotheses and cases](Index/Chapter03.md)

The kernel checks each proof against its Lean type. Inspect the hypotheses with `#check` and follow the links to the applications. The list returned by `#print axioms` does not enumerate the hypotheses of a theorem or check its correspondence with the paper.

## Reproducing the checks

### 1. Offline source and record checks

With Python 3.11 or later, run these commands in the repository root. They check the distributed files, the saved audit records and the index. They require neither Lean nor a network connection.

```text
python -I -B -X utf8 tools/check_release.py
python -I -B -X utf8 tools/prepare.py
python -I -B -X utf8 tools/catalog.py
python -I -B -X utf8 tools/check_independent.py
```

The preparation step stages the [proof sources](Index/ProofSources.tsv) under `.lake/implementation` and generates the imports for the public declarations. The last step compares the prepared sources with the recorded build and checks the archive contents. Replaying the proofs requires Lean.

### 2. Ordinary compilation

Use the [pinned Lean toolchain](lean-toolchain) and [Lake dependencies](lake-manifest.json). Run `tools/prepare.py` first as above. A first Lake build may fetch dependencies.

```text
lake build XXZString
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false tools/CheckNames.lean
```

### 3. Independent compilation, kernel replay and axiom audit

Follow the [full instructions for 64-bit Windows](Verification/Independent.md#reproducing-this-run) in a separate checkout. The recorded compilation took 4 h 42 min 46 s with up to six compiler processes. Sampled peak combined Lean private committed memory was 39.27 GiB. The [scheduler instructions](Verification/Independent.md#scheduling-and-checkpoints) explain how to limit workers, pause and resume with `--mode resume`. The timing and memory figures describe that run.

## Sources and attribution

[Notation](Guide/Notation.md) · [Public names and their source declarations](Index/EntryPoints.tsv) · [Upstream sources and licences](Notices/README.md) · [Citation metadata](CITATION.cff)

The repository distributes the Lean sources, indexes and verification records. The manuscript and compiled libraries are separate. The authors' original Lean code and verification scripts are licensed under the [Apache License 2.0](LICENSE). The [upstream notices](Notices/README.md) identify the licences of third-party contributions.
