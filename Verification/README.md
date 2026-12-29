# Verification record

This snapshot uses Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and the exact revisions in [lake-manifest.json](../lake-manifest.json). The [current index](../Index/Manuscript.json) covers the 70-page edition. The independent run used the same Lean sources with the [previous manuscript record](../Index/History/Manuscript.json). Reproduction requires only this repository and its pinned dependencies. The proof baseline was selected at local commit `cbf0082a90a815bc93361629d0ae1d5915058763`.

## Full independent run

[Results and instructions](Independent.md) · [Full evidence archive](Independent.zip) · [Comparison of declarations](Comparison.txt)

All 4,833 project modules were compiled from an empty output directory and passed kernel replay and the transitive axiom audit. The full run covered the same mathematical sources and reader-facing statements as the earlier check. The earlier tables are retained below for comparison.

## Earlier incremental checks

| Check | Result | Evidence |
|---|---|---|
| Source and import graph | 4,761 implementation files | [Source locations, hashes, imports and options](../Index/ProofSources.tsv) |
| Existing build products | 4,754 unchanged proof modules reused after checking the recorded hashes | [Inherited object hashes](Inherited.tsv) |
| Incremental compilation | 66 of the 79 modules in the incremental set compiled for this revision. The other 13 have unchanged source and dependency records | [Source and object hashes](Increment.tsv) |
| Incremental kernel replay | 79 modules replayed in dependency order, starting with the validated imports | [Replay output](Replay.txt) |
| Public names | 227 direct references, including 222 theorems and five definitions | [Names and source modules](../Index/EntryPoints.tsv) |
| Declaration checks | 227 public entries, the two renamed modules, five added proof modules and 2,596 indexed source declarations | [Types compared, original references and transitive axiom lists](CheckNames.txt) |

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The checker reads the imported environment. It requires the type of each public declaration to agree with the original up to Lean expression equality and its body to be a direct reference to the specified constant. It checks the declaring module, rejects unsupported declarations and inspects transitive axioms. The source names in the index are checked in the same environment. The displayed implementation types in the offline guide are pretty-printed extracts from the source audits. The authoritative statements are in Lean.

The axiom check does not discharge assumptions in theorem types. In particular, an estimate under hypotheses or the projection of a structure field must be read with its application. The guide preserves proof variants. It does not assert that each paragraph or displayed calculation is a separate Lean theorem.

### Changes for the 69-page edition

The 79 modules include the two renamed implementation modules, five new proof modules and 72 modules for chapter imports, individual results and the aggregate import. Each inherited object was checked against its SHA-256 digest. The 79 modules were replayed over those imports, including the 13 unchanged modules. The [release checker](../tools/check_release.py) compares both saved transcripts with the module and declaration tables. It does not perform a second kernel replay.

| Paper location | What the added proof establishes |
|---|---|
| [Theorem 6.3](../Proofs/Chapter06/Endpoints/UniformRationalLimits.lean#L29) | A common exponential rate for all admissible basis and root choices at a rational angle. The assignment giving the occupied limits also satisfies the prescribed accuracy. |
| [Chapter 3](../Proofs/Chapter03/SectorRestriction.lean) | The cost of restricting to a magnetisation sector and its exponential growth away from half filling. |
| [Appendix A](../Proofs/AppendixA/PhaseDistance.lean#L72) | Two-sided bounds for the normalised modulus of the sum of the two terms in terms of distance to a half-integer. |
| [Lemma 6.5](../Proofs/Chapter06/Strings/MinorLogarithmicDerivative.lean#L45) | The divided logarithmic derivative where the denominator is nonzero. The original undivided identities are retained. |
| [Chapter 7](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RunLogarithms.lean#L28) | A telescoping sum of logarithms and a bound for a run. |

The [comparison of proofs](../Guide/ProofComparisons.md) records the convention for the sign of the impurity at the first index, including a discrepancy in a historical comment.

### One identifier collision

The thermodynamic argument for blocks and the argument for shifted columns once used the same qualified name `column_joint` for different theorems. Both are now available in the same Lean environment.

* [The block argument](../Proofs/Chapter03/Supplement/Block.lean#L49) keeps its original name.
* [The proof for shifted columns](../Proofs/Chapter05/Bridge/AnalyticityOfShiftedColumns.lean#L97) uses `fused_column_analytic_in_displacements_and_spectral_parameter`. The declaration and its two uses changed together.
* [The dependent module](../Proofs/Chapter04/Bridge/NeighbouringRowsAtRationalAngles.lean#L1) imports the renamed module.

[Renames.json](Renames.json) records the exact substitutions. The preparation script reverses them in memory and checks the original SHA-256 hashes. The proofs and hypotheses are unchanged. The 4,754 inherited implementation files retain their original contents.

## Reproducing the checks

From the project root, the following commands need only Python 3.11 or later. They do not invoke Lean or access the network.

```text
python -I -B -X utf8 tools/prepare.py
python -I -B -X utf8 tools/catalog.py
python -I -B -X utf8 tools/check_release.py
```

An optional check against a local Git repository containing the manuscript commit verifies the TeX and PDF hashes, the indexed locations and the numbering. The paper itself is not distributed here.

```text
python -I -B -X utf8 tools/check_paper.py PATH_TO_LOCAL_MANUSCRIPT_REPOSITORY
```

The preparation script reconstructs the private import paths under `.lake/implementation`. The project sources in `Proofs/` are organised for reading. Use [XXZString.lean](../XXZString.lean) as the aggregate import in Lean.

For a standard Lake build and the smaller incremental replay, provide the pinned packages, prepare the sources as above and run the following commands. A first build requires substantial resources. On a machine with limited memory, set `LEAN_NUM_THREADS=1` and `MIMALLOC_ARENA_EAGER_COMMIT=0` before running Lake.

```text
lake build XXZString
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false tools/CheckNames.lean
lake env lean -j1 --run tools/Replay.lean .lake/guide/imports.txt .lake/guide/modules.txt .lake/guide/prior.txt
```

This replay command checks only the incremental set over its imports. Follow the [independent build instructions](Independent.md#reproducing-this-run) for full project replay. Reproducing the source hashes does not require reproducing platform-specific binary hashes.
