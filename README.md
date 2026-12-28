# The string hypothesis for the XXZ chain

A Lean 4.36.0 companion to the paper by Yuguan Li and Murray T. Batchelor. The [manuscript record](Index/Manuscript.json) pins the 69-page English edition at `5be1c75`.

**[Numbered results](Index/README.md)** · **[Notation](Guide/Notation.md)** · **[Proof sources](Index/ProofSources.tsv)** · **[Verification](Verification/README.md)** · **[Credits](Notices/README.md)**

Open [Index/Find.html](Index/Find.html) locally in a browser to search by result, equation, TeX label, source line or Lean declaration. It works without a network connection. For example, search for `(3.27)`, `eq:abs`, `Table 1` or `I15`. The chapter tables work without JavaScript.

The [comparison of proofs](Guide/ProofComparisons.md) describes the arguments for Lemmas 6.5 and 7.2 and Theorem 7.3. The [revision table](Index/Revision.tsv) maps the previous edition’s display identifiers to the present ones. Search by TeX label when comparing editions.

## Reading order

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

Each numbered item has a separate file. Read [Theorem 1.2](XXZString/Chapter01/Theorem02StringHypothesis.lean) together with [Theorem 6.3](XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean) for the prescribed deviation sequence, the deterministic discarded fraction and the centre measures. The choice of eigenbasis at a rational angle is specified in [Proposition 2.3](XXZString/Chapter02/Proposition03BaxterPolynomialSelection.lean).

### Inspecting an identity

```lean
import XXZString.Chapter03.Proposition10FusedColumnTransferMatrices

open XXZ.StringHypothesis.Chapter03.FusedColumnTransferMatrices

#check fused_column_t_system
#check fused_column_three_term_recurrence
#print axioms plucker_from_three_term_recurrence
```

The [source file](XXZString/Chapter03/Proposition10FusedColumnTransferMatrices.lean) writes the indices D, j and the spectral parameter v as in the paper. The same file lists the constructions that supply the fusion identities. Each result can be imported separately. Import `XXZString` for all chapters.

## Organisation and scope

* `XXZString/` contains the annotated public declarations. Their names follow the mathematical content and their modules follow the paper. A single numbered statement may require multiple regimes and auxiliary results.
* `Proofs/` contains the proof texts, grouped by chapter and with shared dependencies in `Proofs/Library/`. Use the chapter tables to open them at the relevant lines. The implementation retains the original internal names and historical comments, with [one clash resolved](Verification/Renames.json) by renaming a theorem and updating its two uses and the dependent import. The [name table](Index/EntryPoints.tsv) gives the public and original names.
* [Index/Manuscript.json](Index/Manuscript.json) identifies the paper revision and file hashes. The index covers 52 numbered mathematical results, one definition, 369 displays containing 149 printed equations, two tables and 17 additional passages. The historical conjecture in the introduction is marked as such. A link to the lemmas supporting a calculation need not be a separate theorem for each intermediate equality.
* The public interface consists of 222 theorem names and five definitions. These counts include intermediate results and cases. The [verification notes](Verification/README.md) distinguish the incremental checks from a future independent build.

## Using the sources

Use Lean 4.36.0, the locked Lake dependencies and Python 3.11 or later. In the repository root run the following preparation commands before opening the project in a Lean editor.

```text
python -I -B -X utf8 tools/prepare.py
python -I -B -X utf8 tools/catalog.py
```

The first command verifies source hashes and stages byte-identical copies under `.lake/implementation` at the module paths required by Lean. It also generates chapter imports and name exports from the tables. No package downloads or compilation occur in this step. The second command validates the references and regenerates the offline index. Edit the tracked files, never the staging copies.

The verification record describes the build targets and the two checkers. Source files and verification results are included. Compiled libraries, manuscript files and local build caches are excluded.
