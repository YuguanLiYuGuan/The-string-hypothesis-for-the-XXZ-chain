# Independent compilation and kernel checks

The source is the standalone edition of *The string hypothesis for the XXZ chain* corresponding to the [69-page manuscript](../Index/History/Manuscript.json) at revision `5be1c75`. The proof sources, chapter files, theorem index and dependency pins are unchanged from the earlier incremental check. The run used Lean 4.36.0 on 64-bit Windows.

## Results

| Check | Result |
|---|---|
| Fresh project compilation | All 4,833 modules succeeded from an empty output directory. No compilation failed or required a retry. |
| Project closure | All 4,761 implementation modules and the other 72 project modules are reachable from `XXZString`. |
| Kernel replay | 4,833 modules passed in dependency order with 11,426 external modules initially loaded. |
| Transitive axioms | The union over the whole project is exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Declaration inventory | 92,543 records, 92,194 distinct names and 73,145 distinct theorem names. |
| Reader-facing declarations | 227 entries include 222 theorems and five definitions. All 2,596 indexed source declarations were checked. |
| Comparison with the earlier check | The 79-module subset has the same 271 declaration records. The reader transcript matches the earlier transcript line for line after normalising line endings. |
| Artifact integrity | 4,941 new files, including split objects, checked before and after auditing. Two inventories of the pinned external environment match over 120,098 files. |

The project compiled on 29 December 2026 from 04:09:54 to 08:52:40 (UTC+11), taking 4 h 42 min 46 s. The scheduler reached six processes. The largest sampled total private commitment of Lean during compilation was 39.27 GiB. The minimum observed system commit headroom was 28.75 GiB. Replay took 348.91 s, the separate axiom traversal 24.99 s and the reader checks 15.81 s. Compiler logs contained 1,033 warning markers over 372 modules. The audited mathematical sources were not changed to remove warnings.

### Interpreting the counts

* The 349 repeated entries are theorem records whose complete contents, including proofs, had to agree. Five theorem names also occur in the imported libraries. Those theorems were compared with their existing definitions and proofs.
* Of the distinct names, 116 denote additional compiler implementations (110 recursive helpers and six constructor-index implementations). They are identified and checked separately. They are not logical proofs submitted to the kernel. No mathematical proof or safe declaration may depend on them.
* The 4,506 primary objects that match their earlier SHA-256 digests were also rebuilt. For the 327 different objects the recorded source paths changed. All 327 produced warnings. A [separate comparison](Comparison.txt) checked the imports, names, types and bodies, including opaque values, of all 9,997 records in these modules, including 8,098 theorem records. They agree under Lean expression equality. This comparison uses no earlier project object as an import for the new proofs or the replay.

### Evidence

[Summary](Independent.json) · [Complete archive](Independent.zip)

The archive contains the full replay, per-declaration axiom lists, reader checks, source and output digests, external inventory, module order, compilation log digests and resource samples. The archive includes its own SHA-256 manifest. Binary objects and absolute machine paths are excluded. `Build.tsv` contains the flags and direct project imports of each module. Its key also covers the toolchain, package pins, source and transitive dependency keys. Binary hashes are specific to the recorded build. The logical checks do not require a different machine to recreate byte-identical binaries.

To compare a previous build separately, supply a UTF-8 TSV without headers with module name, previous object path and new object path. Check each previous SHA-256 against [Inherited.tsv](Inherited.tsv) or [Increment.tsv](Increment.tsv) before running `lean -j1 --run tools/CompareDeclarations.lean PAIRS.tsv`. The [comparator](../tools/CompareDeclarations.lean) is restricted to single-part modules, which suffices for all differing objects in this run.

## Reproducing this run

Use a separate checkout on 64-bit Windows with Python 3.11 or later. The two input paths below refer to the Lean 4.36.0 release and clean checkouts of the dependencies at the revisions in [lake-manifest.json](../lake-manifest.json). Supply the compiled Lean libraries in each package's `.lake/build/lib/lean` (the unused Cli package may have no build directory). The external inventory checks both the revisions and the bytes of the external libraries. No previous project library belongs on this search path.

From the repository root, in PowerShell, set the paths for your installation. Check each command's exit status before proceeding. The original run started the first external inventory during the first few minutes of compilation, while the external libraries were read-only. The sequence below also works entirely in the foreground.

```powershell
$bin = 'D:\path\to\lean-4.36.0-windows\bin'
$packages = 'D:\path\to\.lake\packages'
$lean = Join-Path $bin 'lean.exe'
python -I -B -X utf8 tools/prepare.py
python -I -B -X utf8 tools/catalog.py
python -I -B -X utf8 tools/check_release.py
python -I -B -X utf8 tools/external.py .lake/ExternalBefore.tsv $bin $packages
python -I -B -X utf8 -u tools/rebuild.py --lean $lean --packages $packages --mode new
Copy-Item -LiteralPath .lake/ExternalBefore.tsv -Destination .lake/full/ExternalStart.tsv
python -I -B -X utf8 -u tools/full_audit.py --lean $lean --packages $packages
python -I -B -X utf8 tools/evidence.py .lake/Independent.zip
```

For the optional manuscript check see [the verification instructions](README.md#reproducing-the-checks). Paper sources are not required for checking the proof terms.

The Windows working copy of the Python scheduler used for the run had two CRLF line endings. Git stores the same script with LF throughout. The two scripts produce identical Python code objects. Audit cache keys include the raw script hash, so a checkout with normalised endings may repeat the audit stages. The project compilation keys are unaffected.

### Scheduling and checkpoints

[The scheduler](../tools/rebuild.py) starts with an empty `.lake/full/lib`. The public import `XXZString` must reach every project module. Among ready modules the scheduler favours the longest remaining dependency chains. It uses one worker thread per Lean process and admits up to six processes according to available memory. Windows job objects limit the compiler job to 45 GiB of private committed memory. The scheduler targets 40 GiB or less and monitors system commit and physical memory reserves. Its resource log samples all visible Lean processes, including any unrelated ones. The memory settings are for a large machine.

* Read `.lake/full/progress.json` and the tail of `.lake/full/history.log` to monitor compilation. The final `VERIFIED 4833` line takes precedence over the last periodic sample.
* To reduce concurrency, place one ASCII digit from 1 to 6 in `.lake/full/workers`. To pause after the current jobs finish, create `.lake/full/pause`. Move that file aside before resuming.
* Resume with the same build command using `--mode resume` in place of `--mode new`. Keep the same pinned external libraries. After any change of machine or dependency cache, repeat the external inventory into a new file and compare it byte for byte with the initial one before resuming. The scheduler verifies source hashes, compiler options, dependency keys, artifact digests and compilation logs. It rejects inconsistent receipts. An unfinished job has no valid receipt and is scheduled again. `--mode verify` checks a completed run without compiling.
* The audit command can also be launched with `--wait` while compilation is in progress, once the initial inventory is in place. It waits for the verification marker and takes the build lock. If a stage fails, inspect the individual logs in `.lake/full/audit`. Rerun the audit after resolving the problem. A previous successful stage is reusable only with matching inputs and an intact transcript. The final external inventory is compared byte for byte with the first.

### Scope

[FullReplay.lean](../tools/FullReplay.lean) starts a kernel environment from external imports alone. It reads the new project objects directly, including private parts, and checks their imports and declarations in dependency order. Repeated theorem names must have equivalent full records including their proof terms. The kernel checks the logical definitions. Lean's additional executable implementations for recursion and constructor indexing are listed separately as `GENERATED`.

[AllAxioms.lean](../tools/AllAxioms.lean) checks the actual import closure of `XXZString`. It follows constants in types, values, opaque bodies and inductive constructors. It rejects unapproved axioms, unrecognised unsafe or partial definitions and any logical declaration depending on unsafe or partial code. It separately checks the safe parent of every allowed compiler helper. [CheckNames.lean](../tools/CheckNames.lean) checks the chapter entries, their source declarations, types, direct references and transitive axiom sets using Lean's `collectAxioms`. [The audit driver](../tools/full_audit.py) compares the inventories, the axiom sets and the historical incremental transcripts.

The check covers the mathematical declarations in this project. It takes Lean and the pinned external libraries as the starting environment. Axiom checks leave explicit hypotheses in theorem statements intact. They do not independently compare the mathematical meaning of each Lean statement with the prose.
