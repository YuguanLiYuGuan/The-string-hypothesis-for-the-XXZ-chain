# PaperLib files used by the pilot project

Source: https://github.com/google-deepmind/formal-papers (Apache License 2.0; see `LICENSE` in this directory).
Commit: 91adefe6461210c45db016e24d90cbff62062886.

The twelve `.lean` files below are byte-for-byte copies of the files at the same paths in that
commit. They are the import closure, inside PaperLib, of
`PaperLib/Analysis/Matrix/RellichPerturbation.lean`. Nothing else from the repository is used.
The upstream files carry no per-file copyright header; the repository licence applies.

    PaperLib/Analysis/Matrix/KyFan.lean
    PaperLib/Analysis/Matrix/MetricProjection.lean
    PaperLib/Analysis/Matrix/RellichPerturbation.lean
    PaperLib/Analysis/Normed/BestApproximation.lean
    PaperLib/LinearAlgebra/Matrix/Kronecker.lean
    PaperLib/LinearAlgebra/Matrix/StiefelKyFan.lean
    PaperLib/LinearAlgebra/TensorProduct/ModeProduct.lean
    PaperLib/LinearAlgebra/TensorProduct/OuterProduct.lean
    PaperLib/Optimization/SparseSphere/Basic.lean
    PaperLib/Optimization/VariationalAnalysis/InfimalConvolution.lean
    PaperLib/Statistics/HighDimensional/SoftThresholding.lean
    PaperLib/Statistics/HighDimensional/SubgaussianProcess.lean

Check: `sha256sum -c PaperLib/SHA256SUMS` from the project root.

## Additional source for Proposition 4.3 (93B, milestone 32)

The description above applies to the original twelve-file snapshot.
The PaperLib contributors, [AnalyticLojasiewicz.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SeveralComplexVariablesDbar/AnalyticLojasiewicz.lean),
commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`. Copied verbatim at the same relative path.
The upstream LICENSE has the same SHA256 as the local Apache 2.0 LICENSE.
Both manifests pin TauCeti to `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` and
Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with Lean v4.36.0.
Only the universe-zero specialization of `Complex.exists_lojasiewicz_comparison`
(lines 1349–1354) is needed for the comparison of analytic functions.
