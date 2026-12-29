# Results in paper order

The links go to the public Lean statements and their proof sources. Page numbers are for the 70-page English text at revision `513ffaa`. A display number in parentheses is the printed equation number. The display, passage and table identifiers are stable across the 69- and 70-page editions. The new items D370, D371 and I18 appear in paper order.

| Section | Results | Displays | Printed equations | Tables | Passages | Public names |
|---|---:|---:|---:|---:|---:|---:|
| [1](Chapter01.md) | 3 | 15 | 6 | 0 | 11 | 24 |
| [2](Chapter02.md) | 6 | 40 | 13 | 0 | 1 | 23 |
| [3](Chapter03.md) | 11 | 73 | 30 | 0 | 2 | 48 |
| [4](Chapter04.md) | 11 | 85 | 42 | 2 | 0 | 39 |
| [5](Chapter05.md) | 11 | 91 | 31 | 0 | 0 | 33 |
| [6](Chapter06.md) | 6 | 48 | 13 | 0 | 2 | 31 |
| [7](Chapter07.md) | 3 | 12 | 12 | 0 | 2 | 20 |
| [A](AppendixA.md) | 2 | 7 | 2 | 0 | 0 | 9 |
| **Total** | 53 | 371 | 149 | 2 | 18 | 227 |

The 53 items include Definition 1.1. D001 records the historical conjecture. The two-dimensional vector argument is now in the prose at [I15](Find.html#I15). A single display can contain several numbered equations. Appendix A prints (8.1) and (8.2). The linked declarations include auxiliary results with hypotheses. Read them with the applications in the same chapter.

[Search](Find.html) · [Statements](Statements.tsv) · [Displays](Formulas.tsv) · [Tables](Tables.tsv) · [Prose](Prose.tsv) · [Changes since the 69-page edition](Revision.tsv) · [Earlier display numbers](History/Revision.tsv) · [Selected proof steps](ProofSteps.tsv) · [Public names](EntryPoints.tsv) · [Types and source lines](Declarations.tsv) · [Module hashes](ProofSources.tsv)

## Reading the index

The [current record](Manuscript.json) identifies the English PDF and TeX files. The `Paper:` comments inside Lean retain the [source locations](History/StatementLocations.tsv) of the [69-page edition](History/Manuscript.json) used for the independent build. Use the pages and lines in these tables for the 70-page edition. The Lean sources are identical in both cases.

* [Proposition 3.10](Chapter03.md) distinguishes the identities in `ColFusion` from their proofs for the two column configurations.
* [Theorem 6.3(3)](Chapter06.md) includes the two new displays on endpoint estimates. [Proposition 7.1(2)](Chapter07.md) explains the sign for negative anisotropy.
* On GitHub, use the chapter tables below. To search by label, number or Lean name, open [Find.html](Find.html) locally after downloading the repository.

## [Chapter 1](Chapter01.md)

- [Definition 1.1. String types in the easy plane](../XXZString/Chapter01/Definition01StringTypes.lean)
- [Theorem 1.2. The string hypothesis](../XXZString/Chapter01/Theorem02StringHypothesis.lean)
- [Corollary 1.3. Exponential accuracy at fixed discarded fraction](../XXZString/Chapter01/Corollary03ExponentialAccuracy.lean)

## [Chapter 2](Chapter02.md)

- [Lemma 2.1. A common eigenbasis and Baxter’s T–Q equation](../XXZString/Chapter02/Lemma01CommonEigenbasis.lean)
- [Lemma 2.2. Fusion determinants, recurrence and Plücker relation](../XXZString/Chapter02/Lemma02FusionDeterminants.lean)
- [Proposition 2.3. Selection of the Baxter polynomial](../XXZString/Chapter02/Proposition03BaxterPolynomialSelection.lean)
- [Lemma 2.4. Negative anisotropy](../XXZString/Chapter02/Lemma04NegativeAnisotropy.lean)
- [Lemma 2.5. Inversion, fusion and exchange](../XXZString/Chapter02/Lemma05InversionFusionExchange.lean)
- [Proposition 2.6. Fused transfer matrices](../XXZString/Chapter02/Proposition06FusedTransferMatrices.lean)

## [Chapter 3](Chapter03.md)

- [Lemma 3.1. Cutting bonds and locality in imaginary time](../XXZString/Chapter03/Lemma01CuttingBonds.lean)
- [Proposition 3.2. Pressure, bulk state and local central limit theorem](../XXZString/Chapter03/Proposition02PressureAndBulkState.lean)
- [Proposition 3.3. Decay of correlations and partial traces](../XXZString/Chapter03/Proposition03CorrelationsAndPartialTraces.lean)
- [Corollary 3.4. Conditional Cauchy–Schwarz inequality](../XXZString/Chapter03/Corollary04ConditionalCauchySchwarz.lean)
- [Lemma 3.5. Uniform bound and contraction on the quotient](../XXZString/Chapter03/Lemma05ContractionOnTheQuotient.lean)
- [Proposition 3.6. Exponential estimates for the product and the last row](../XXZString/Chapter03/Proposition06ProductAndLastRow.lean)
- [Lemma 3.7. Localization of the shift derivative](../XXZString/Chapter03/Lemma07ShiftDerivative.lean)
- [Proposition 3.8. Separate limits for the two fused eigenvalues](../XXZString/Chapter03/Proposition08SeparateLimits.lean)
- [Proposition 3.9. The Hamiltonian and the Taylor coefficients](../XXZString/Chapter03/Proposition09HamiltonianAndTaylorCoefficients.lean)
- [Proposition 3.10. Fused column transfer matrices](../XXZString/Chapter03/Proposition10FusedColumnTransferMatrices.lean)
- [Lemma 3.11. Boundary values in a strip and Fourier convention](../XXZString/Chapter03/Lemma11StripBoundaryValues.lean)

## [Chapter 4](Chapter04.md)

- [Lemma 4.1. Equilibrium equations on the half-line of string lengths](../XXZString/Chapter04/Lemma01HalfLineEquilibrium.lean)
- [Lemma 4.2. Lower bounds for the hole density](../XXZString/Chapter04/Lemma02HoleDensityBounds.lean)
- [Proposition 4.3. The Yang–Yang variational principle for Δ ≥ 1](../XXZString/Chapter04/Proposition03YangYangPrinciple.lean)
- [Lemma 4.4. Logarithms of the reduced column eigenvalues](../XXZString/Chapter04/Lemma04ColumnLogarithms.lean)
- [Proposition 4.5. Pressure and normal derivatives for Δ ≥ 1](../XXZString/Chapter04/Proposition05AxisPressure.lean)
- [Lemma 4.6. Classification of arcs and strip widths](../XXZString/Chapter04/Lemma06ArcClassification.lean)
- [Lemma 4.7. Equilibrium for rational angles](../XXZString/Chapter04/Lemma07RationalEquilibrium.lean)
- [Lemma 4.8. Closure of the fusion hierarchy at a root of unity](../XXZString/Chapter04/Lemma08FusionClosure.lean)
- [Proposition 4.9. Pressure and normal derivatives at rational angles](../XXZString/Chapter04/Proposition09PlanePressure.lean)
- [Proposition 4.10. Particle number, energy and entropy at rational angles](../XXZString/Chapter04/Proposition10PlaneVariationalPrinciple.lean)
- [Proposition 4.11. Equilibrium and rational approximation at irrational angles](../XXZString/Chapter04/Proposition11IrrationalEquilibrium.lean)

## [Chapter 5](Chapter05.md)

- [Lemma 5.1. Exponential estimates on strict segments](../XXZString/Chapter05/Lemma01StrictSegments.lean)
- [Proposition 5.2. Differences of logarithmic potentials in the easy plane](../XXZString/Chapter05/Proposition02PotentialDifferences.lean)
- [Lemma 5.3. Propagation of discrepancies between successive lengths](../XXZString/Chapter05/Lemma03Propagation.lean)
- [Lemma 5.4. An integral bound for planar logarithmic potentials](../XXZString/Chapter05/Lemma04LogarithmicPotentialBound.lean)
- [Proposition 5.5. Root measures for the isotropic and easy-axis chains](../XXZString/Chapter05/Proposition05AxisRootMeasures.lean)
- [Lemma 5.6. The operator identity at resonance](../XXZString/Chapter05/Lemma06ResonanceIdentity.lean)
- [Proposition 5.7. Endpoint means and comparison of weighted trace norms](../XXZString/Chapter05/Proposition07EndpointMeans.lean)
- [Corollary 5.8. The logarithmic derivative of Q at a fixed point](../XXZString/Chapter05/Corollary08BaxterLogarithmicDerivative.lean)
- [Lemma 5.9. Fusion at the extra site and temperature derivatives](../XXZString/Chapter05/Lemma09ExtraSite.lean)
- [Proposition 5.10. The difference of the endpoint means and the limiting potential](../XXZString/Chapter05/Proposition10TerminalPotential.lean)
- [Proposition 5.11. Root measures on horizontal lines in the easy plane](../XXZString/Chapter05/Proposition11HorizontalRootMeasures.lean)

## [Chapter 6](Chapter06.md)

- [Lemma 6.1. Available positions and zeros of 1 + Ψ](../XXZString/Chapter06/Lemma01AvailablePositionsAndZeros.lean)
- [Lemma 6.2. Strict dominance of the end edges](../XXZString/Chapter06/Lemma02DominanceOfEndEdges.lean)
- [Theorem 6.3. Disjoint strings and their counting measures](../XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean)
- [Lemma 6.4. The partition function with an impurity](../XXZString/Chapter06/Lemma04ImpurityPartitionFunction.lean)
- [Lemma 6.5. Linear independence of two total densities](../XXZString/Chapter06/Lemma05DistinctTotalDensities.lean)
- [Theorem 6.6. Exponential accuracy for each fixed type](../XXZString/Chapter06/Theorem06ExponentialAccuracyForEachType.lean)

## [Chapter 7](Chapter07.md)

- [Proposition 7.1. Typical eigenstates and bare energy](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean)
- [Lemma 7.2. Inversion of the nearest-neighbour equations](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean)
- [Theorem 7.3. The Bethe–Takahashi equations](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean)

## [Appendix A](AppendixA.md)

- [Lemma A.1. Counting zeros on a common contour](../XXZString/AppendixA/Lemma01LocalZeroCounts.lean)
- [Lemma A.2. The phase and the zeros of 1 + Ψ](../XXZString/AppendixA/Lemma02PhaseAndZeros.lean)
