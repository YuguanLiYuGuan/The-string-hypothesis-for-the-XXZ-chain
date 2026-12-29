# Chapter 7

[All chapters](README.md) · [Search declarations](Find.html) · [Notation](../Guide/Notation.md) · [Proof comparisons](../Guide/ProofComparisons.md)

## Numbered items

### [Proposition 7.1. Typical eigenstates and bare energy](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean)

Page 64 · `thermal/14_limits.tex:81-114`

- [`typical_state_count_in_energy_window`](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean#L24) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/TypicalStateCountInEnergyWindow.lean#L171)
- [`isotropic_bare_energy_limit`](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean#L29) · [proof source](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L49)
- [`easy_axis_bare_energy_limit`](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean#L34) · [proof source](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L87)
- [`easy_plane_bare_energy_limit`](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean#L38) · [proof source](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L127)
- [`bare_energy_limit_above_half_at_original_angle`](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean#L42) · [proof source](../Proofs/Chapter07/Uniformity/BareEnergyLimitAboveHalfAtOriginalAngle.lean#L18)

**Proposition 7.1(2), page 64.** For negative anisotropy see [the sign of the energy](../Guide/ProofComparisons.md#negative-anisotropy), the [reflection of the bare energy](../Proofs/Library/Bridge/StepsEnergyBase.lean#L104) and [the cutoff](../Proofs/Library/Bridge/StepsEnergyBase.lean#L115). The sign enters through `turn neg` in the [isotropic](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L49) and [easy-axis](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L87) cases.

### [Lemma 7.2. Inversion of the nearest-neighbour equations](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean)

Page 65 · `thermal/14o_scattering.tex:69-75`

- [`left_recurrence_on_line_or_circle`](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean#L24) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceOnLineOrCircle.lean#L200)
- [`right_recurrence_on_line_or_circle`](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean#L28) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RightRecurrenceOnLineOrCircle.lean#L331)
- [`first_row_on_line_or_circle`](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean#L32) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceOnLineOrCircle.lean#L177)
- [`left_recurrence_in_easy_plane`](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean#L36) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceInEasyPlane.lean#L247)
- [`right_recurrence_in_easy_plane`](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean#L40) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RightRecurrenceOnLineOrCircle.lean#L364)
- [`first_row_in_easy_plane`](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean#L44) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceInEasyPlane.lean#L262)

### [Theorem 7.3. The Bethe–Takahashi equations](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean)

Page 66 · `thermal/14o_scattering.tex:121-139`

- [`isotropic_bethe_takahashi_equations`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L27) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/IsotropicBetheTakahashiEquations.lean#L243)
- [`easy_axis_bethe_takahashi_equations`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L31) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/IsotropicBetheTakahashiEquations.lean#L265)
- [`easy_plane_bethe_takahashi_equations`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L36) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/EasyPlaneBetheTakahashiEquations.lean#L232)
- [`isotropic_equivalence_with_nearest_neighbours`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L41) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/IsotropicEquivalenceWithNearestNeighbours.lean#L167)
- [`easy_axis_equivalence_with_nearest_neighbours`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L46) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/IsotropicEquivalenceWithNearestNeighbours.lean#L184)
- [`easy_plane_equivalence_with_nearest_neighbours`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L51) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/EasyPlaneEquivalenceWithNearestNeighbours.lean#L203)
- [`easy_plane_uniqueness_from_coupled_equations`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L56) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/EasyPlaneEquivalenceWithNearestNeighbours.lean#L259)
- [`difference_of_consecutive_logarithms`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L60) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RunLogarithms.lean#L18)
- [`row_and_run_bounds_for_the_logarithmic_series`](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean#L64) · [proof source](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RunLogarithms.lean#L28)

## Displays

The first link opens the index of supporting declarations. A proof link may lead to one step of an argument or to an equivalent proof.

| ID | Printed number | Page | Label or description | Manuscript source | Proof location |
|---|---|---|---|---|---|
| [D351](Find.html#D351) | (7.1) | 64 | eq:bareE | thermal/14_limits.tex:94-98 | [`bare_energy_limit_above_half_at_original_angle`](../Proofs/Chapter07/Uniformity/BareEnergyLimitAboveHalfAtOriginalAngle.lean#L18) |
| [D352](Find.html#D352) | — | 64 | — | thermal/14_limits.tex:105-110 | [`easy_axis_bare_energy_limit`](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L87) |
| [D353](Find.html#D353) | (7.2), (7.3) | 65 | eq:rawak eq:rawB | thermal/14o_scattering.tex:18-26 | [`members_kernel`](../Proofs/Chapter07/Chain/ReadScatter.lean#L36) |
| [D354](Find.html#D354) | (7.4) | 65 | eq:rawtheta | thermal/14o_scattering.tex:37-44 | [`members_kernel`](../Proofs/Chapter07/Chain/ReadScatter.lean#L36) |
| [D355](Find.html#D355) | — | — | — | thermal/14o_scattering.tex:57-61 | [`RU`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatL.lean#L28) |
| [D356](Find.html#D356) | (7.5) | 65 | eq:scatterinv | thermal/14o_scattering.tex:71-74 | [`left_recurrence_on_line_or_circle`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceOnLineOrCircle.lean#L200) |
| [D357](Find.html#D357) | (7.6) | 65 | eq:scend | thermal/14o_scattering.tex:116-118 | [`B_minus`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/NegativeParityScatteringKernel.lean#L275) |
| [D358](Find.html#D358) | (7.7), (7.8), (7.9) | 66 | eq:coupledD eq:coupledL eq:coupledP | thermal/14o_scattering.tex:125-130 | [`easy_axis_pressure`](../Proofs/Chapter04/Bridge/IsotropicPressure.lean#L53) |
| [D359](Find.html#D359) | (7.10) | 66 | eq:reduceK | thermal/14o_scattering.tex:152-155 | [`Competitor`](../Proofs/Chapter04/ThermodynamicBetheAnsatz/Green.lean#L260) |
| [D360](Find.html#D360) | (7.11) | 66 | eq:MH | thermal/14o_scattering.tex:158-160 | [`row_norms`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatX.lean#L347) |
| [D361](Find.html#D361) | (7.12) | 66 | eq:scbound | thermal/14o_scattering.tex:183-185 | [`BR_decay`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatD.lean#L116) |
| [D362](Find.html#D362) | — | — | consecutive logarithms and a bound for the full run | thermal/14o_scattering.tex:196-199 | [`row_and_run_bounds_for_the_logarithmic_series`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RunLogarithms.lean#L28) |

## Passages

The first link opens the index of supporting declarations. A proof link may lead to one step of an argument or to an equivalent proof.

| ID | Printed number | Page | Label or description | Manuscript source | Proof location |
|---|---|---|---|---|---|
| [I18](Find.html#I18) | — | 64 | Negative anisotropy and the cutoff | thermal/14_limits.tex:143-150 | [`boldH_turned`](../Proofs/Chapter02/Bridge/Lines.lean#L382) · [`cut_mirror`](../Proofs/Library/Bridge/StepsEnergyBase.lean#L115) |
| [I17](Find.html#I17) | — | 66 | The two terminal rows at Δ = 0 | thermal/14o_scattering.tex:141-143 | [`example_half`](../Proofs/Library/ThermodynamicBetheAnsatz/Half.lean#L49) |
