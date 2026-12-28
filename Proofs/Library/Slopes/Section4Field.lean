import ANU.Section4
import ANU.Section4Trace
import AnnalsGibbs.ClaudeTBAField

/-! Proposition 4.3. The value comparison, the two derivatives and
selection of the field use different amounts of pressure data. -/

namespace XXZ.ANU.Section4

open MeasureTheory XXZ.AnnalsGibbs XXZ.AnnalsGibbs.TBA
open scoped Topology

section Transfer

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {M : Model X μ} {b Δ : ℝ}

/-- A single pressure value suffices for the variational inequality and
the equality criterion for almost-everywhere competitors. -/
theorem variational_of_pressure (hM : M.Tails) {z : ℝ} (hz : z ≤ 0)
    (hp : Gibbs.Bond.pressure b Δ z = M.P z b)
    {H T : ℕ → X → ℝ} (h : Competitor μ M.S.s H T) :
    entropyYY μ H T - b * energyTBA μ M.a M.g H T +
        z * (densityTBA μ H T - 1/2) ≤ Gibbs.Bond.pressure b Δ z ∧
    (entropyYY μ H T - b * energyTBA μ M.a M.g H T +
        z * (densityTBA μ H T - 1/2) = Gibbs.Bond.pressure b Δ z ↔
      ∀ j, 1 ≤ j → H j =ᵐ[μ] M.H z b j ∧ T j =ᵐ[μ] M.T z b j) := by
  have hv := M.variational hM (l := M.l) (T := M.T) M.nonlinear M.linear
  have hP : pressureTBA μ M.S.s M.a M.g b (M.l z b) = M.P z b := by
    unfold pressureTBA conv
    rw [← M.S.cv_eq_convolution, ← M.S.cv_eq_convolution]
    rfl
  rw [hp, ← hP]
  exact ⟨hv.le z hz b H T h, hv.eq_iff z hz b H T h⟩

/-- The temperature derivative needs agreement near b at the specified field. -/
theorem temperature_deriv_of_pressure (hM : M.Tails) {z : ℝ}
    (hp : (fun t => Gibbs.Bond.pressure t Δ z) =ᶠ[𝓝 b] M.P z) :
    HasDerivAt (fun t => Gibbs.Bond.pressure t Δ z) (-M.en z b) b :=
  (M.hasDerivAt_P hM z b).congr_of_eventuallyEq hp

/-- The field derivative needs agreement near z at the specified temperature. -/
theorem field_deriv_of_pressure (hM : M.Tails) {z : ℝ} (hz : z ≤ 0)
    (hp : Gibbs.Bond.pressure b Δ =ᶠ[𝓝 z] fun w => M.P w b) :
    HasDerivAt (Gibbs.Bond.pressure b Δ) (M.nu z b - 1/2) z := by
  exact (M.hasDerivAt_P_field hM hz b).congr_of_eventuallyEq hp

/-- Equality as functions of the field at one b suffices, including at half filling. -/
theorem field_of_pressure (hM : M.Tails)
    (hp : ∀ z, Gibbs.Bond.pressure b Δ z = M.P z b)
    {ν : ℝ} (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure b Δ) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure b Δ) (ν - 1/2) z →
      HasSum (fun n : ℕ => ((n:ℝ) + 1) * M.mρ z b n) ν ∧
      Gibbs.Bond.pressure b Δ z = Model.entropy μ (M.H z b) (M.T z b) -
        b * M.en z b + z * (ν - 1/2) := by
  have deriv_iff (z : ℝ) (hz : z ≤ 0) :
      HasDerivAt (Gibbs.Bond.pressure b Δ) (ν - 1/2) z ↔ M.nu z b = ν := by
    have hd := field_deriv_of_pressure hM hz (Filter.Eventually.of_forall hp)
    exact ⟨fun h => by linarith [hd.unique h], fun h => h ▸ hd⟩
  constructor
  · obtain ⟨z, ⟨hz, he⟩, hu⟩ := M.exists_unique_nu hM b hν hhalf
    exact ⟨z, ⟨hz, (deriv_iff z hz).2 he⟩,
      fun w hw => hu w ⟨hw.1, (deriv_iff w hw.1).1 hw.2⟩⟩
  · intro z hz hd
    rw [← (deriv_iff z hz).1 hd, hp z]
    exact ⟨M.nu_hasSum z b, (M.P_eq hM hz b).symm⟩

private theorem trace_mass_zero (hM : M.Tails)
    (hp : ∀ z, Gibbs.Bond.pressure 0 Δ z = M.P z 0) {z : ℝ} (hz : z ≤ 0) :
    HasSum (fun n : ℕ => ((n:ℝ) + 1) *
      ∫ x, M.T z 0 (n+1) x / Distinct.trace z (n+2) ^ 2 ∂μ)
      (deriv (Gibbs.Bond.pressure 0 Δ) z + 1/2) := by
  rw [(field_deriv_of_pressure hM hz (Filter.Eventually.of_forall hp)).deriv, sub_add_cancel]
  have hm (n : ℕ) : M.mρ z 0 n =
      ∫ x, M.T z 0 (n+1) x / Distinct.trace z (n+2) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (equilibrium_row_zero M z (j := n+1) (by omega) x).2)
  simpa only [hm] using M.nu_hasSum z 0

end Transfer

/-- Proposition 4.3 at b = 0 for all competitors on the line. -/
theorem isotropic_variational_zero {z : ℝ} (hz : z ≤ 0) {H T : ℕ → ℝ → ℝ}
    (h : Competitor volume lineModel.S.s H T) :
    entropyYY volume H T + z * (densityTBA volume H T - 1/2) ≤ Gibbs.Bond.pressure 0 1 z ∧
    (entropyYY volume H T + z * (densityTBA volume H T - 1/2) = Gibbs.Bond.pressure 0 1 z ↔
      ∀ j, 1 ≤ j → H j =ᵐ[volume] lineModel.H z 0 j ∧ T j =ᵐ[volume] lineModel.T z 0 j) := by
  simpa only [zero_mul, sub_zero] using
    variational_of_pressure lineTails hz (isotropic_pressure_zero z) h

/-- Proposition 4.3 at b = 0 for all competitors on the circle. -/
theorem easyAxis_variational_zero {Δ z : ℝ} (hΔ : 1 < Δ) (hz : z ≤ 0)
    {H T : ℕ → Circ → ℝ} (h : Competitor volume (circleModel Δ hΔ).S.s H T) :
    entropyYY volume H T + z * (densityTBA volume H T - 1/2) ≤ Gibbs.Bond.pressure 0 Δ z ∧
    (entropyYY volume H T + z * (densityTBA volume H T - 1/2) = Gibbs.Bond.pressure 0 Δ z ↔
      ∀ j, 1 ≤ j → H j =ᵐ[volume] (circleModel Δ hΔ).H z 0 j ∧
        T j =ᵐ[volume] (circleModel Δ hΔ).T z 0 j) := by
  simpa only [zero_mul, sub_zero] using
    variational_of_pressure (circleTails hΔ) hz (easyAxis_pressure_zero hΔ z) h

/-- The physical density at the specified field, using the column trace on each row. -/
theorem isotropic_trace_mass_zero {z : ℝ} (hz : z ≤ 0) :
    HasSum (fun n : ℕ => ((n:ℝ) + 1) *
      ∫ x, lineModel.T z 0 (n+1) x / Distinct.trace z (n+2) ^ 2)
      (deriv (Gibbs.Bond.pressure 0 1) z + 1/2) :=
  trace_mass_zero lineTails isotropic_pressure_zero hz

/-- The same sum on the circle, with the circumference fixed by circleModel. -/
theorem easyAxis_trace_mass_zero {Δ z : ℝ} (hΔ : 1 < Δ) (hz : z ≤ 0) :
    HasSum (fun n : ℕ => ((n:ℝ) + 1) *
      ∫ x, (circleModel Δ hΔ).T z 0 (n+1) x / Distinct.trace z (n+2) ^ 2)
      (deriv (Gibbs.Bond.pressure 0 Δ) z + 1/2) :=
  trace_mass_zero (circleTails hΔ) (easyAxis_pressure_zero hΔ) hz

/-- At b = 0 the physical field on the line selects exactly the TBA mass. -/
theorem isotropic_field_zero {ν : ℝ} (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure 0 1) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure 0 1) (ν - 1/2) z →
      HasSum (fun n : ℕ => ((n:ℝ) + 1) * lineModel.mρ z 0 n) ν ∧
      Gibbs.Bond.pressure 0 1 z = Model.entropy volume (lineModel.H z 0) (lineModel.T z 0) +
        z * (ν - 1/2) := by
  simpa only [zero_mul, sub_zero] using
    field_of_pressure lineTails isotropic_pressure_zero hν hhalf

/-- The corresponding statement on the circle for every Δ > 1. -/
theorem easyAxis_field_zero {Δ ν : ℝ} (hΔ : 1 < Δ) (hν : 0 < ν) (hhalf : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (Gibbs.Bond.pressure 0 Δ) (ν - 1/2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (Gibbs.Bond.pressure 0 Δ) (ν - 1/2) z →
      HasSum (fun n : ℕ => ((n:ℝ) + 1) * (circleModel Δ hΔ).mρ z 0 n) ν ∧
      Gibbs.Bond.pressure 0 Δ z = Model.entropy volume
        ((circleModel Δ hΔ).H z 0) ((circleModel Δ hΔ).T z 0) + z * (ν - 1/2) := by
  simpa only [zero_mul, sub_zero] using
    field_of_pressure (circleTails hΔ) (easyAxis_pressure_zero hΔ) hν hhalf

#print axioms variational_of_pressure
#print axioms isotropic_variational_zero
#print axioms easyAxis_variational_zero
#print axioms temperature_deriv_of_pressure
#print axioms field_deriv_of_pressure
#print axioms field_of_pressure
#print axioms isotropic_trace_mass_zero
#print axioms easyAxis_trace_mass_zero
#print axioms isotropic_field_zero
#print axioms easyAxis_field_zero

end XXZ.ANU.Section4
