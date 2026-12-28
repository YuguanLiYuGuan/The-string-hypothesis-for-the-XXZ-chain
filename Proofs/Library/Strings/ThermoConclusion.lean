import StringsIX.ThermoCosh
import StringsIX.ThermoSmooth
import StringsIX.ThermoStrict
import StringsIX.ThermoReverse
import StringsIX.ThermoCanonical
import StringsIX.SlopeIXField

/-! The reference field and the canonical part of Theorem A for the
physical Hamiltonian. No transfer-integral spectral or CLT assumptions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter XXZ.StringsIX.SlopeIX
open scoped Topology
variable (b Δ : ℝ) {ν : ℝ}

theorem physical_derivative :
    StrictMono (deriv (pressure b Δ)) ∧
    Set.range (deriv (pressure b Δ)) = Set.Ioo (-(1/2)) (1/2) := by
  obtain ⟨_,h⟩ := compare_cosh b Δ
  exact ⟨deriv_strictMono (pressure_convex b Δ) (pressure_unique b Δ) (pressure_strict b Δ),
    pressure_range (pressure_convex b Δ) (pressure_unique b Δ) (pressure_strict b Δ) h⟩

theorem field_unique (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃! z, z ≤ 0 ∧ HasDerivAt (pressure b Δ) (ν-1/2) z := by
  obtain ⟨_,h⟩ := compare_cosh b Δ
  exact pressure_tilt (pressure_convex b Δ) (pressure_unique b Δ) (pressure_strict b Δ)
    (pressure_even b Δ) h hν hν'

theorem physical_reference (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b Δ) (ν-1/2) z ∧
      (∀ y, HasDerivAt (pressure b Δ) (ν-1/2) y → y = z) ∧
      (∀ L M : ℕ → ℕ, Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 ν) →
        ∃ Z : ℕ → ℝ, (∀ᶠ n in atTop,
          HasDerivAt (pressure b Δ) ((M n:ℝ)/L n - 1/2) (Z n)) ∧
          Tendsto Z atTop (𝓝 z)) ∧
      ∀ (gL gR φ : ℝ) (periodic : Bool) (m : ℕ → ℕ),
        Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 ν) →
        Tendsto (canonical b Δ gL gR φ periodic m) atTop (𝓝 (pressure b Δ z - z*(ν-1/2))) := by
  obtain ⟨_,h⟩ := compare_cosh b Δ
  obtain ⟨z,hz,hd,hu,ht⟩ := reference_field (pressure_convex b Δ) (pressure_unique b Δ)
    (pressure_strict b Δ) (pressure_even b Δ) h hν hν'
  exact ⟨z,hz,hd,hu,ht,fun gL gR φ periodic m hm =>
    sector_limit b Δ gL gR φ periodic hν (by linarith) hm hd⟩

#print axioms physical_derivative
#print axioms field_unique
#print axioms physical_reference
end XXZ.AnnalsGibbs.Gibbs.Bond
end
