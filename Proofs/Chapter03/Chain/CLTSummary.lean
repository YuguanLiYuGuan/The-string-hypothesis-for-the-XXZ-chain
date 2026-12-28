import BoundaryCLT
import Variance
import StringsIX.SlopeIXField
import StringsIX.ThermoReverse
import StringsIX.ThermoCosh
import Mathlib.Analysis.Convex.Deriv

/-! Local central limit theorem, thermal/03_gibbs.tex, eq:localclt.
For the free chain the normalization uses the curvature at the field
chosen for each length. The boundary comparison uses this same field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond
open scoped Topology

open XXZ.StringsIX.SlopeIX

theorem strict_pressure (b Δ : ℝ) : StrictConvexOn ℝ Set.univ (pressure b Δ) :=
  strictConvexOn_univ_of_deriv2_pos
    (continuous_iff_continuousAt.mpr fun x => (pressure_analytic_field b Δ x).continuousAt)
    (fun x => pressure_curvature b Δ x)

theorem slope_unique (b Δ : ℝ) : UniqueSlope (pressure b Δ) :=
  uniqueSlope_of_differentiable (strict_pressure b Δ).convexOn
    (fun x => (pressure_analytic_field b Δ x).differentiableAt)

theorem field_range (b Δ : ℝ) :
    StrictMono (deriv (pressure b Δ)) ∧
    Set.range (deriv (pressure b Δ)) = Set.Ioo (-(1/2)) (1/2) := by
  obtain ⟨_,h⟩ := compare_cosh b Δ
  have hp := (strict_pressure b Δ).convexOn
  have hs := strictMidpoint_of_strictConvexOn (strict_pressure b Δ)
  exact ⟨deriv_strictMono hp (slope_unique b Δ) hs,
    pressure_range hp (slope_unique b Δ) hs h⟩

def LocalCLT (b Δ gL gR φ : ℝ) (periodic : Bool) (M : ℕ → ℕ) (ν : ℝ) : Prop :=
  ∃ (z : ℝ) (Z : ℕ → ℝ), z ≤ 0 ∧ HasDerivAt (pressure b Δ) (ν - 1/2) z ∧
    (∀ y, HasDerivAt (pressure b Δ) (ν - 1/2) y → y = z) ∧
    Tendsto Z atTop (𝓝 z) ∧
    (∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n : ℝ) / n - 1/2) (Z n)) ∧
    0 < deriv (deriv (pressure b Δ)) z ∧
    Tendsto (fun n : ℕ =>
      Real.sqrt (2 * Real.pi * n * deriv (deriv (pressure b Δ)) (Z n)) *
        mass (M n) (freeExponent b (Z n) Δ n)) atTop (𝓝 1) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c / Real.sqrt (n : ℝ) ≤ mass (M n) (exponent b (Z n) Δ gL gR φ periodic n) ∧
      mass (M n) (exponent b (Z n) Δ gL gR φ periodic n) ≤ C / Real.sqrt (n : ℝ)

/-- It suffices to prove the rescaled free-end limit for the moving
fields. Their existence and convergence follow from pressure curvature, spin reversal and the comparison with cosh. -/
theorem local_clt_of_limit (b Δ gL gR φ : ℝ) (periodic : Bool)
    {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 ν))
    (h : ∀ {z : ℝ} {Z : ℕ → ℝ}, Tendsto Z atTop (𝓝 z) →
      (∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n : ℝ) / n - 1/2) (Z n)) →
      Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * mass (M n) (freeExponent b (Z n) Δ n))
        atTop (𝓝 (1 / Real.sqrt (2 * Real.pi * deriv (deriv (pressure b Δ)) z)))) :
    LocalCLT b Δ gL gR φ periodic M ν := by
  obtain ⟨_,hcomp⟩ := compare_cosh b Δ
  have hstrict := strict_pressure b Δ
  obtain ⟨z,hz,hd,hu,hfield⟩ := reference_field hstrict.convexOn (slope_unique b Δ)
    (strictMidpoint_of_strictConvexOn hstrict) (pressure_even b Δ) hcomp hν hν'
  obtain ⟨Z,hdZ,hZ⟩ := hfield id M hM
  have hmass := h hZ hdZ
  let V := deriv (deriv (pressure b Δ))
  have hv : 0 < V z := pressure_curvature b Δ z
  have hs : 0 < Real.sqrt (2 * Real.pi * V z) := by positivity
  refine ⟨z,Z,hz,hd,hu,hZ,hdZ,hv,?_,boundary_local_clt gL gR φ periodic hmass
    (one_div_pos.mpr hs) hZ⟩
  have hV : ContinuousAt V z := (pressure_analytic_field b Δ z).deriv.deriv.continuousAt
  have hscale : Tendsto (fun n => Real.sqrt (2 * Real.pi * V (Z n))) atTop
      (𝓝 (Real.sqrt (2 * Real.pi * V z))) :=
    ((hV.tendsto.comp hZ).const_mul (2 * Real.pi)).sqrt
  have hnorm := hscale.mul hmass
  rw [mul_one_div, div_self hs.ne'] at hnorm
  refine hnorm.congr' (Eventually.of_forall fun n => ?_)
  rw [← mul_assoc, ← Real.sqrt_mul' _ (Nat.cast_nonneg n), mul_right_comm (2 * Real.pi)]

end XXZ.AnnalsGibbs.Original
