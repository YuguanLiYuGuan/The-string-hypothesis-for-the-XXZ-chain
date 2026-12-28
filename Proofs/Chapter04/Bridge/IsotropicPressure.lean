import Bridge.CluLink
import Bridge.Araki

/-!
The infinite chain without premises: clustering, analyticity of the pressure, p = P.

`Clu.bergamaschiChen` proves the two finite-volume estimates that StringsIX takes from arXiv:2510.08533v2.  Hence

* `clusters`: exponential clustering (3.3) for every b, with constants that are uniform for the fields near z,
  03_gibbs.tex:127-145;
* `pressure_analytic`: b ↦ p(b,z) is real analytic on ℝ for all real Δ and z.  The premise `ArakiAnalytic` of `Bridge.Araki` is
  not needed for it;
* `pressure_isotropic`, `pressure_easyAxis`, `pressure_easyPlane`: p = P for Δ = 1, Δ > 1 and Δ = cos πα, 0 < α ≤ 1/2, all real b
  and z;
* `limit_isotropic`, `limit_easyAxis`, `limit_easyPlane`: L⁻¹ log Z_L → P for free ends with fields and for the ring with a twist.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos uniformBulk bulk_cited)

/-- The estimates of `CompactIXCited` at the inverse temperatures of the links. -/
theorem temperatures (z Δ b : ℝ) : BergamaschiChen (linkTemperature b z Δ) :=
  Clu.bergamaschiChen _ (linkTemperature_pos b z Δ)

/-- **Exponential clustering (3.3) of the bulk for every b and Δ**, with constants that are uniform for the fields near z. -/
theorem clusters (b z Δ : ℝ) : uniformBulk b z Δ := bulk_cited Clu.bergamaschiChen b z Δ

/-- **Real analyticity of b ↦ p(b,z) on ℝ, for all real Δ and z.** -/
theorem pressure_analytic (Δ z : ℝ) : AnalyticOnNhd ℝ (fun b => Chain.press Δ b z) Set.univ := by
  rcases le_total 0 Δ with h | h
  · exact press_analytic h z (temperatures z Δ)
  · have h1 := press_analytic (neg_nonneg.2 h) z (temperatures z (-Δ))
    have e : (fun b => Chain.press Δ b z) = (fun b => Chain.press (-Δ) b z) ∘ fun b => -b :=
      funext fun b => (Chain.press_neg Δ b z).symm
    rw [e]
    exact fun b _ => (h1 (-b) trivial).comp (f := fun b : ℝ => -b) analyticAt_id.neg

/-! ### p = P -/

/-- **p = P at Δ = 1, for all real b and z.** -/
theorem pressure_isotropic {z : ℝ} {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    Chain.press 1 b z = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) := press_isotropic (pressure_analytic 1 z) hl b

/-- **p = P for Δ > 1, for all real b and z.** -/
theorem pressure_easyAxis {Δ z : ℝ} (hΔ : 1 < Δ) {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    Chain.press Δ b z = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l b) := press_easyAxis hΔ (pressure_analytic Δ z) hl b

/-- **p = P for Δ = cos πα, 0 < α ≤ 1/2, rational or not, for all real b and z**, for the function `Gibbs.Bond.pressure`. -/
theorem pressure_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    Gibbs.Bond.pressure b (Real.cos (π * α)) z = Plane.Pr α b z :=
  (press_eq _ b z).symm.trans (press_easyPlane (fun _ _ _ _ _ => pressure_analytic _ z) h0 h1 b)

/-! ### L⁻¹ log Z_L → P -/

section Limits
variable {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool)
include hJ

/-- **L⁻¹ log Z_L → P at Δ = 1.** -/
theorem limit_isotropic {l : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))) :=
  lim_isotropic_of_analytic hJ h hL hR φ per (pressure_analytic 1) hl b z

/-- **L⁻¹ log Z_L → P for Δ > 1.** -/
theorem limit_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))) :=
  lim_easyAxis_of_analytic hJ h hL hR φ per hΔ (pressure_analytic Δ) hl b z

/-- **L⁻¹ log Z_L → P for Δ = cos πα, 0 < α ≤ 1/2, rational or not.** -/
theorem limit_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) :=
  lim_easyPlane_of_analytic hJ h hL hR φ per (fun z _ _ _ _ _ => pressure_analytic _ z) h0 h1 b z

end Limits

#print axioms clusters
#print axioms pressure_analytic
#print axioms pressure_isotropic
#print axioms pressure_easyAxis
#print axioms pressure_easyPlane
#print axioms limit_isotropic
#print axioms limit_easyAxis
#print axioms limit_easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge
end
