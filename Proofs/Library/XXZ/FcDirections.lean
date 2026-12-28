import XXZ.FcDirectionsProduct
import XXZ.FcRealization

/-! Analytic site curves above the coordinate axes in the target of (F).
The coefficient indexed by i multiplies X^(2n-k). Over the curve
-t^(2k) in this coefficient, a primitive root of order 2k acts on the
last k shifts by a left cyclic shift and one sign change. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step37
open FcWronskian
variable {n : ℕ}

def fcDirectionStart (i : Index n) : Fin (2*n) :=
  ⟨(finSumFinEquiv i).val, by rw [two_mul]; exact (finSumFinEquiv i).isLt⟩

def fcDirectionDegree (i : Index n) : ℕ :=
  2 * (2*n - (finSumFinEquiv i).val)

theorem fcDirectionDegree_pos (i : Index n) : 0 < fcDirectionDegree i :=
  Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (fcDirectionStart i).isLt)

theorem fcDirectionCurve_coordinates (i : Index n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (fcDirectionDegree i)) (t : ℂ) :
    fcSiteCoordinates n (fcDirectionCurve (fcDirectionStart i) ζ t) =
      Pi.single i (-(t ^ fcDirectionDegree i)) := by
  funext j
  have hj : (finSumFinEquiv j).val < 2*n := (fcDirectionStart j).isLt
  rw [fcSiteCoordinates, fcDirectionCurve_product _ hζ, coeff_sub,
    coeff_X_pow, ite_eq_right hj.ne, coeff_C_mul_X_pow, Pi.single_apply]
  by_cases he : j = i
  · subst j
    simp [fcDirectionStart, fcDirectionDegree]
  have hne : (finSumFinEquiv j).val ≠ (fcDirectionStart i).val :=
    fun e => he (finSumFinEquiv.injective (Fin.ext e))
  rw [ite_eq_right hne, ite_eq_right he, sub_zero]

theorem fcDirections (i : Index n) :
    0 < fcDirectionDegree i ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ (fcDirectionDegree i) ∧
      ∃ θ : ℂ → Fin (2*n) → ℂ, AnalyticAt ℂ θ 0 ∧ θ 0 = 0 ∧
        (∀ t, fcSiteCoordinates n (θ t) = Pi.single i (-(t ^ fcDirectionDegree i))) ∧
        ∀ᶠ t in 𝓝 0, θ (ζ*t) = fcShiftCycle (fcDirectionStart i) (θ t) := by
  have hd := fcDirectionDegree_pos i
  have hζ := Complex.isPrimitiveRoot_exp _ hd.ne'
  exact ⟨hd, _, hζ, fcDirectionCurve (fcDirectionStart i) _,
    fcDirectionCurve_analytic _ _, fcDirectionCurve_zero _ _,
    fcDirectionCurve_coordinates i hζ, fcDirectionCurve_cycle_of_primitive _ hζ⟩

end XXZ.Step37
