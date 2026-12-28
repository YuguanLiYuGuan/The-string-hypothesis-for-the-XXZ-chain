import XXZ.FcEtaleEval
import XXZ.FcGeneric

/-! A single polynomial in the target coordinates excludes every
critical value. Specialize to the free-end coefficient map. -/
noncomputable section
open MvPolynomial Matrix
namespace XXZ.Step37

namespace WeightedMap
variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)

theorem generic_jacobian [DecidableEq σ] [Module.Finite (ring f) (MvPolynomial σ ℂ)] :
    ∃ b : MvPolynomial σ ℂ, b ≠ 0 ∧ ∀ y x : σ → ℂ, eval y b ≠ 0 →
      (∀ i, eval x (f i) = y i) → (jacobianAt f x).det ≠ 0 := by
  obtain ⟨b, hb, h⟩ := avoid f (jacobian_det_ne f)
  refine ⟨b, hb, fun y x hy he => ?_⟩
  rw [← jacobian_det_eval]
  exact h y x hy he

theorem generic_fderiv [Module.Finite (ring f) (MvPolynomial σ ℂ)] :
    ∃ b : MvPolynomial σ ℂ, b ≠ 0 ∧ ∀ y x : σ → ℂ, eval y b ≠ 0 →
      (∀ i, eval x (f i) = y i) →
        Function.Bijective (fderiv ℂ (fun z i => eval z (f i)) x) := by
  classical
  obtain ⟨b, hb, h⟩ := generic_jacobian f
  exact ⟨b, hb, fun y x hy he => bijective_fderiv_of_det f x (h y x hy he)⟩

end WeightedMap

namespace FcWronskian
open WeightedMap
variable {n : ℕ}

private theorem mapCoeff_as_eval (n : ℕ) (z : ℂ) :
    mapCoeff n z = fun y i => eval y (coordinate z i) :=
  funext fun x => funext fun i => (coordinate_eval _ i x).symm

theorem differentiable_mapCoeff (n : ℕ) (z : ℂ) : Differentiable ℂ (mapCoeff n z) := by
  rw [mapCoeff_as_eval]
  exact differentiable_eval _

theorem fderiv_mapCoeff (z : ℂ) (x v : Index n → ℂ) :
    fderiv ℂ (mapCoeff n z) x v = jacobianAt (coordinate z) x *ᵥ v := by
  rw [mapCoeff_as_eval]
  exact fderiv_eval _ _ _

theorem generic_mapCoeff_jacobian (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ b : MvPolynomial (Index n) ℂ, b ≠ 0 ∧ ∀ y x : Index n → ℂ, eval y b ≠ 0 →
      mapCoeff n (Complex.cosh η) x = y →
        (jacobianAt (coordinate (Complex.cosh η)) x).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ (mapCoeff n (Complex.cosh η)) x) := by
  have hfin := finite_coordinate_ring n hη
  obtain ⟨b,hb,h⟩ := generic_jacobian (coordinate (n := n) (Complex.cosh η))
  refine ⟨b,hb,fun y x hy he => ?_⟩
  have hd := h y x hy (fun i => (coordinate_eval _ i x).trans (congrFun he i))
  exact ⟨hd, by rw [mapCoeff_as_eval]; exact bijective_fderiv_of_det _ x hd⟩

end FcWronskian
end XXZ.Step37
