import AnnalsGibbs.ClaudeTBACauchyPl
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-! Differentiate the Fourier integral in the open strip, then extend
the real derivative to its closure. The integrand and its derivative
are those of ClaudeTBACauchyPl.fext_diff. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


variable {Φ : ℝ → ℂ} {b : ℝ}

def weighted (Φ : ℝ → ℂ) (n : ℕ) (κ : ℝ) : ℂ := Φ κ * (-(κ * I)) ^ n

def op (v : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ v

theorem fext_cont (hΦ : Decay b Φ) : ContinuousOn (fext Φ) {w : ℂ | |w.im| ≤ b} := by
  unfold fext
  apply continuousOn_const.mul
  refine continuousOn_of_dominated (bound := fun κ => 2 * (Real.cosh (b*κ) * ‖Φ κ‖))
    (fun w _ => meas_wave hΦ.1 w) (fun w hw => ?_) (hΦ.2.const_mul 2) ?_
  · refine Eventually.of_forall fun κ => ?_
    rw [norm_mul, norm_wave]
    exact (mul_le_mul_of_nonneg_left (exp_le_cosh hw) (norm_nonneg _)).trans_eq (by ring)
  · refine Eventually.of_forall fun κ => Continuous.continuousOn ?_
    fun_prop

theorem fext_interior (n : ℕ) (hΦ : Decay b (weighted Φ n)) (hΨ : Decay b (weighted Φ (n+1)))
    {w₀ : ℂ} (hw : |w₀.im| < b) :
    HasFDerivAt (fext (weighted Φ n)) (op (fext (weighted Φ (n+1)) w₀)) w₀ := by
  let Ξ := weighted Φ n
  let Ψ := weighted Φ (n+1)
  let s := {w : ℂ | |w.im| < b}
  have hs : s ∈ 𝓝 w₀ := (isOpen_lt continuous_im.abs continuous_const).mem_nhds hw
  have hd : ∀ (κ : ℝ) (w : ℂ), HasDerivAt (fun w => Ξ κ * cexp (-(κ * w * I)))
      (Ψ κ * cexp (-(κ * w * I))) w := by
    intro κ w
    have h1 : HasDerivAt (fun w : ℂ => -(κ * w * I)) (-(κ * I)) w := by
      have h2 := (hasDerivAt_id w).const_mul (-(κ * I) : ℂ)
      rw [mul_one] at h2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change -((κ:ℂ) * w * I) = -(κ * I) * w
      ring
    refine ((h1.cexp).const_mul (Ξ κ)).congr_deriv ?_
    unfold Ξ Ψ weighted
    rw [pow_succ]; ring
  have hbd : ∀ (κ : ℝ) (w : ℂ), w ∈ s →
      ‖Ψ κ * cexp (-(κ * w * I))‖ ≤ 2 * (Real.cosh (b * κ) * ‖Ψ κ‖) := by
    intro κ w h
    rw [norm_mul, norm_wave]
    exact (mul_le_mul_of_nonneg_left (exp_le_cosh (le_of_lt h)) (norm_nonneg _)).trans_eq (by ring)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun w (κ : ℝ) => Ξ κ * cexp (-(κ * w * I)))
    (F' := fun w (κ : ℝ) => Ψ κ * cexp (-(κ * w * I)))
    (bound := fun κ => 2 * (Real.cosh (b * κ) * ‖Ψ κ‖)) hs
    (Eventually.of_forall fun w => meas_wave hΦ.1 w) (fext_int hΦ hw.le)
    (meas_wave hΨ.1 w₀) (Eventually.of_forall hbd) (hΨ.2.const_mul _)
    (Eventually.of_forall fun κ w _ => hd κ w)
  have h₁ : HasDerivAt (fext Ξ) (fext Ψ w₀) w₀ := h.2.const_mul _
  refine (h₁.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext z
  change z * fext Ψ w₀ = fext Ψ w₀ * z
  exact mul_comm _ _

#print axioms fext_cont
#print axioms fext_interior
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
