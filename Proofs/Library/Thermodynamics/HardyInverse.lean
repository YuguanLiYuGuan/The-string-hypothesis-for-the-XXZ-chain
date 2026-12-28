import XXZ.PhaseFourHardyMult
import Mathlib.Analysis.Analytic.Constructions

/-! An invertible analytic multiplier and its inverse preserve the Hardy space. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y

open Metric
variable {R : ℝ}

omit [CompleteSpace E] in
theorem times_product {A B : C(T, Op)} (hi : ∀ t, A t * B t = 1) :
    times A * times B = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change times A (times B x) = x
  apply Lp.ext
  filter_upwards [applied A (times B x),applied B x] with t h h'
  rw [h,h']
  exact DFunLike.congr_fun (hi t) _

theorem times_adjoint {A B : C(T, Op)} (hi : ∀ t, star (A t) = B t) :
    star (times A) = times B := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [applied A y,applied B x] with t h h'
  rw [h,h',← hi,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι
theorem inverse_times (hR : 0 < R) {A : ℂ → F →L[ℂ] F}
    (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) (hu : ∀ x ∈ closedBall (0 : ℂ) R, IsUnit (A x)) :
    IsUnit (times (symbol hR ha)) ∧
    ∀ x, times (symbol hR ha) x ∈ positive → x ∈ positive := by
  have hi : AnalyticOnNhd ℂ (Ring.inverse ∘ A) (closedBall 0 R) :=
    fun x hx => (show AnalyticAt ℂ Ring.inverse (A x) from
      analyticAt_inverse (𝕜:=ℂ) (hu x hx).unit).comp (ha x hx)
  have hl : times (symbol hR hi) * times (symbol hR ha) = 1 :=
    times_product (fun t => Ring.inverse_mul_cancel _ (hu _ (z_mem hR t)))
  have hr : times (symbol hR ha) * times (symbol hR hi) = 1 :=
    times_product (fun t => Ring.mul_inverse_cancel _ (hu _ (z_mem hR t)))
  refine ⟨⟨⟨_,_,hr,hl⟩,rfl⟩,fun x hx => ?_⟩
  have he : times (symbol hR hi) (times (symbol hR ha) x) = x := DFunLike.congr_fun hl _
  exact he ▸ pos_times hR hi hx

end XXZ.Step65.Hardy
end
