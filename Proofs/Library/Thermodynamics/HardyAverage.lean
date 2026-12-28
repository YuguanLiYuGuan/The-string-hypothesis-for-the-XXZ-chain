import XXZ.PhaseFourHardyModes
import Mathlib.Analysis.Complex.MeanValue

/-! The analytic mean value formula gives the constant and the negative Fourier
coefficients without choosing any eigenvectors in the moving fibre. -/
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

def z (R : ℝ) (t : T) : ℂ := R * fourier 1 t

@[simp] theorem norm_z (hR : 0 < R) (t : T) : ‖z R t‖ = R := by
  rw [z,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hR]

theorem z_mem (hR : 0 < R) (t : T) : z R t ∈ closedBall (0:ℂ) R := by
  rw [mem_closedBall,dist_zero_right,norm_z hR]

theorem z_map (R a : ℝ) : z R a = circleMap 0 R a := by
  rw [z,fourier_coe_apply,circleMap,zero_add]
  congr 2
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem z_pow (hR : 0 < R) (d : ℕ) (t : T) :
    (z R t / R)^d = fourier (d:ℤ) t := by
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [z,mul_div_cancel_left₀ _ hr]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

theorem average (hR : 0 < R) {f : ℂ → E}
    (ha : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    (∫ t, f (z R t) ∂μ) = f 0 := by
  have he : DiffContOnCl ℂ f (ball (0:ℂ) |R|) := by
    rw [abs_of_pos hR]
    exact ⟨ha.differentiableOn.mono ball_subset_closedBall,
      ha.continuousOn.mono closure_ball_subset_closedBall⟩
  have heq : (∫ t, f (z R t) ∂μ) = fourierCoeff (fun t : T => f (z R t)) 0 := by
    simp only [fourierCoeff,neg_zero,fourier_zero,one_smul]
  rw [heq,fourierCoeff_eq_intervalIntegral _ 0 0,← he.circleAverage (R:=R)]
  simp only [Real.circleAverage,one_div,zero_add,neg_zero,fourier_zero,one_smul,z_map]

theorem test_mode (hR : 0 < R) {A : ℂ → Op}
    (ha : AnalyticOnNhd ℂ A (closedBall 0 R)) {U : C(T,Op)}
    (he : ∀ t, U t = A (z R t)) (v : E) {j k : ℤ} (hk : k ≤ j) :
    coef k (times U (mode j v)) = if k=j then A 0 v else 0 := by
  let d := (j-k).toNat
  have hd : (d:ℤ) = j-k := Int.toNat_of_nonneg (by omega)
  let f : ℂ → E := fun x => (x/R)^d • A x v
  have hf : AnalyticOnNhd ℂ f (closedBall 0 R) := by
    intro x hx
    exact ((analyticAt_id.div_const).pow _).smul (((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp (ha x hx))
  rw [coef_eq,fourierCoeff]
  refine Eq.trans (integral_congr_ae (g:=fun t => f (z R t)) ?_) ?_
  · filter_upwards [mode_ae j v,applied U (mode j v)] with t h₁ h₂
    dsimp only [f]
    rw [h₂,h₁,map_smul,← mul_smul,← fourier_add,he,z_pow hR,hd,sub_eq_neg_add]
  · rw [average hR hf]
    by_cases h : k=j
    · simp [f,h,d]
    · have : d ≠ 0 := by omega
      simp [f,this,h]

end XXZ.Step65.Hardy
end
