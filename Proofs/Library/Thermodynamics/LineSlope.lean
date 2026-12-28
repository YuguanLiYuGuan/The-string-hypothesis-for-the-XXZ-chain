import XXZ.PhaseFourLineConv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! One-sided derivative at the end of a period and a uniform Lipschitz
constant on the closed interval. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles
variable (f : ℝ →ᵇ ℝ) (y : ℝ)

lemma cont_angle : Continuous (potential f y) :=
  show Continuous ((fun p : ℝ × ℝ => potential f p.1 p.2) ∘ (fun x : ℝ => (y,x))) from
    (potential_cont f).comp (continuous_const.prodMk continuous_id)

lemma secant {x z : ℝ} (h : x < z) (hx : -1 ≤ x) (hz : z ≤ 1) :
    ∃ A ∈ Ioo x z, π^2*conv f y A = (potential f y z-potential f y x)/(z-x) :=
  exists_hasDerivAt_eq_slope _ (fun t => π^2 * conv f y t) h (cont_angle f y).continuousOn
    (fun t ht => potential_deriv f y (abs_lt.mpr ⟨hx.trans_lt ht.1, ht.2.trans_le hz⟩))

lemma lip_lt {x z : ℝ} (h : x < z) (hx : -1 ≤ x) (hz : z ≤ 1) :
    ‖potential f y z-potential f y x‖ ≤ π^2*‖f‖*‖z-x‖ := by
  obtain ⟨A,hA,hv⟩ := secant f y h hx hz
  rw [←(eq_div_iff (sub_pos.mpr h).ne').mp hv,norm_mul,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (conv_bound _ _ (abs_lt.mpr ⟨hx.trans_lt hA.1,hA.2.trans_le hz⟩))
    (sq_nonneg _)) (norm_nonneg _)

lemma lip {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    ‖potential f y z-potential f y x‖ ≤ π^2*‖f‖*‖z-x‖ := by
  rcases lt_trichotomy x z with h|h|h
  · exact lip_lt f y h (abs_le.mp hx).1 (abs_le.mp hz).2
  · simp [h]
  rw [norm_sub_rev,norm_sub_rev z]
  exact lip_lt f y h (abs_le.mp hz).1 (abs_le.mp hx).2

lemma edge :
    Tendsto (fun h => (potential f y (1-h)-potential f y 1)/h)
      (𝓝[>] (0:ℝ)) (𝓝 (-(π^2*f y))) := by
  have hv : Tendsto (fun A => -(π^2*conv f y A)) (𝓝[<] 1) (𝓝 (-(π^2*f y))) :=
    ((conv_limit f y).const_mul _).neg
  rw [tendsto_def]
  intro S hS
  obtain ⟨a,ha,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hv hS)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (1-a) by exact lt_min zero_lt_one (sub_pos.mpr ha))] with x hx
  have hx₁ := hx.1
  obtain ⟨hx₂,hx₃⟩ := lt_min_iff.mp hx.2
  obtain ⟨A,hA,he⟩ := secant f y (by linarith : 1-x < 1) (by linarith) le_rfl
  have hv' : -(π^2*conv f y A) ∈ S := h ⟨by linarith [hA.1], hA.2⟩
  rwa [he,←neg_div,neg_sub,sub_sub_cancel] at hv'

end XXZ.Step70.Angular
end
