import XXZ.PhaseFourLineDerivative
import XXZ.PhaseFourGAngleDensityMoment

/-! At the cut the positive density kernel is an approximate identity.
Use the first absolute moment already evaluated by the Clausen series. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles
variable (f : ℝ →ᵇ ℝ) (y : ℝ) {A : ℝ}

lemma linear_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f (x+y)-f y‖ ≤ ε+C*|x| := by
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x:=y)) ε he
  refine ⟨2*‖f‖/δ, fun x => ?_⟩
  rcases lt_or_ge |x| δ with hx|hx
  · have ha := h (x:=x+y) (by simpa [Real.dist_eq] using hx)
    rw [dist_eq_norm] at ha
    exact ha.le.trans (le_add_of_nonneg_right (by positivity))
  refine (norm_sub_le _ _).trans ?_
  have hb := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*‖f‖/δ)
  rw [div_mul_cancel₀ _ hd.ne'] at hb
  linarith [f.norm_coe_le_norm y,f.norm_coe_le_norm (x+y)]

lemma conv_int (hA : |A| < 1) :
    Integrable (fun x => densityKernel A x*f (x+y)) := by
  refine ((densityKernel_integrable hA).norm.mul_const ‖f‖).mono'
    ((densityKernel_integrable hA).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

lemma estimate (ha : A ∈ Ioo (0:ℝ) 1) {ε C : ℝ}
    (h : ∀ x : ℝ, ‖f (x+y)-f y‖ ≤ ε+C*|x|) :
    ‖conv f y A - A*f y‖ ≤ ε*A+C*(2*(clausen (π-π*A)/π)) := by
  have hA : |A| < 1 := by rw [abs_of_pos ha.1];exact ha.2
  have hi := densityKernel_integrable hA
  have h₁ := hi.const_mul ε
  have h₂ := (densityKernel_abs_integrable hA).const_mul C
  unfold conv
  nth_rw 2 [←densityKernel_integral hA]
  rw [←integral_mul_const,←integral_sub (conv_int _ _ hA) (hi.mul_const _)]
  refine (norm_integral_le_of_norm_le (h₁.add h₂) ?_).trans_eq ?_
  · filter_upwards with x
    simp only [Pi.add_apply]
    rw [←mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (densityKernel_pos ha _)]
    exact (mul_le_mul_of_nonneg_left (h x) (densityKernel_pos ha x).le).trans_eq (by ring)
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,densityKernel_integral hA,
    densityKernel_moment]

theorem conv_limit : Tendsto (conv f y) (𝓝[<] (1:ℝ)) (𝓝 (f y)) := by
  have ht : Tendsto (fun A : ℝ => A*f y) (𝓝[<] 1) (𝓝 (f y)) :=
    by simpa using (show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from
      nhdsWithin_le_nhds).mul_const (f y)
  have he : Tendsto (fun A => conv f y A-A*f y) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C,hC⟩ := linear_bound f y (half_pos hε)
    let Z := fun A : ℝ => ε/2*A+C*(2*(clausen (π-π*A)/π))
    have hc := continuous_clausen
    have hlim : Tendsto Z (𝓝[<] 1) (𝓝 (ε/2)) := by
      have hc' : Continuous Z := by unfold Z;fun_prop
      simpa [Z] using hc'.continuousWithinAt (x:=1) (s:=Iio 1) |>.tendsto
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1),
      hlim.eventually (gt_mem_nhds (half_lt_self hε))] with A ha hh
    rw [dist_zero_right]
    exact (estimate f y ha hC).trans_lt hh
  simpa using he.add ht

end XXZ.Step70.Angular
end
