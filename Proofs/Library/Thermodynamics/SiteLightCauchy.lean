import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy's formula yields a simultaneous estimate on the
smaller disk. The point at which an individual column is evaluated
is allowed to depend on the column. -/
noncomputable section
open Complex Metric Finset
open scoped Real
namespace XXZ.Step70.Fusion.Band
variable {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} {c : ℂ} {R K : ℝ}

theorem sum_on_disk (hR : 0<R) (hf : ∀ i, DifferentiableOn ℂ (f i) (closedBall c R))
    (hb : ∀ z ∈ sphere c R, (∑ i, ‖f i z‖) ≤ K)
    (w : ι → ℂ) (hw : ∀ i, w i ∈ closedBall c (R/2)) :
    (∑ i, ‖f i (w i)‖) ≤ 2*K := by
  let a := fun i => (‖f i (w i)‖:ℂ) / f i (w i)
  let g := fun i z => a i * f i z
  have hg (i : ι) : DifferentiableOn ℂ (g i) (closedBall c R) :=
    (differentiableOn_const _).mul (hf i)
  have ga (i : ι) (z : ℂ) : ‖g i z‖ ≤ ‖f i z‖ := by
    have h : ‖a i‖≤1 := by
      simp only [a,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
      exact div_self_le_one _
    rw [show g i z = a i*f i z from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have ge (i : ι) : g i (w i) = (‖f i (w i)‖:ℂ) := by
    by_cases h : f i (w i) = 0
    · simp [g,a,h]
    exact div_mul_cancel₀ _ h
  have gap (i : ι) (z : ℂ) (hz : z ∈ sphere c R) : R/2 ≤ ‖z-w i‖ := by
    rw [←dist_eq_norm]
    linarith [dist_triangle z (w i) c,mem_sphere.mp hz,mem_closedBall.mp (hw i)]
  let F := fun i z => (z-w i)⁻¹ • g i z
  have hint (i : ι) : CircleIntegrable (F i) c R := by
    have h₀ : ContinuousOn (fun z => (z-w i)⁻¹) (sphere c R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz =>
        norm_pos_iff.mp ((half_pos hR).trans_le (gap i z hz)))
    exact (h₀.smul ((hg i).continuousOn.mono sphere_subset_closedBall)).circleIntegrable hR.le
  have hi (i : ι) : ((2*π*I:ℂ)⁻¹ • ∮ z in C(c,R), F i z) = (‖f i (w i)‖:ℂ) := by
    rw [←ge i]
    exact ((hg i).mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (mem_ball.mpr ((mem_closedBall.mp (hw i)).trans_lt (half_lt_self hR)))
  have hB (z : ℂ) (hz : z ∈ sphere c R) : ‖∑ i, F i z‖ ≤ (R/2)⁻¹*K := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hb z hz) (by positivity)))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [show F i z = (z-w i)⁻¹ • g i z from rfl,norm_smul,norm_inv]
    exact mul_le_mul (inv_anti₀ (half_pos hR) (gap i z hz)) (ga i z) (norm_nonneg _) (by positivity)
  have H := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f:=fun z => ∑ i, F i z) hR.le hB
  rw [circleIntegral.integral_fun_sum (f:=F) (fun i _ => hint i),Finset.smul_sum] at H
  simp only [hi,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] at H
  exact H.trans_eq (by field_simp)

theorem finite_majorant (hR : 0<R) (hf : ∀ i, DifferentiableOn ℂ (f i) (closedBall c R))
    (hb : ∀ z ∈ sphere c R, (∑ i, ‖f i z‖) ≤ K) :
    ∃ b : ι → ℝ, (∀ i z, z ∈ closedBall c (R/2) → ‖f i z‖ ≤ b i) ∧
      (∑ i, b i) ≤ 2*K := by
  have h (i : ι) := (isCompact_closedBall c (R/2)).exists_isMaxOn
    (nonempty_closedBall.mpr (half_pos hR).le) ((hf i).continuousOn.norm.mono
      (closedBall_subset_closedBall (half_le_self hR.le)))
  choose w hw hm using h
  exact ⟨fun i => ‖f i (w i)‖,fun i _ hz => hm i hz,sum_on_disk hR hf hb w hw⟩

end XXZ.Step70.Fusion.Band
end
