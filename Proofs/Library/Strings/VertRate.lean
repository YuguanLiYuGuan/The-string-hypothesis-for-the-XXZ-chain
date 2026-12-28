import StringsIX.VertDiff

/-! §3 to §5.1. To obtain a logarithmic rate it suffices to integrate
the antisymmetric derivative. The product is only used at the endpoint. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open Complex Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 890000

variable {α : Type*} {l : Filter α} {s : α → ℝ} {v : ℂ} {y : ℝ}
  {A B : α → ℂ → ℂ} {d : ℝ → ℝ}

theorem contrast_limit
    (hu : TendstoUniformlyOn
      (fun n t => (imbalance (s n) (A n) (B n) (vertical v t)).im) d l (uIcc 0 y))
    (hc : IntervalIntegrable d volume 0 y)
    (he : ∀ᶠ n in l, (∀ t ∈ uIcc 0 y, DifferentiableAt ℂ (A n) (vertical v t) ∧
        A n (vertical v t) ≠ 0 ∧ DifferentiableAt ℂ (B n) (vertical v t) ∧
        B n (vertical v t) ≠ 0) ∧
      IntervalIntegrable (fun t => (imbalance (s n) (A n) (B n) (vertical v t)).im) volume 0 y ∧
      ‖A n v‖ = ‖B n v‖) :
    Tendsto (fun n => contrast (s n) (A n) (B n) (vertical v y)) l
      (𝓝 (∫ t in (0:ℝ)..y, d t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/(|y|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [he,Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn hne
  rw [← contrast_integral (s n) hn.1 hn.2.1 hn.2.2,dist_eq_norm,
      ← intervalIntegral.integral_sub hn.2.1 hc]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C:=δ) ?_)
  · rw [sub_zero]
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  intro t ht
  have h := hne t (uIoc_subset_uIcc ht)
  rw [dist_comm,dist_eq_norm] at h
  exact h.le

theorem rate_of_contrast {a b d₀ : ℝ}
    (hc : Tendsto (fun n => contrast (s n) (A n) (B n) (vertical v y)) l (𝓝 d₀))
    (hp : Rate l s (fun n => A n (vertical v y) * B n (vertical v y)) (a+b))
    (hn : ∀ᶠ n in l, A n (vertical v y) ≠ 0 ∧ B n (vertical v y) ≠ 0) :
    Rate l s (fun n => A n (vertical v y)) (a+((b-a)/2+d₀)) ∧
    Rate l s (fun n => B n (vertical v y)) (b-((b-a)/2+d₀)) := by
  unfold Rate at *
  constructor
  · rw [show a+((b-a)/2+d₀) = (a+b)/2+d₀ by ring]
    refine ((hp.div_const 2).add hc).congr' ?_
    filter_upwards [hn] with n h
    simp only [contrast,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.1)
      (norm_ne_zero_iff.mpr h.2)]
    ring
  rw [show b-((b-a)/2+d₀) = (a+b)/2-d₀ by ring]
  refine ((hp.div_const 2).sub hc).congr' ?_
  filter_upwards [hn] with n h
  simp only [contrast,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.1)
    (norm_ne_zero_iff.mpr h.2)]
  ring

#print axioms contrast_limit
#print axioms rate_of_contrast
end XXZ.StringsIX.Segment.Plane.Origin
end
