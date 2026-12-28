import StringsIX.VertRate
import StringsIX.VertCancel

/-! §3 to §5.1. To obtain a logarithmic rate it suffices to integrate
the antisymmetric derivative. The product is only used at the endpoint. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open Complex Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 890000


variable {α : Type*} {l : Filter α} {s : α → ℝ} {v : ℂ} {y : ℝ}
  {A B : α → ℂ → ℂ} {d : ℝ → ℂ} {P : α → ℝ → ℂ}

theorem continuous_imbalance {F G : ℂ → ℂ} {n : ℝ}
    (ha : ∀ t ∈ uIcc 0 y, AnalyticAt ℂ F (vertical v t) ∧ F (vertical v t) ≠ 0 ∧
        AnalyticAt ℂ G (vertical v t) ∧ G (vertical v t) ≠ 0) :
    ContinuousOn (fun t => (imbalance n F G (vertical v t)).im) (uIcc 0 y) := by
  intro t ht
  obtain ⟨hF,hf,hG,hg⟩ := ha t ht
  have hv : Continuous (vertical v) := by unfold vertical;fun_prop
  have hc : ContinuousAt (imbalance n F G) (vertical v t) := by
    unfold imbalance
    simp only [logDeriv_apply]
    exact ((hG.deriv.continuousAt.div hG.continuousAt hg).sub
      (hF.deriv.continuousAt.div hF.continuousAt hf)).div_const _
  exact (Complex.continuous_im.continuousAt.comp (hc.comp hv.continuousAt)).continuousWithinAt

/-- Only the antisymmetric insertion has to be estimated before division.
Nonvanishing is inferred from the product on the high probability event. -/
def Difference (l : Filter α) (s : α → ℝ) (v : ℂ) (y : ℝ)
    (A B : α → ℂ → ℂ) (P : α → ℝ → ℂ) (d : ℝ → ℂ) : Prop :=
  TendstoUniformlyOn P (fun _ => 1) l (uIcc 0 y) ∧
  TendstoUniformlyOn (fun n t => P n t *
    (imbalance (s n) (A n) (B n) (vertical v t) - d t)) (fun _ => 0) l (uIcc 0 y) ∧
  (∀ᶠ n in l, ‖A n v‖ = ‖B n v‖ ∧ ∀ t ∈ uIcc 0 y,
    AnalyticAt ℂ (A n) (vertical v t) ∧ AnalyticAt ℂ (B n) (vertical v t) ∧
    (P n t ≠ 0 → A n (vertical v t) * B n (vertical v t) ≠ 0))

theorem Difference.limits {a b : ℝ} (he : Difference l s v y A B P d)
    (hc : ContinuousOn (fun t => (d t).im) (uIcc 0 y))
    (hr : Rate l s (fun n => A n (vertical v y) * B n (vertical v y)) (a+b)) :
    let m := (b-a)/2 + (∫ t in (0:ℝ)..y, (d t).im)
    Rate l s (fun n => A n (vertical v y)) (a+m) ∧
    Rate l s (fun n => B n (vertical v y)) (b-m) := by
  obtain ⟨hp,hd,hf⟩ := he
  have hn : ∀ᶠ n in l, ‖A n v‖ = ‖B n v‖ ∧ ∀ t ∈ uIcc 0 y,
      AnalyticAt ℂ (A n) (vertical v t) ∧ A n (vertical v t) ≠ 0 ∧
      AnalyticAt ℂ (B n) (vertical v t) ∧ B n (vertical v t) ≠ 0 := by
    filter_upwards [hf,prevent_zeros hp] with n h hne
    refine ⟨h.1, fun t ht => ?_⟩
    obtain ⟨ha,hb,hx⟩ := h.2 t ht
    have hr := hx (norm_pos_iff.mp (lt_trans (by norm_num) (hne t ht)))
    exact ⟨ha,left_ne_zero_of_mul hr,hb,right_ne_zero_of_mul hr⟩
  refine rate_of_contrast (contrast_limit (take_imaginary (divide_uniform hp hd))
    hc.intervalIntegrable ?_) hr ?_
  · filter_upwards [hn] with n h
    refine ⟨fun t ht => ?_, (continuous_imbalance h.2).intervalIntegrable,h.1⟩
    obtain ⟨ha,h₁,hb,h₂⟩ := h.2 t ht
    exact ⟨ha.differentiableAt,h₁,hb.differentiableAt,h₂⟩
  filter_upwards [hn] with n h
  exact ⟨(h.2 y right_mem_uIcc).2.1,(h.2 y right_mem_uIcc).2.2.2⟩

#print axioms Difference.limits
end XXZ.StringsIX.Segment.Plane.Origin
end
