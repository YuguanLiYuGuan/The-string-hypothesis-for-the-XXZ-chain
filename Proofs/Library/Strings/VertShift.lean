import StringsIX.VertDivide

/-! The vertical logarithmic derivative test is unchanged by a
constant nonzero multiplier on both factors, and by transporting
the sector Gibbs law into the full table. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open Filter Set
open scoped Topology
set_option maxHeartbeats 600000

variable {α β : Type*} {l : Filter α} {s : α → ℝ} {v : ℂ} {y : ℝ}
  {A B : α → ℂ → ℂ} {d : ℝ → ℂ} {P : α → ℝ → ℂ}

theorem Difference.project {s' : β → ℝ} {A' B' : β → ℂ → ℂ} {P' : β → ℝ → ℂ}
    (i : α → β)
    (h : Difference l (s' ∘ i) v y (A' ∘ i) (B' ∘ i) (P' ∘ i) d) :
    Difference (Filter.map i l) s' v y A' B' P' d :=
  ⟨fun e he => h.1 e he, fun e he => h.2.1 e he, h.2.2⟩

lemma mult_preserves {F F' : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0)
    (he : ∀ u : ℂ, u.re ≠ 0 → F' u = k * F u) (hv : v.re ≠ 0) :
    logDeriv F' v = logDeriv F v ∧ (AnalyticAt ℂ F v → AnalyticAt ℂ F' v) := by
  have eq : F' =ᶠ[𝓝 v] (fun u => k * F u) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_ne hv] with u hu using he u hu
  exact ⟨(logDeriv_congr_nhds eq).eq_of_nhds.trans (logDeriv_const_mul v k hk),
    fun hf => (analyticAt_const.mul hf).congr eq.symm⟩

theorem Difference.scale_both {A' B' : α → ℂ → ℂ} (h : Difference l s v y A B P d)
    (hv : v.re ≠ 0) (k : α → ℂ) (hk : ∀ r, k r ≠ 0)
    (ha : ∀ r u, u.re ≠ 0 → A' r u = k r * A r u)
    (hb : ∀ r u, u.re ≠ 0 → B' r u = k r * B r u) :
    Difference l s v y A' B' P d := by
  have hx (t : ℝ) : (vertical v t).re ≠ 0 := by simpa [vertical] using hv
  refine ⟨h.1,h.2.1.congr ?_,?_⟩
  · filter_upwards with r t _
    simp only [imbalance,(mult_preserves (hk r) (ha r) (hx t)).1,
      (mult_preserves (hk r) (hb r) (hx t)).1]
  filter_upwards [h.2.2] with r hr
  refine ⟨by rw [ha r v hv,hb r v hv,norm_mul,norm_mul,hr.1],fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hr.2 t ht
  refine ⟨(mult_preserves (hk r) (ha r) (hx t)).2 h₁,
    (mult_preserves (hk r) (hb r) (hx t)).2 h₂, fun hp => ?_⟩
  rw [ha r _ (hx t),hb r _ (hx t)]
  obtain ⟨e,f⟩ := mul_ne_zero_iff.mp (h₃ hp)
  exact mul_ne_zero (mul_ne_zero (hk r) e) (mul_ne_zero (hk r) f)

#print axioms Difference.project
#print axioms Difference.scale_both
end XXZ.StringsIX.Segment.Plane.Origin
end
