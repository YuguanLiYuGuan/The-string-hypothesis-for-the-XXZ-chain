import StringsIX.OpSegIntegrated

/-! Pass from conditional high-probability estimates to the product
of the sampling law and area measure. Errors on a separate event
of vanishing integrated probability may be discarded. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open MeasureTheory Filter Finset
open scoped Topology Classical
set_option maxHeartbeats 1100000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {w : Weights ι} {E G : Sigma ι → X → Prop}

theorem event_integrable (w : Weights ι) (hE : ∀ y, MeasurableSet {x | E y x}) :
    ∀ᶠ L in atTop, Integrable (event_probability w E L) μ := by
  filter_upwards [event_bound w E] with L hL
  refine (integrable_const (1:ℝ)).mono' (event_measurable w E hE L).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hL x).1]
  exact (hL x).2

theorem integrated_large (hE : ∀ y, MeasurableSet {x | E y x})
    (h : ∀ᵐ x ∂μ, ∀ᶠ y in large w, ¬ E y x) :
    Tendsto (fun L => ∫ x, event_probability w E L x ∂μ) atTop (𝓝 0) := by
  have hh : ∀ᵐ x ∂μ, Tendsto (fun L => event_probability w E L x) atTop (𝓝 0) := by
    filter_upwards [h] with x hx
    rw [eventually_iff] at hx
    apply hx.congr
    intro L
    unfold fail event_probability
    refine sum_congr rfl fun i _ => ?_
    by_cases he : E ⟨L,i⟩ x <;> simp [he]
  have hb : ∀ᶠ L in atTop, ∀ᵐ x ∂μ, ‖event_probability w E L x‖ ≤ 1 := by
    filter_upwards [event_bound w E] with L hL
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hL x).1]
    exact (hL x).2
  have ht := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=event_probability w E) (f:=fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun L => (event_measurable w E hE L).aestronglyMeasurable)
    hb (integrable_const _) hh
  rwa [integral_zero] at ht

theorem integrated_except (hE : ∀ y, MeasurableSet {x | E y x})
    (hG : ∀ y, MeasurableSet {x | G y x})
    (he : Tendsto (fun L => ∫ x, event_probability w E L x ∂μ) atTop (𝓝 0))
    (h : ∀ᵐ x ∂μ, ∀ᶠ y in large w, G y x → E y x) :
    Tendsto (fun L => ∫ x, event_probability w G L x ∂μ) atTop (𝓝 0) := by
  let B (y : Sigma ι) (x : X) := G y x ∧ ¬ E y x
  have hB : ∀ y, MeasurableSet {x | B y x} := fun y => (hG y).inter (hE y).compl
  have hb := integrated_large hB (w:=w) (μ:=μ) (h.mono fun _ hx =>
    hx.mono fun _ hy hg => hg.2 (hy hg.1))
  have ht := he.add hb
  rw [add_zero] at ht
  refine squeeze_zero' ((event_bound w G).mono fun _ hl => integral_nonneg fun x => (hl x).1) ?_ ht
  filter_upwards [event_integrable (μ:=μ) w hE,event_integrable (μ:=μ) w hG,
    event_integrable (μ:=μ) w hB] with L h₁ h₂ h₃
  rw [← integral_add h₁ h₃]
  apply integral_mono h₂ (h₁.add h₃)
  intro x
  change event_probability w G L x ≤ event_probability w E L x + event_probability w B L x
  rw [event_probability,event_probability,event_probability,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : E ⟨L,i⟩ x <;> by_cases hj : G ⟨L,i⟩ x <;> simp [B,hi,hj,w.pos L i]

#print axioms XXZ.StringsIX.Prob.integrated_large
#print axioms XXZ.StringsIX.Prob.integrated_except
end XXZ.StringsIX.Prob
end
