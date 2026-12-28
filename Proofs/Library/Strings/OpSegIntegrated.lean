import StringsIX.OpSegAverage
import StringsIX.OpSegExpectation

/-! Translation of the initial edge into a longer strict segment.
The choice of the outer segment is pointwise and can depend on N.
Only the original exceptional event requires measurability. -/
noncomputable section
namespace XXZ.StringsIX
open MeasureTheory Filter Finset
open scoped Topology Classical
set_option maxHeartbeats 1300000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

namespace Prob
variable (w : Weights ι) (E : Sigma ι → X → Prop)

def event_probability (L : ℕ) (x : X) : ℝ :=
  ∑ u : ι L, if E ⟨L,u⟩ x then w.p L u else 0

theorem event_measurable (hE : ∀ y, MeasurableSet {x | E y x}) (L : ℕ) :
    Measurable (event_probability w E L) := by
  refine Finset.measurable_fun_sum _ fun u _ => ?_
  exact Measurable.ite (hE ⟨L,u⟩) measurable_const measurable_const

omit [MeasurableSpace X] in
theorem event_bound :
    ∀ᶠ L in atTop, ∀ x, 0 ≤ event_probability w E L x ∧ event_probability w E L x ≤ 1 := by
  filter_upwards [w.total] with L hL x
  refine ⟨sum_nonneg fun u _ => ?_,le_trans ?_ hL.le⟩
  · split <;> first | exact w.pos _ _ | exact le_rfl
  exact sum_le_sum fun u _ => by split <;> first | exact w.pos _ _ | exact le_rfl

end Prob

namespace Segment
variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {w : Prob.Weights ι} {E : Sigma ι → X → Prop} {R : ℕ → X ≃ᵐ X}
  {t : T} {N D : ℕ} {x : X}

/-- For almost all angles one can choose an enclosing strict segment.
The comparison uses only the implication from membership in E on the
good event. No independence of successive translates is required. -/
def Enclosed (w : Prob.Weights ι) (E : Sigma ι → X → Prop) (R : ℕ → X ≃ᵐ X)
    (t : T) (N D : ℕ) (x : X) : Prop :=
  ∃ (d : Data T (Sigma ι)) (i j b : ℕ), d.Comparisons i j ∧
    d.law t = Prob.large w ∧ (∀ᶠ y in d.law t, (y.1:ℝ) ≤ d.s t y) ∧
    i ≤ b ∧ b+N+D ≤ j ∧
    ∀ᶠ y in d.law t, ∀ a < N, E y (R a x) →
      Strict d.H (b+a) (b+a+D) ∧ Real.exp (-Real.sqrt y.1) <
        ‖Z (d.q t y) (d.h t y) (b+a) (b+a+D)-1‖ +
        ‖W (d.q t y) (d.h t y) (b+a) (b+a+D)-1‖

theorem Enclosed.translated_count (h : Enclosed w E R t N D x) :
    limsup (fun L => ∑ a ∈ range N, Prob.event_probability w E L (R a x)) atTop ≤ 1 := by
  obtain ⟨d,i,j,b,c,hw,hs,hb,hj,he⟩ := h
  let S := (range N).image fun a => b+a
  have hS : ∀ a ∈ S, i ≤ a ∧ a+D ≤ j := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [mem_range] at hu
    omega
  refine Prob.expected_count_le_one w (range N) (fun y a => E y (R a x)) ?_
  rw [← hw]
  filter_upwards [c.count_exp t hs D S hS,he] with y hy h
  rw [card_le_one] at hy ⊢
  intro a ha a' ha'
  obtain ⟨ha,ha'₁⟩ := mem_filter.mp ha
  obtain ⟨ha',ha'₂⟩ := mem_filter.mp ha'
  apply Nat.add_left_cancel (n:=b)
  apply hy
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,h a (mem_range.mp ha) ha'₁⟩
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨a',ha',rfl⟩,h a' (mem_range.mp ha') ha'₂⟩

theorem enclosed_limsup (hR : ∀ a, MeasurePreserving (R a) μ μ)
    (hE : ∀ y, MeasurableSet {x | E y x}) (hN : 0 < N)
    (h : ∀ᵐ x ∂μ, Enclosed w E R t N D x) :
    limsup (fun L => ∫ x, Prob.event_probability w E L x ∂μ) atTop ≤ 1 / (N:ℝ) := by
  have hc : atTop.IsCoboundedUnder (· ≤ ·) (fun L => ∫ x, Prob.event_probability w E L x ∂μ) :=
    isCoboundedUnder_le_of_eventually_le atTop (x:=(0:ℝ))
    ((Prob.event_bound w E).mono fun L hL => integral_nonneg fun x => (hL x).1)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => limsup_le_of_le hc ?_
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hε : 0 < y * N - 1 := sub_pos.mpr ((div_lt_iff₀ hn).mp hy)
  filter_upwards [translation_bound hR (Eventually.of_forall (Prob.event_measurable w E hE))
    (Prob.event_bound w E) N (h.mono fun _ => Enclosed.translated_count) hε] with L hL
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith

theorem enclosed_average (hR : ∀ a, MeasurePreserving (R a) μ μ)
    (hE : ∀ y, MeasurableSet {x | E y x})
    (h : ∀ N, ∀ᵐ x ∂μ, Enclosed w E R t N D x) :
    Tendsto (fun L => ∫ x, Prob.event_probability w E L x ∂μ) atTop (𝓝 0) :=
  translation_average hR (Eventually.of_forall (Prob.event_measurable w E hE))
    (Prob.event_bound w E) fun N => (h N).mono fun _ => Enclosed.translated_count

#print axioms XXZ.StringsIX.Segment.Enclosed.translated_count
#print axioms XXZ.StringsIX.Segment.enclosed_limsup
#print axioms XXZ.StringsIX.Segment.enclosed_average
end Segment
end XXZ.StringsIX
end
