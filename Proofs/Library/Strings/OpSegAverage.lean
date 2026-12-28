import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Averaging the number of exceptions against normalized area.
For fixed N the excess above one tends to zero pointwise almost
everywhere and is bounded by N. Dominated convergence applied to
that excess gives the reverse Fatou bound used here.

The measure and all translations are explicit. The proof uses
tendsto_integral_filter_of_dominated_convergence and
MeasurePreserving.integral_comp' from mathlib v4.36.0 (Apache 2.0). -/
noncomputable section
namespace XXZ.StringsIX.Segment
open MeasureTheory Filter Finset
open scoped Topology
set_option maxHeartbeats 1200000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem integral_count {F : ℕ → X → ℝ} {C : ℝ}
    (hm : ∀ᶠ L in atTop, Measurable (F L))
    (hb : ∀ᶠ L in atTop, ∀ x, 0 ≤ F L x ∧ F L x ≤ C)
    (hp : ∀ᵐ x ∂μ, limsup (fun L => F L x) atTop ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, (∫ x, F L x ∂μ) < 1+ε := by
  let g (L : ℕ) (x : X) := max (F L x - 1) 0
  have hmeas : ∀ᶠ L in atTop, AEStronglyMeasurable (g L) μ := by
    filter_upwards [hm] with L h
    exact ((h.sub measurable_const).max measurable_const).aestronglyMeasurable
  have hbound : ∀ᶠ L in atTop, ∀ᵐ x ∂μ, ‖g L x‖ ≤ C := by
    filter_upwards [hb] with L h
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g L x from le_max_right _ _)]
    exact max_le (by linarith [(h x).2]) ((h x).1.trans (h x).2)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun L => g L x) atTop (𝓝 0) := by
    filter_upwards [hp] with x hx
    have hc : atTop.IsBoundedUnder (· ≤ ·) (fun L => F L x) :=
      ⟨C,hb.mono fun L h => (h x).2⟩
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
      lt_of_lt_of_le ha (le_max_right _ _),?_⟩
    intro b hb
    have h := eventually_lt_of_limsup_lt (hx.trans_lt (lt_add_of_pos_right _ hb)) hc
    exact h.mono fun L hL => max_lt (by linarith) hb
  have ht := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=g) (f:=fun _ => 0) (fun _ => C) hmeas hbound (integrable_const _) hlim
  rw [integral_zero] at ht
  intro ε hε
  filter_upwards [hm,hb,hmeas,hbound,ht.eventually (gt_mem_nhds hε)] with L hm' hb' hg hb'' he
  have hi : Integrable (F L) μ := (integrable_const C).mono' hm'.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb' x).1] using (hb' x).2)
  have hj : Integrable (g L) μ := (integrable_const C).mono' hg hb''
  have hle : (∫ x, F L x ∂μ) ≤ ∫ x, (1:ℝ) + g L x ∂μ := by
    refine integral_mono hi ((integrable_const _).add hj) (fun x => ?_)
    change F L x ≤ 1 + max (F L x - 1) 0
    linarith [le_max_left (F L x-1) 0]
  rw [integral_add (integrable_const (1:ℝ)) hj,integral_const] at hle
  simp only [probReal_univ,one_smul] at hle
  change (∫ x, g L x ∂μ) < ε at he
  linarith

variable {f : ℕ → X → ℝ} {R : ℕ → X ≃ᵐ X}

theorem translation_bound (hR : ∀ a, MeasurePreserving (R a) μ μ)
    (hm : ∀ᶠ L in atTop, Measurable (f L))
    (hb : ∀ᶠ L in atTop, ∀ x, 0 ≤ f L x ∧ f L x ≤ 1) (N : ℕ)
    (hp : ∀ᵐ x ∂μ, limsup (fun L => ∑ a ∈ range N, f L (R a x)) atTop ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, N * (∫ x, f L x ∂μ) < 1+ε := by
  let F (L : ℕ) (x : X) := ∑ a ∈ range N, f L (R a x)
  have hmeas : ∀ᶠ L in atTop, Measurable (F L) := by
    filter_upwards [hm] with L h
    exact Finset.measurable_fun_sum _ fun a _ => h.comp (R a).measurable
  have hbound : ∀ᶠ L in atTop, ∀ x, 0 ≤ F L x ∧ F L x ≤ N := by
    filter_upwards [hb] with L h x
    refine ⟨sum_nonneg fun a _ => (h _).1,?_⟩
    have hu : F L x ≤ ∑ _ ∈ range N, (1:ℝ) := sum_le_sum fun a _ => (h _).2
    simpa using hu
  filter_upwards [hm,hb,integral_count hmeas hbound hp ε hε] with L hm' hb' h
  have hi (a : ℕ) : Integrable (fun x => f L (R a x)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (hm'.comp (R a).measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb' _).1]
    exact (hb' _).2
  unfold F at h
  rw [integral_finsetSum _ (fun a _ => hi a)] at h
  simpa only [fun a => (hR a).integral_comp' (f L),sum_const,card_range,nsmul_eq_mul] using h

theorem translation_average (hR : ∀ a, MeasurePreserving (R a) μ μ)
    (hm : ∀ᶠ L in atTop, Measurable (f L))
    (hb : ∀ᶠ L in atTop, ∀ x, 0 ≤ f L x ∧ f L x ≤ 1)
    (hp : ∀ N, ∀ᵐ x ∂μ, limsup (fun L => ∑ a ∈ range N, f L (R a x)) atTop ≤ 1) :
    Tendsto (fun L => ∫ x, f L x ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => hb.mono fun _ h =>
    lt_of_lt_of_le hr (integral_nonneg fun x => (h x).1),?_⟩
  intro r hr
  obtain ⟨N,hN⟩ := exists_nat_gt (2/r)
  have hN' := (div_lt_iff₀ hr).mp hN
  filter_upwards [translation_bound hR hm hb N (hp N) (show (0:ℝ) < 1 by norm_num)] with L hL
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)]

#print axioms XXZ.StringsIX.Segment.integral_count
#print axioms XXZ.StringsIX.Segment.translation_bound
#print axioms XXZ.StringsIX.Segment.translation_average
end XXZ.StringsIX.Segment
end
