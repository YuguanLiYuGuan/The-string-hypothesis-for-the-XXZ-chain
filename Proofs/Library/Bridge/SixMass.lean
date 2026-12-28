import Bridge.SixMult

/-!
The numbers of the strings over an interval from the masses of the lines, 13b_precision.tex:312-318 with `eq:axisjump`, `eq:jump`
and `eq:terminal`.

`RootsTo` gives two-sided bounds for the number of the roots near a line (`line_total`), also if the lines are dense.  By the
multiplicities of `SixMult` the difference of the masses of the lines at the height of the last member of a string of type j and
at the height after it is the integral of ρ_j; for the two types of the last row of a finite table it is the mass of the first of
the two lines (`strP_ends`).

Main results: `rootsTo_upper`, `line_total`, `strP_ends`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw

/-! ### Upper bounds for the number of roots in a closed set -/

/-- The convergence `RootsTo` contains the upper bounds for closed sets. -/
theorem rootsTo_upper {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
    {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {N : ℕ → ℕ} {μ : Measure (X × Z)} [IsFiniteMeasure μ]
    (h : RootsTo P N w μ) {C : Set (X × Z)} (hC : IsClosed C) (hm : MeasurableSet C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | μ.real C + ε < (hits (w L ω) C : ℝ) / N L}) atTop (𝓝 0) := by
  have h1 := h.lower Cᶜ hC.isOpen_compl (ε/2) (by positivity)
  have h2 := h.total (ε/2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun L => zero_le) fun L => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_le] at hcon
  obtain ⟨h3, h4⟩ := hcon
  rw [mem_ofPred_eq] at hω
  have h5 : hits (w L ω) C + hits (w L ω) Cᶜ ≤ n L ω := by
    unfold hits
    rw [← ncard_union_eq ?_ (toFinite _) (toFinite _)]
    · exact (ncard_le_ncard (subset_univ _) (toFinite _)).trans (by rw [ncard_univ, Nat.card_fin])
    · rw [disjoint_left]
      rintro i ⟨q, hq, e⟩ ⟨q', hq', e'⟩
      rw [e] at e'
      exact hq' (Option.some.inj e' ▸ hq)
  have h6 : (hits (w L ω) C : ℝ) / N L + (hits (w L ω) Cᶜ : ℝ) / N L ≤ (n L ω : ℝ) / N L := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h5) (Nat.cast_nonneg _)
  have h7 := measureReal_add_measureReal_compl (μ := μ) hm
  have h8 := (abs_lt.1 h4).2
  linarith

/-! ### The totals over a piece -/
section Totals
variable {X Z ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {N : ℕ → ℕ} {μ : Measure (X × Z)}

/-- **The number of the roots over the components of a piece at one height** (13b_precision.tex:312-316).  Let U ⊂ J be open and
closed.  If λ₀ is small, then for every λ ≤ λ₀, with probability tending to one, every set R of roots which contains the roots
in U × B(θ,λ) and consists of roots in J × B̄(θ,λ₀) satisfies μ(U × {θ}) - δ ≤ |R|/N ≤ μ(J × {θ}) + δ.  Other heights may be
dense. -/
theorem line_total [IsFiniteMeasure μ] (h : RootsTo P N w μ) {U J : Set X} (hU : IsOpen U) (hJ : IsClosed J) (θ : Z)
    {δ : ℝ} (hδ : 0 < δ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → Tendsto (fun L => P L {ω | ¬ ∀ R : Set (Fin (n L ω)),
      {i | ∃ q ∈ U ×ˢ Metric.ball θ r, w L ω i = some q} ⊆ R →
      R ⊆ {i | ∃ q ∈ J ×ˢ Metric.closedBall θ r₀, w L ω i = some q} →
        μ.real (U ×ˢ {θ}) - δ ≤ (R.ncard : ℝ) / N L ∧ (R.ncard : ℝ) / N L ≤ μ.real (J ×ˢ {θ}) + δ}) atTop (𝓝 0) := by
  have h1 : Tendsto (μ ∘ fun r : ℝ => J ×ˢ Metric.closedBall θ r) (𝓝[>] 0) (𝓝 (μ (⋂ r > (0:ℝ), J ×ˢ Metric.closedBall θ r))) :=
    tendsto_measure_biInter_gt (fun r _ => (hJ.measurableSet.prod Metric.isClosed_closedBall.measurableSet).nullMeasurableSet)
      (fun r r' _ hr => prod_mono_right (Metric.closedBall_subset_closedBall hr)) ⟨1, one_pos, measure_ne_top _ _⟩
  have h2 : ⋂ r > (0:ℝ), J ×ˢ Metric.closedBall θ r = J ×ˢ {θ} := by
    ext ⟨x, y⟩
    simp only [mem_iInter, mem_prod, Metric.mem_closedBall, mem_singleton_iff]
    constructor
    · intro h3
      refine ⟨(h3 1 one_pos).1, dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => by
        rw [zero_add]; exact (h3 ε hε).2)⟩
    · rintro ⟨h3, rfl⟩ r hr
      exact ⟨h3, by rw [dist_self]; exact (gt_iff_lt.1 hr).le⟩
  rw [h2] at h1
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
  obtain ⟨r₀, h4, h5⟩ := ((h3.eventually_lt_const (show (μ (J ×ˢ {θ})).toReal < (μ (J ×ˢ {θ})).toReal + δ/2 by linarith)).and
    self_mem_nhdsWithin).exists
  refine ⟨r₀, h5, fun r hr => ?_⟩
  have a1 := h.lower (U ×ˢ Metric.ball θ r) (hU.prod Metric.isOpen_ball) δ hδ
  have a2 := rootsTo_upper h (hJ.prod Metric.isClosed_closedBall : IsClosed (J ×ˢ Metric.closedBall θ r₀))
    (hJ.measurableSet.prod Metric.isClosed_closedBall.measurableSet) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using a1.add a2)
    (fun L => zero_le) fun L => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt] at hcon
  refine hω fun R hR hR' => ?_
  have b1 : (hits (w L ω) (U ×ˢ Metric.ball θ r) : ℝ) ≤ R.ncard := by exact_mod_cast ncard_le_ncard hR (toFinite _)
  have b2 : (R.ncard : ℝ) ≤ hits (w L ω) (J ×ˢ Metric.closedBall θ r₀) := by exact_mod_cast ncard_le_ncard hR' (toFinite _)
  have b3 : μ.real (U ×ˢ {θ}) ≤ μ.real (U ×ˢ Metric.ball θ r) :=
    measureReal_mono (prod_mono_right (singleton_subset_iff.2 (Metric.mem_ball_self hr)))
  have b4 := div_le_div_of_nonneg_right b1 (Nat.cast_nonneg (α := ℝ) (N L))
  have b5 := div_le_div_of_nonneg_right b2 (Nat.cast_nonneg (α := ℝ) (N L))
  have b6 : μ.real (J ×ˢ Metric.closedBall θ r₀) < μ.real (J ×ˢ {θ}) + δ/2 := h4
  exact ⟨by linarith [hcon.1], by linarith [hcon.2]⟩

/-- **The densities from the line masses** (13b_precision.tex:316-318, `eq:axisjump`, `eq:jump`, `eq:terminal`): let the height θ
occur once more in the strings of the type i than the heights of the finite set E together, and equally often in the strings of
every other type.  Then the difference of the masses of these lines over A is ∫_A ρ_i.  For the two types of the last row of a
finite table E is empty, for all other types E consists of the height after the last member. -/
theorem strP_ends (hD : Dn lam len ρ) {A : Set X} (hA : MeasurableSet A) (i : ι) {θ : Z} {E : Finset Z} (hm : ∀ i',
    (mult len hgt i' {θ} : ℤ) - ∑ θ' ∈ E, (mult len hgt i' {θ'} : ℤ) = open Classical in if i' = i then 1 else 0) :
    (strP lam len hgt ρ).real (A ×ˢ {θ}) - ∑ θ' ∈ E, (strP lam len hgt ρ).real (A ×ˢ {θ'}) = ∫ x in A, ρ i x ∂lam := by
  classical
  have h1 := (strP_rect hD (hgt := hgt) hA (measurableSet_singleton θ)).sub
    (hasSum_sum fun θ' (_ : θ' ∈ E) => strP_rect hD (hgt := hgt) hA (measurableSet_singleton θ'))
  refine h1.unique ((hasSum_ite_eq i (∫ x in A, ρ i x ∂lam)).congr_fun fun i' => ?_)
  have h2 : ((mult len hgt i' {θ} : ℝ) - ∑ θ' ∈ E, (mult len hgt i' {θ'} : ℝ)) = if i' = i then 1 else 0 := by
    have := congrArg (Int.cast (R := ℝ)) (hm i')
    push_cast at this
    rw [this]
  rw [← Finset.sum_mul, ← sub_mul, h2]
  split_ifs with h3
  · rw [h3, one_mul]
  · rw [zero_mul]
end Totals

#print axioms rootsTo_upper
#print axioms line_total
#print axioms strP_ends

end XXZ.AnnalsGibbs.TBA.Bridge.Six
