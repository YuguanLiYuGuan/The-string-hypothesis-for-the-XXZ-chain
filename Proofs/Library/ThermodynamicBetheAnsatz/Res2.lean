import AnnalsGibbs.ClaudeTBARes
import AnnalsGibbs.ClaudeTBASplitA2

/-!
The passage to the limit in N_*/(rL) (11_resonance.tex:171-196, 256-265).

`Van 𝔉 D P g`: the functions g_{L,ω}(p) tend to zero in measure along the lengths of the filter 𝔉, for the product of the law P_L
of the sample ω and the area on compact subsets of D.  Convergence of the absolute means at almost every fixed point implies it
(`Van.of_mean`), and so does convergence in probability that is uniform on compact subsets of an open set of ℂ (`Van.of_prob`).
`prob_deriv` is Cauchy's estimate in this setting.

`Terms` collects the limits of the terms of (5.15) for the eigenvalues: p_s → 1, M_1'/(rL) → mμ_0 + μ_s (5.18), J_h/(rL) → j,
λ_∂/(rL) → 0, C/h → 0, ∂_wC/(rL h) → 0 and p_s A'/(rLA) → U.  Then

* `Terms.nav`: (5.19), N_*/(rL) → mμ_0 + μ_s - (1+m)j/2 + U;
* `Terms.sum_rule`: (5.20), μ_0 + μ_s = j - U, if m = 1 and N_* = 0;
* `Terms.off_resonance`: (5.21) and (5.23), P/(rL) → (U + μ_s - μ_0)/2, if m ≠ 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Res
open Seg Lim Inv

/-! ### Convergence in measure -/

section Van
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {𝔉 : Filter ℕ} {D : Set (ℝ × ℝ)} {P : ∀ L, Measure (Ω L)}

/-- The functions g_{L,ω}(p) tend to zero in measure along the lengths of 𝔉, for the product of the law P_L and the area, on
compact subsets of D. -/
def Van (𝔉 : Filter ℕ) (D : Set (ℝ × ℝ)) (P : ∀ L, Measure (Ω L)) (g : ∀ L, Ω L → ℝ × ℝ → ℂ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => ∫⁻ ω, volume {p | p ∈ K ∧ ε ≤ ‖g L ω p‖} ∂P L) 𝔉 (𝓝 0)

theorem Van.mono {g : ∀ L, Ω L → ℝ × ℝ → ℂ} (h : Van 𝔉 D P g) {𝔊 : Filter ℕ} (hG : 𝔊 ≤ 𝔉) : Van 𝔊 D P g :=
  fun K hK hKD ε hε => (h K hK hKD ε hε).mono_left hG

/-- The two parity classes, or any other two classes of lengths. -/
theorem Van.sup {g : ∀ L, Ω L → ℝ × ℝ → ℂ} {𝔊 : Filter ℕ} (h : Van 𝔉 D P g) (h' : Van 𝔊 D P g) : Van (𝔉 ⊔ 𝔊) D P g :=
  fun K hK hKD ε hε => (h K hK hKD ε hε).sup (h' K hK hKD ε hε)

variable [∀ L, DiscreteMeasurableSpace (Ω L)] {f f₁ f₂ g : ∀ L, Ω L → ℝ × ℝ → ℂ}

/-- The criterion for all limits below: on a compact set g is small wherever f₁ and f₂ are small. -/
theorem Van.of_two (h₁ : Van 𝔉 D P f₁) (h₂ : Van 𝔉 D P f₂)
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in 𝔉, ∀ ω, ∀ᵐ p : ℝ × ℝ,
      p ∈ K → ‖f₁ L ω p‖ < δ → ‖f₂ L ω p‖ < δ → ‖g L ω p‖ < ε) : Van 𝔉 D P g := by
  intro K hK hKD ε hε
  obtain ⟨δ, hδ, h3⟩ := h K hK hKD ε hε
  have h4 := (h₁ K hK hKD δ hδ).add (h₂ K hK hKD δ hδ)
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (Eventually.of_forall fun L => zero_le) ?_
  filter_upwards [h3] with L hL
  rw [← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono fun ω => (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hL ω] with p hp h5
  by_contra h7
  have h8 : ¬ (p ∈ K ∧ δ ≤ ‖f₁ L ω p‖) ∧ ¬ (p ∈ K ∧ δ ≤ ‖f₂ L ω p‖) := not_or.1 h7
  exact absurd h5.2 (not_le.2 (hp h5.1 (not_le.1 fun h9 => h8.1 ⟨h5.1, h9⟩) (not_le.1 fun h9 => h8.2 ⟨h5.1, h9⟩)))

theorem Van.of_one (h₁ : Van 𝔉 D P f)
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in 𝔉, ∀ ω, ∀ᵐ p : ℝ × ℝ,
      p ∈ K → ‖f L ω p‖ < δ → ‖g L ω p‖ < ε) : Van 𝔉 D P g :=
  h₁.of_two h₁ fun K hK hKD ε hε => by
    obtain ⟨δ, hδ, h3⟩ := h K hK hKD ε hε
    exact ⟨δ, hδ, h3.mono fun L hL ω => (hL ω).mono fun p hp h1 h2 _ => hp h1 h2⟩

theorem Van.congr (h₁ : Van 𝔉 D P f) (h : ∀ᶠ L in 𝔉, ∀ ω, ∀ᵐ p : ℝ × ℝ, p ∈ D → g L ω p = f L ω p) : Van 𝔉 D P g :=
  h₁.of_one fun K _ hKD ε hε => ⟨ε, hε, h.mono fun L hL ω => (hL ω).mono fun p hp h1 h2 => by rwa [hp (hKD h1)]⟩

theorem Van.add (h₁ : Van 𝔉 D P f₁) (h₂ : Van 𝔉 D P f₂) : Van 𝔉 D P fun L ω p => f₁ L ω p + f₂ L ω p :=
  h₁.of_two h₂ fun K _ _ ε hε => ⟨ε/2, half_pos hε, Eventually.of_forall fun L ω => ae_of_all _ fun p _ h1 h2 =>
    (norm_add_le _ _).trans_lt (by linarith)⟩

theorem Van.neg (h₁ : Van 𝔉 D P f) : Van 𝔉 D P fun L ω p => -f L ω p :=
  h₁.of_one fun K _ _ ε hε => ⟨ε, hε, Eventually.of_forall fun L ω => ae_of_all _ fun p _ h1 => by rwa [norm_neg]⟩

theorem Van.sub (h₁ : Van 𝔉 D P f₁) (h₂ : Van 𝔉 D P f₂) : Van 𝔉 D P fun L ω p => f₁ L ω p - f₂ L ω p :=
  (h₁.add h₂.neg).congr (Eventually.of_forall fun _ _ => ae_of_all _ fun _ _ => sub_eq_add_neg _ _)

theorem Van.mul (h₁ : Van 𝔉 D P f₁) (h₂ : Van 𝔉 D P f₂) : Van 𝔉 D P fun L ω p => f₁ L ω p * f₂ L ω p :=
  h₁.of_two h₂ fun K _ _ ε hε => ⟨min 1 ε, lt_min one_pos hε, Eventually.of_forall fun L ω => ae_of_all _ fun p _ h1 h2 => by
    rw [norm_mul]
    calc ‖f₁ L ω p‖ * ‖f₂ L ω p‖ ≤ 1 * ‖f₂ L ω p‖ :=
          mul_le_mul_of_nonneg_right (h1.le.trans (min_le_left _ _)) (norm_nonneg _)
      _ < ε := by rw [one_mul]; exact h2.trans_le (min_le_right _ _)⟩

/-- c is bounded on compact subsets of D, uniformly in the length and the sample. -/
def LocB (D : Set (ℝ × ℝ)) (c : ∀ L, Ω L → ℝ × ℝ → ℂ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ D → ∃ C : ℝ, ∀ L ω, ∀ p ∈ K, ‖c L ω p‖ ≤ C

theorem LocB.of_cont {c : ℝ × ℝ → ℂ} (h : ContinuousOn c D) : LocB D fun L (_ : Ω L) p => c p := fun K hK hKD => by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.mono hKD)
  exact ⟨C, fun L ω p hp => hC p hp⟩

theorem Van.bmul {c : ∀ L, Ω L → ℝ × ℝ → ℂ} (hc : LocB D c) (h₁ : Van 𝔉 D P f) : Van 𝔉 D P fun L ω p => c L ω p * f L ω p :=
  h₁.of_one fun K hK hKD ε hε => by
    obtain ⟨C, hC⟩ := hc K hK hKD
    have hC0 : 0 < |C| + 1 := by positivity
    refine ⟨ε / (|C| + 1), div_pos hε hC0, Eventually.of_forall fun L ω => ae_of_all _ fun p hp h1 => ?_⟩
    rw [norm_mul]
    calc ‖c L ω p‖ * ‖f L ω p‖ ≤ (|C| + 1) * ‖f L ω p‖ := mul_le_mul_of_nonneg_right
          ((hC L ω p hp).trans ((le_abs_self C).trans (by linarith))) (norm_nonneg _)
      _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left h1 hC0
      _ = ε := by field_simp

/-- A locally bounded function divided by n(L) → ∞. -/
theorem Van.of_div {c : ∀ L, Ω L → ℝ × ℝ → ℂ} (hc : LocB D c) {n : ℕ → ℝ} (hn : Tendsto n 𝔉 atTop) :
    Van 𝔉 D P fun L ω p => c L ω p / (n L : ℂ) := by
  intro K hK hKD ε hε
  obtain ⟨C, hC⟩ := hc K hK hKD
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_gt_atTop ((|C| + 1) / ε), hn.eventually_gt_atTop 0] with L h1 h2
  rw [eq_comm, lintegral_eq_zero_iff Measurable.of_discrete]
  refine ae_of_all _ fun ω => ?_
  have h3 : {p | p ∈ K ∧ ε ≤ ‖c L ω p / (n L : ℂ)‖} = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have h4 := hp.2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le, le_div_iff₀ h2] at h4
    rw [div_lt_iff₀ hε] at h1
    have h5 := (hC L ω p hp.1).trans (le_abs_self C)
    linarith
  change volume {p | p ∈ K ∧ ε ≤ ‖c L ω p / (n L : ℂ)‖} = 0
  rw [h3, measure_empty]

/-- Division by functions that tend to one. -/
theorem Van.div_one {c : ℝ × ℝ → ℂ} (hc : LocB D fun L (_ : Ω L) p => c p) {u v : ∀ L, Ω L → ℝ × ℝ → ℂ}
    (hu : Van 𝔉 D P fun L ω p => u L ω p - 1) (h : Van 𝔉 D P fun L ω p => u L ω p * v L ω p - c p) :
    Van 𝔉 D P fun L ω p => v L ω p - c p := hu.of_two h fun K hK hKD ε hε => by
  obtain ⟨C, hC⟩ := hc K hK hKD
  have hC0 : 0 < |C| + 1 := by positivity
  refine ⟨min (1/2) (ε / (2 * (|C| + 1) + 2)), lt_min (by norm_num) (by positivity), Eventually.of_forall fun L ω =>
    ae_of_all _ fun p hp h1 h2 => ?_⟩
  have h3 := h1.trans_le (min_le_left _ _)
  have h4 := h1.trans_le (min_le_right _ _)
  have h5 := h2.trans_le (min_le_right _ _)
  have h6 : 1/2 ≤ ‖u L ω p‖ := by
    have h7 := norm_sub_norm_le (1:ℂ) (1 - u L ω p)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h7
    linarith
  have hu0 : u L ω p ≠ 0 := norm_pos_iff.1 (by linarith)
  have h8 : ‖c p‖ ≤ |C| + 1 := (hC L ω p hp).trans ((le_abs_self C).trans (by linarith))
  have h9 : v L ω p - c p = ((u L ω p * v L ω p - c p) - c p * (u L ω p - 1)) / u L ω p := by field_simp; ring
  set δ := ε / (2 * (|C| + 1) + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  rw [h9, norm_div, div_lt_iff₀ (by linarith)]
  calc ‖(u L ω p * v L ω p - c p) - c p * (u L ω p - 1)‖ ≤ ‖u L ω p * v L ω p - c p‖ + ‖c p‖ * ‖u L ω p - 1‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ ‖u L ω p * v L ω p - c p‖ + (|C| + 1) * δ :=
        add_le_add le_rfl (mul_le_mul h8 h4.le (norm_nonneg _) hC0.le)
    _ < δ + (|C| + 1) * δ := by linarith
    _ = ε * (1/2) := by rw [hδ]; field_simp; ring
    _ ≤ ε * ‖u L ω p‖ := mul_le_mul_of_nonneg_left h6 hε.le

/-- Uniqueness: a continuous function that does not depend on the length and the sample and tends to zero in measure on an open
set vanishes there. -/
theorem Van.eq_zero [∀ L, IsProbabilityMeasure (P L)] [NeBot 𝔉] (hD : IsOpen D) {c : ℝ × ℝ → ℂ} (hc : ContinuousOn c D)
    (h : Van 𝔉 D P fun _ _ p => c p) {p : ℝ × ℝ} (hp : p ∈ D) : c p = 0 := by
  by_contra h0
  have hε : 0 < ‖c p‖ / 2 := half_pos (norm_pos_iff.2 h0)
  have h1 : ∀ᶠ x in 𝓝 p, x ∈ D ∧ ‖c p‖ / 2 ≤ ‖c x‖ := (hD.eventually_mem hp).and
    (((hc.continuousAt (hD.mem_nhds hp)).norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 h0)))).mono fun x hx => hx.le)
  obtain ⟨K, hK, hKs, hKn⟩ : ∃ K ∈ 𝓝 p, K ⊆ {x | x ∈ D ∧ ‖c p‖ / 2 ≤ ‖c x‖} ∧ IsCompact K := by
    obtain ⟨K, h2, h3, h4⟩ := local_compact_nhds h1
    exact ⟨K, h2, h3, h4⟩
  have h2 := h K hKn (fun x hx => (hKs hx).1) _ hε
  have h3 : {x | x ∈ K ∧ ‖c p‖ / 2 ≤ ‖c x‖} = K := by
    ext x; exact ⟨fun h => h.1, fun h => ⟨h, (hKs h).2⟩⟩
  simp only [h3, lintegral_const, measure_univ, mul_one] at h2
  have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
  exact (Measure.measure_pos_of_mem_nhds volume hK).ne' (by simpa using h4.symm)

end Van

/-! ### Convergence in measure from probabilities and means -/

section From
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {𝔉 : Filter ℕ} {D : Set (ℝ × ℝ)}
  {P : ∀ L, Measure (Ω L)}

/-- Convergence to zero in probability, uniformly on compact sets, implies convergence in measure. -/
theorem Van.of_prob (h𝔉 : 𝔉 ≤ atTop) {U : Set ℂ} {g : ∀ L, Ω L → ℂ → ℂ} (h : ProbZero P U g) {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    (hU : MapsTo w D U) : Van 𝔉 D P fun L ω p => g L ω (w p) := by
  intro K hK hKD ε hε
  have h1 := (h (w '' K) (hK.image hw) (by rintro _ ⟨p, hp, rfl⟩; exact hU (hKD hp)) ε hε).mono_left h𝔉
  have h2 := ENNReal.Tendsto.const_mul (a := volume K) h1 (.inr hK.measure_lt_top.ne)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun L => zero_le) fun L => ?_
  beta_reduce
  rw [← lintegral_indicator_const MeasurableSet.of_discrete]
  refine lintegral_mono fun ω => ?_
  by_cases h3 : ω ∈ {ω | ∃ ζ ∈ w '' K, ε ≤ ‖g L ω ζ‖}
  · rw [indicator_of_mem h3]; exact measure_mono fun p hp => hp.1
  · rw [indicator_of_notMem h3]
    have h4 : {p | p ∈ K ∧ ε ≤ ‖g L ω (w p)‖} = ∅ := eq_empty_of_forall_notMem fun p hp => h3 ⟨w p, mem_image_of_mem w hp.1, hp.2⟩
    rw [h4, measure_empty]

theorem Van.of_mean_meas [∀ L, Countable (Ω L)] [∀ L, IsProbabilityMeasure (P L)] [𝔉.IsCountablyGenerated]
    {g : ∀ L, Ω L → ℝ × ℝ → ℂ} (hg : ∀ L ω, Measurable (g L ω))
    (h : ∀ᵐ p : ℝ × ℝ, p ∈ D → Tendsto (fun L => ∫⁻ ω, ‖g L ω p‖ₑ ∂P L) 𝔉 (𝓝 0)) :
    Van 𝔉 D P g := by
  intro K hK hKD ε hε
  have e0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have mS : ∀ L ω, MeasurableSet {p | p ∈ K ∧ ε ≤ ‖g L ω p‖} := fun L ω =>
    hK.measurableSet.inter (measurableSet_le measurable_const (hg L ω).norm)
  -- Tonelli
  have h1 : ∀ L, ∫⁻ ω, volume {p | p ∈ K ∧ ε ≤ ‖g L ω p‖} ∂P L = ∫⁻ p in K, P L {ω | ε ≤ ‖g L ω p‖} := fun L => by
    have m1 : Measurable fun x : Ω L × (ℝ × ℝ) =>
        ({p | p ∈ K ∧ ε ≤ ‖g L x.1 p‖} : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ≥0∞) x.2 :=
      measurable_from_prod_countable_right fun ω => measurable_one.indicator (mS L ω)
    calc ∫⁻ ω, volume {p | p ∈ K ∧ ε ≤ ‖g L ω p‖} ∂P L
        = ∫⁻ ω, (∫⁻ p, ({p | p ∈ K ∧ ε ≤ ‖g L ω p‖} : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ≥0∞) p) ∂P L :=
          lintegral_congr fun ω => (lintegral_indicator_one (mS L ω)).symm
      _ = ∫⁻ p, ∫⁻ ω, ({p | p ∈ K ∧ ε ≤ ‖g L ω p‖} : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ≥0∞) p ∂P L :=
          lintegral_lintegral_swap m1.aemeasurable
      _ = ∫⁻ p, K.indicator (fun p => P L {ω | ε ≤ ‖g L ω p‖}) p := lintegral_congr fun p => by
          by_cases hp : p ∈ K
          · rw [indicator_of_mem hp, ← lintegral_indicator_one MeasurableSet.of_discrete]
            exact lintegral_congr fun ω => by simp [indicator, hp]
          · rw [indicator_of_notMem hp]; simp [indicator, hp]
      _ = _ := lintegral_indicator hK.measurableSet _
  simp only [h1]
  have h2 := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume.restrict K) (l := 𝔉)
    (F := fun L p => P L {ω | ε ≤ ‖g L ω p‖}) (f := fun _ => 0) (fun _ => 1) (Eventually.of_forall fun L => ?_)
    (Eventually.of_forall fun L => ae_of_all _ fun p => prob_le_one) (by simpa using hK.measure_lt_top.ne) ?_
  · simpa using h2
  · have m2 : Measurable fun x : Ω L × (ℝ × ℝ) => ({p | ε ≤ ‖g L x.1 p‖} : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ≥0∞) x.2 :=
      measurable_from_prod_countable_right fun ω => measurable_one.indicator (measurableSet_le measurable_const (hg L ω).norm)
    refine (Measurable.lintegral_prod_left' (μ := P L) m2).aemeasurable.congr (ae_of_all _ fun p => ?_)
    beta_reduce
    rw [← lintegral_indicator_one MeasurableSet.of_discrete]
    exact lintegral_congr fun ω => by simp [indicator]
  · rw [ae_restrict_iff' hK.measurableSet]
    filter_upwards [h] with p hp hpK
    have h3 := ENNReal.Tendsto.div_const (hp (hKD hpK)) (b := ENNReal.ofReal ε) (.inr e0)
    rw [ENNReal.zero_div] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun L => zero_le) fun L => ?_
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (Measurable.of_discrete (f := fun ω => ‖g L ω p‖ₑ)).aemeasurable e0 ENNReal.ofReal_ne_top)
    change ENNReal.ofReal ε ≤ ‖g L ω p‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hω

/-- Convergence of the absolute means at almost every fixed point of D implies convergence in measure (Tonelli, Markov, dominated
convergence).  The sample spaces are countable, they are the eigenbases of the chain. -/
theorem Van.of_mean [∀ L, Countable (Ω L)] [∀ L, IsProbabilityMeasure (P L)] [𝔉.IsCountablyGenerated] (hD : MeasurableSet D)
    {g : ∀ L, Ω L → ℝ × ℝ → ℂ} (hg : ∀ L ω, AEMeasurable (g L ω) (volume.restrict D))
    (h : ∀ᵐ p : ℝ × ℝ, p ∈ D → Tendsto (fun L => ∫⁻ ω, ‖g L ω p‖ₑ ∂P L) 𝔉 (𝓝 0)) : Van 𝔉 D P g := by
  have e1 : ∀ L ω, ∀ᵐ p : ℝ × ℝ, p ∈ D → g L ω p = (hg L ω).mk _ p := fun L ω => (ae_restrict_iff' hD).1 (hg L ω).ae_eq_mk
  have e2 : ∀ᵐ p : ℝ × ℝ, ∀ L, ∀ ω, p ∈ D → g L ω p = (hg L ω).mk _ p := ae_all_iff.2 fun L => ae_all_iff.2 fun ω => e1 L ω
  refine (Van.of_mean_meas (g := fun L ω => (hg L ω).mk _) (fun L ω => (hg L ω).measurable_mk) ?_).congr
    (Eventually.of_forall fun L ω => e1 L ω)
  filter_upwards [h, e2] with p h1 h2 hp
  exact (h1 hp).congr fun L => lintegral_congr fun ω => by rw [h2 L ω hp]

/-- Cauchy's estimate: if holomorphic functions tend to zero in probability, uniformly on compact sets, then so do their
derivatives. -/
theorem prob_deriv {U : Set ℂ} (hU : IsOpen U) {g : ∀ L, Ω L → ℂ → ℂ} (hg : ∀ L ω, DifferentiableOn ℂ (g L ω) U)
    (h : ProbZero P U g) : ProbZero P U fun L ω => deriv (g L ω) := by
  intro K hK hKU ε hε
  obtain ⟨ρ, hρ, hKρ⟩ := hK.exists_cthickening_subset_open hU hKU
  refine prob_mono (h _ hK.cthickening hKρ (ε * ρ / 2) (by positivity)) (Eventually.of_forall fun L ω ⟨ζ, h1, h2⟩ => ?_)
  by_contra h3
  have h4 : ∀ ξ ∈ cthickening ρ K, ‖g L ω ξ‖ < ε * ρ / 2 := fun ξ hξ => not_le.1 fun h5 => h3 ⟨ξ, hξ, h5⟩
  have h5 : closedBall ζ ρ ⊆ cthickening ρ K := closedBall_subset_cthickening h1 ρ
  have h6 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := g L ω) hρ
    (((hg L ω).mono (h5.trans hKρ)).diffContOnCl_ball Subset.rfl) fun ξ hξ => (h4 ξ (h5 (sphere_subset_closedBall hξ))).le
  have h7 : ε * ρ / 2 / ρ = ε / 2 := by field_simp
  rw [h7] at h6
  linarith

end From

/-! ### (5.19)-(5.23) -/

section Nav
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {𝔉 : Filter ℕ} {D : Set (ℝ × ℝ)}
  {P : ∀ L, Measure (Ω L)} {n : ℕ → ℝ} {ps M J lam C' C U' N Pl : ∀ L, Ω L → ℝ × ℝ → ℂ} {m j U μ₀ μ₁ : ℝ × ℝ → ℂ}

/-- The limits of the terms of N_*/(rL) (11_resonance.tex:172-183), in measure, with the names of the eigenvalues: `ps` is p_s,
`M` is M_1', `J` is J_h, `lam` is λ_∂, `C'` is ω_* ∂_wC/h, `C` is ω_* C/h and `U'` is B_* ∂_wA/(h h_s). -/
structure Terms (𝔉 : Filter ℕ) (D : Set (ℝ × ℝ)) (P : ∀ L, Measure (Ω L)) (n : ℕ → ℝ) (ps M J lam C' C U' : ∀ L, Ω L → ℝ × ℝ → ℂ)
    (m j U μ₀ μ₁ : ℝ × ℝ → ℂ) : Prop where
  ps : Van 𝔉 D P fun L ω p => ps L ω p - 1
  M : Van 𝔉 D P fun L ω p => M L ω p / (n L : ℂ) - (m p * μ₀ p + μ₁ p)
  J : Van 𝔉 D P fun L ω p => J L ω p / (n L : ℂ) - j p
  lam : Van 𝔉 D P fun L ω p => lam L ω p / (n L : ℂ)
  C' : Van 𝔉 D P fun L ω p => C' L ω p / (n L : ℂ)
  C : Van 𝔉 D P C
  U' : Van 𝔉 D P fun L ω p => U' L ω p / (n L : ℂ) - U p
  cm : ContinuousOn m D
  cj : ContinuousOn j D
  cU : ContinuousOn U D
  c₀ : ContinuousOn μ₀ D
  c₁ : ContinuousOn μ₁ D

/-- **(5.19).**  N_*/(rL) → mμ_0 + μ_s - (1+m)j/2 + U. -/
theorem Terms.nav (T : Terms 𝔉 D P n ps M J lam C' C U' m j U μ₀ μ₁)
    (hN : ∀ᶠ L in 𝔉, ∀ ω, ∀ᵐ p : ℝ × ℝ, p ∈ D → N L ω p =
      ps L ω p * (M L ω p - ((1 + m p) * J L ω p / 2 + lam L ω p) - C' L ω p) + U' L ω p * (1 + C L ω p)) :
    Van 𝔉 D P fun L ω p => N L ω p / (n L : ℂ) - (m p * μ₀ p + μ₁ p - (1 + m p) / 2 * j p + U p) := by
  have c1 : ContinuousOn (fun p => (1 + m p) / 2) D := (continuousOn_const.add T.cm).div_const 2
  have c2 : ContinuousOn (fun p => m p * μ₀ p + μ₁ p - (1 + m p) / 2 * j p) D := ((T.cm.mul T.c₀).add T.c₁).sub (c1.mul T.cj)
  have X := (T.M.sub (T.J.bmul (LocB.of_cont c1))).sub (T.lam.add T.C')
  have Y := (((T.ps.bmul (LocB.of_cont c2)).add X).add (T.ps.mul X)).add
    ((T.U'.add (T.C.bmul (LocB.of_cont T.cU))).add (T.U'.mul T.C))
  refine Y.congr (hN.mono fun L hL ω => (hL ω).mono fun p hp hpD => ?_)
  rw [hp hpD]
  ring

/-- **(5.20).**  For a chain with m = 1 and N_* = 0, for example with free ends, (5.19) gives μ_0 + μ_s = j - U. -/
theorem Terms.sum_rule [∀ L, IsProbabilityMeasure (P L)] [NeBot 𝔉] (hD : IsOpen D)
    (T : Terms 𝔉 D P n ps M J lam C' C U' m j U μ₀ μ₁) (hm : ∀ p ∈ D, m p = 1)
    (hN : ∀ᶠ L in 𝔉, ∀ ω, ∀ᵐ p : ℝ × ℝ, p ∈ D → ps L ω p * (M L ω p - ((1 + m p) * J L ω p / 2 + lam L ω p) - C' L ω p) +
      U' L ω p * (1 + C L ω p) = 0) {p : ℝ × ℝ} (hp : p ∈ D) : μ₀ p + μ₁ p = j p - U p := by
  have h1 := T.nav (N := fun _ _ _ => 0) (hN.mono fun L hL ω => (hL ω).mono fun p h1 h2 => (h1 h2).symm)
  have c1 : ContinuousOn (fun p => m p * μ₀ p + μ₁ p - (1 + m p) / 2 * j p + U p) D :=
    (((T.cm.mul T.c₀).add T.c₁).sub (((continuousOn_const.add T.cm).div_const 2).mul T.cj)).add T.cU
  have h2 := Van.eq_zero (P := P) (𝔉 := 𝔉) hD c1
    (h1.neg.congr (Eventually.of_forall fun L ω => ae_of_all _ fun p _ => by rw [zero_div, zero_sub, neg_neg])) hp
  rw [hm p hp] at h2
  linear_combination h2

/-- **(5.21) and (5.23) off resonance.**  If N_* = (1-m) p_s P by (5.16), m ≠ 1, and (5.20) holds, then P/(rL) → 𝒫 with
𝒫 = (U + μ_s - μ_0)/2. -/
theorem Terms.off_resonance (T : Terms 𝔉 D P n ps M J lam C' C U' m j U μ₀ μ₁) (h20 : ∀ p ∈ D, μ₀ p + μ₁ p = j p - U p)
    (hm : ∀ p ∈ D, m p ≠ 1)
    (hN : ∀ᶠ L in 𝔉, ∀ ω, ∀ᵐ p : ℝ × ℝ, p ∈ D → ps L ω p * (M L ω p - ((1 + m p) * J L ω p / 2 + lam L ω p) - C' L ω p) +
      U' L ω p * (1 + C L ω p) = (1 - m p) * ps L ω p * Pl L ω p) :
    Van 𝔉 D P fun L ω p => Pl L ω p / (n L : ℂ) - (U p + μ₁ p - μ₀ p) / 2 := by
  have h1 := T.nav (N := fun L ω p => (1 - m p) * ps L ω p * Pl L ω p)
    (hN.mono fun L hL ω => (hL ω).mono fun p h1 h2 => (h1 h2).symm)
  have c0 : ContinuousOn (fun p => (1 - m p)⁻¹) D :=
    (continuousOn_const.sub T.cm).inv₀ fun p hp h0 => hm p hp (sub_eq_zero.1 h0).symm
  have c2 : ContinuousOn (fun p => (U p + μ₁ p - μ₀ p) / 2) D := ((T.cU.add T.c₁).sub T.c₀).div_const 2
  refine Van.div_one (LocB.of_cont c2) T.ps ((h1.bmul (LocB.of_cont c0)).congr
    (Eventually.of_forall fun L ω => ae_of_all _ fun p hp => ?_))
  have h3 : 1 - m p ≠ 0 := fun h0 => hm p hp (sub_eq_zero.1 h0).symm
  have h4 := h20 p hp
  field_simp
  linear_combination (1 + m p) * h4

end Nav

#print axioms Van.of_prob
#print axioms Van.of_mean
#print axioms prob_deriv
#print axioms Terms.nav
#print axioms Terms.sum_rule
#print axioms Terms.off_resonance

end XXZ.AnnalsGibbs.TBA.Res
