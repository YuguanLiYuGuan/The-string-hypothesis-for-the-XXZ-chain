import AnnalsGibbs.ClaudeTBABare
import AnnalsGibbs.ClaudeTBAEnergy
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
The energy from the rapidities (14_limits.tex, end of Section 7.1), general part.  A string measure is
Σ_i Σ_{k=1}^{n_i} (pt_{i,k})_*(ρ_i dx).  If the values E(pt_{i,k}(x)) of a function with poles add up over a string to
a uniformly bounded a_i(x), then the integral of E over {r ≥ δ} tends to Σ_i ∫ a_i ρ_i as δ ↓ 0.  For fixed δ
the integral over {r ≥ δ} is weakly continuous at a measure without mass on {r = δ}.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Raw

/-- The function E restricted to r ≥ δ. -/
def cut {Y : Type*} (E : Y → ℂ) (r : Y → ℝ) (δ : ℝ) (y : Y) : ℂ := if δ ≤ r y then E y else 0

section StringMeasure
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ] [Countable ι]

/-- Σ_i Σ_{k=1}^{n_i} (pt_{i,k})_*(ρ_i dx). -/
def strT (μ : Measure X) (n : ι → ℕ) (pt : ι → ℕ → X → Y) (ρ : ι → X → ℝ) : Measure Y :=
  Measure.sum fun i => ∑ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)

/-- Nonnegative integrable densities with Σ_i n_i ∫ρ_i < ∞. -/
structure Dn (μ : Measure X) (n : ι → ℕ) (ρ : ι → X → ℝ) : Prop where
  int : ∀ i, 1 ≤ n i → Integrable (ρ i) μ
  nonneg : ∀ i, 1 ≤ n i → ∀ᵐ x ∂μ, 0 ≤ ρ i x
  summ : Summable fun i => (n i : ℝ) * ∫ x, ρ i x ∂μ

variable {n : ι → ℕ} {pt : ι → ℕ → X → Y} {ρ : ι → X → ℝ}

theorem strT_univ (h : Dn μ n ρ) (hp : ∀ i k, Measurable (pt i k)) :
    strT μ n pt ρ univ = ENNReal.ofReal (∑' i, (n i : ℝ) * ∫ x, ρ i x ∂μ) := by
  unfold strT
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have h1 : ∀ i, (∑ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) univ =
      ENNReal.ofReal ((n i : ℝ) * ∫ x, ρ i x ∂μ) := by
    intro i
    rw [FunLike.coe_sum, Finset.sum_apply]
    rcases Nat.eq_zero_or_pos (n i) with e | e
    · rw [e]; simp
    · have h2 : ∀ k ∈ Finset.Icc 1 (n i), ((μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) univ =
          ENNReal.ofReal (∫ x, ρ i x ∂μ) := by
        intro k _
        rw [Measure.map_apply (hp i k) MeasurableSet.univ, preimage_univ,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ofReal_integral_eq_lintegral_ofReal (h.int i e) (h.nonneg i e)]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [h1]
  refine (ENNReal.ofReal_tsum_of_nonneg (fun i => ?_) h.summ).symm
  rcases Nat.eq_zero_or_pos (n i) with e | e
  · rw [e]; simp
  · exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae (h.nonneg i e))

theorem strT_finite (h : Dn μ n ρ) (hp : ∀ i k, Measurable (pt i k)) : IsFiniteMeasure (strT μ n pt ρ) :=
  ⟨by rw [strT_univ h hp]; exact ENNReal.ofReal_lt_top⟩

/-- Integration of a bounded measurable function against the string measure. -/
theorem strT_hasSum (h : Dn μ n ρ) (hp : ∀ i k, Measurable (pt i k)) {f : Y → ℂ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ p, ‖f p‖ ≤ C) :
    HasSum (fun i => ∑ k ∈ Finset.Icc 1 (n i), ∫ x, (ρ i x : ℂ) * f (pt i k x) ∂μ) (∫ y, f y ∂(strT μ n pt ρ)) := by
  haveI := strT_finite h hp
  have hint : Integrable f (strT μ n pt ρ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  have h1 := hasSum_integral_measure (μ := fun i => ∑ k ∈ Finset.Icc 1 (n i),
    (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) hint
  have e : (fun i => ∑ k ∈ Finset.Icc 1 (n i), ∫ x, (ρ i x : ℂ) * f (pt i k x) ∂μ) =
      fun i => ∫ y, f y ∂(∑ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) := by
    funext i
    have hle : (∑ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) ≤
        strT μ n pt ρ := Measure.le_sum (fun i => ∑ k ∈ Finset.Icc 1 (n i),
          (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) i
    have hk : ∀ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k) ≤
        ∑ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k) := fun k hk =>
      Finset.single_le_sum (f := fun k : ℕ => (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k))
        (fun _ _ => Measure.zero_le _) hk
    rw [integral_finsetSum_measure fun k hk' => hint.mono_measure ((hk k hk').trans hle)]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have hi : 1 ≤ n i := by have := Finset.mem_Icc.1 hk'; omega
    rw [integral_map (hp i k).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ (h.int i hi).aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [h.nonneg i hi] with x hx
    rw [ENNReal.toReal_ofReal hx, Complex.real_smul]
  rw [e]
  exact h1

variable {E : Y → ℂ} {r : Y → ℝ} {r₀ : X → ℝ} {a : ι → X → ℝ}

/-- The string measure gives no mass to {r = δ}. -/
theorem strT_null (hp : ∀ i k, Measurable (pt i k)) (hr : Measurable r) (h0 : ∀ i k x, r (pt i k x) = r₀ x) {δ : ℝ}
    (hm : μ {x | r₀ x = δ} = 0) : strT μ n pt ρ {y | r y = δ} = 0 := by
  have hs : MeasurableSet {y | r y = δ} := hr (measurableSet_singleton δ)
  unfold strT
  rw [Measure.sum_apply _ hs, tsum_eq_zero_iff]
  intro i
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Measure.map_apply (hp i k) hs]
  refine withDensity_absolutelyContinuous _ _ ?_
  have e : (pt i k) ⁻¹' {y | r y = δ} = {x | r₀ x = δ} := by
    ext x
    change r (pt i k x) = δ ↔ r₀ x = δ
    rw [h0]
  rw [e, hm]

/-- The integral of E over r ≥ δ: only the string sums Σ_k E(pt_{i,k}(x)) = a_i(x) enter. -/
theorem cut_hasSum (h : Dn μ n ρ) (hp : ∀ i k, Measurable (pt i k)) {δ : ℝ} (hδ : 0 < δ) (hE : Measurable (cut E r δ))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, δ ≤ r y → ‖E y‖ ≤ C) (h0 : ∀ i k x, r (pt i k x) = r₀ x)
    (ha : ∀ i, 1 ≤ n i → ∀ x, 0 < r₀ x → ∑ k ∈ Finset.Icc 1 (n i), E (pt i k x) = a i x) :
    HasSum (fun i => (((if 1 ≤ n i then ∫ x, (if δ ≤ r₀ x then a i x * ρ i x else 0) ∂μ else 0) : ℝ) : ℂ))
      (∫ y, cut E r δ y ∂(strT μ n pt ρ)) := by
  have hb' : ∀ y, ‖cut E r δ y‖ ≤ C := by
    intro y
    unfold cut
    split_ifs with hy
    · exact hb y hy
    · rw [norm_zero]; exact hC
  have h1 := strT_hasSum h hp hE hb'
  convert h1 using 2 with i
  by_cases hi : 1 ≤ n i
  · rw [ite_eq_left hi]
    have hint : ∀ k ∈ Finset.Icc 1 (n i), Integrable (fun x => (ρ i x : ℂ) * cut E r δ (pt i k x)) μ := by
      intro k _
      exact (h.int i hi).ofReal.mul_bdd (c := C) (hE.comp (hp i k)).aestronglyMeasurable
        (Eventually.of_forall fun x => hb' (pt i k x))
    rw [← integral_finsetSum _ hint, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((if δ ≤ r₀ x then a i x * ρ i x else 0 : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 (n i), (ρ i x : ℂ) * cut E r δ (pt i k x)
    unfold cut
    simp only [h0]
    by_cases hx : δ ≤ r₀ x
    · simp only [ite_eq_left hx]
      rw [← Finset.mul_sum, ha i hi x (hδ.trans_le hx)]
      push_cast; ring
    · simp only [ite_eq_right hx, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]
  · have h2 : n i = 0 := by omega
    rw [ite_eq_right hi, h2, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Complex.ofReal_zero]

/-- The limit δ ↓ 0: only uniform bounds of the string sums are used. -/
theorem tendsto_cut (h : Dn μ n ρ) (hp : ∀ i k, Measurable (pt i k)) (hE : ∀ δ, 0 < δ → Measurable (cut E r δ))
    (hb : ∀ δ, 0 < δ → ∃ C, ∀ y, δ ≤ r y → ‖E y‖ ≤ C) (hr₀ : Measurable r₀) (hpos : ∀ᵐ x ∂μ, 0 < r₀ x)
    (h0 : ∀ i k x, r (pt i k x) = r₀ x)
    (ha : ∀ i, 1 ≤ n i → ∀ x, 0 < r₀ x → ∑ k ∈ Finset.Icc 1 (n i), E (pt i k x) = a i x)
    (hma : ∀ i, 1 ≤ n i → Measurable (a i)) {M : ℝ} (hM : ∀ i, 1 ≤ n i → ∀ x, |a i x| ≤ M) :
    Tendsto (fun δ => ∫ y, cut E r δ y ∂(strT μ n pt ρ)) (𝓝[>] 0)
      (𝓝 (((∑' i, if 1 ≤ n i then ∫ x, a i x * ρ i x ∂μ else 0) : ℝ) : ℂ)) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (((∑' i, if 1 ≤ n i then ∫ x, (if δ ≤ r₀ x then a i x * ρ i x else 0) ∂μ else 0) : ℝ) : ℂ) =
      ∫ y, cut E r δ y ∂(strT μ n pt ρ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨C, hC2⟩ := hb δ hδ
    rw [Complex.ofReal_tsum]
    exact (cut_hasSum h hp hδ (hE δ hδ) (le_max_right C 0) (fun y hy => (hC2 y hy).trans (le_max_left C 0)) h0 ha).tsum_eq
  refine Tendsto.congr' h1 ((Complex.continuous_ofReal.tendsto _).comp ?_)
  -- the bound M ∫ρ_i
  have hs : Summable fun i => |M| * ((n i : ℝ) * ∫ x, ρ i x ∂μ) := h.summ.mul_left _
  have hSm : ∀ δ, MeasurableSet {x | δ ≤ r₀ x} := fun δ => measurableSet_le measurable_const hr₀
  refine tendsto_tsum_of_dominated_convergence hs (fun i => ?_) (Eventually.of_forall fun δ i => ?_)
  · by_cases hi : 1 ≤ n i
    · simp only [ite_eq_left hi]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => |M| * |ρ i x|)
        (Eventually.of_forall fun δ => ?_) (Eventually.of_forall fun δ => Eventually.of_forall fun x => ?_)
        ((h.int i hi).abs.const_mul _) ?_
      · have h2 : AEStronglyMeasurable (fun x => a i x * ρ i x) μ :=
          (hma i hi).aestronglyMeasurable.mul (h.int i hi).aestronglyMeasurable
        exact (h2.indicator (hSm δ)).congr (Eventually.of_forall fun x => by
          change _ = (if δ ≤ r₀ x then a i x * ρ i x else 0)
          by_cases hx : δ ≤ r₀ x
          · rw [Set.indicator_of_mem (show x ∈ {x | δ ≤ r₀ x} from hx), ite_eq_left hx]
          · rw [Set.indicator_of_notMem (show x ∉ {x | δ ≤ r₀ x} from hx), ite_eq_right hx])
      · split_ifs
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hM i hi x).trans (le_abs_self M)) (abs_nonneg _)
        · rw [norm_zero]; positivity
      · filter_upwards [hpos] with x hx
        have h3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ r₀ x := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx)
        exact tendsto_const_nhds.congr' (by filter_upwards [h3] with δ hd; rw [ite_eq_left hd])
    · simp only [ite_eq_right hi]; exact tendsto_const_nhds
  · by_cases hi : 1 ≤ n i
    · rw [ite_eq_left hi]
      have h3 := h.int i hi
      have h4 : ∫ x, |ρ i x| ∂μ = ∫ x, ρ i x ∂μ := integral_congr_ae ((h.nonneg i hi).mono fun x hx => abs_of_nonneg hx)
      have h5 : ‖∫ x, (if δ ≤ r₀ x then a i x * ρ i x else 0) ∂μ‖ ≤ ∫ x, |M| * |ρ i x| ∂μ := by
        refine norm_integral_le_of_norm_le (h3.abs.const_mul _) (Eventually.of_forall fun x => ?_)
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hM i hi x).trans (le_abs_self M)) (abs_nonneg _)
        · rw [norm_zero]; positivity
      refine h5.trans ?_
      rw [integral_const_mul, h4]
      have h6 : 0 ≤ ∫ x, ρ i x ∂μ := integral_nonneg_of_ae (h.nonneg i hi)
      have h7 : (1:ℝ) ≤ n i := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    · have h2 : n i = 0 := by omega
      rw [ite_eq_right hi, h2, norm_zero]; simp

end StringMeasure

/-! ### Weak continuity for a fixed cut -/

section Weak
variable {Y : Type*} [TopologicalSpace Y] {E : Y → ℂ} {r : Y → ℝ}

/-- A continuous function which is one for r ≥ δ and zero for r ≤ δ - 1/κ. -/
def ramp (κ δ s : ℝ) : ℝ := max 0 (min 1 (κ * (s - δ) + 1))

/-- The tent at r = δ. -/
def tent (κ δ s : ℝ) : ℝ := max 0 (1 - κ * |s - δ|)

theorem ramp_cont (κ δ : ℝ) : Continuous (ramp κ δ) := by unfold ramp; fun_prop
theorem tent_cont (κ δ : ℝ) : Continuous (tent κ δ) := by unfold tent; fun_prop
theorem ramp_nonneg (κ δ s : ℝ) : 0 ≤ ramp κ δ s := le_max_left _ _
theorem tent_nonneg (κ δ s : ℝ) : 0 ≤ tent κ δ s := le_max_left _ _
theorem ramp_le (κ δ s : ℝ) : ramp κ δ s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem tent_le {κ : ℝ} (hκ : 0 ≤ κ) (δ s : ℝ) : tent κ δ s ≤ 1 :=
  max_le zero_le_one (by have := mul_nonneg hκ (abs_nonneg (s - δ)); linarith)

theorem ramp_one {κ δ s : ℝ} (hκ : 0 ≤ κ) (h : δ ≤ s) : ramp κ δ s = 1 := by
  unfold ramp
  have h1 := mul_nonneg hκ (sub_nonneg.2 h)
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ramp_zero {κ δ s : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hκδ : 2 ≤ κ * δ) (h : s ≤ δ/2) : ramp κ δ s = 0 := by
  unfold ramp
  have h1 : κ * (s - δ) ≤ κ * (-(δ/2)) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
  exact max_eq_left ((min_le_right _ _).trans (by nlinarith))

theorem ramp_eq_tent {κ δ s : ℝ} (hκ : 0 ≤ κ) (h : s < δ) : ramp κ δ s = tent κ δ s := by
  unfold ramp tent
  rw [abs_of_neg (sub_neg.2 h), min_eq_right]
  · congr 1; ring
  · have := mul_nonneg hκ (sub_nonneg.2 h.le)
    nlinarith

/-- E times the ramp is continuous. -/
theorem ramp_mul_cont (hr : Continuous r) (hE : ContinuousOn E {y | 0 < r y}) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hκδ : 2 ≤ κ * δ) : Continuous fun y => (ramp κ δ (r y) : ℂ) * E y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : 0 < r y
  · have ho : IsOpen {y | 0 < r y} := isOpen_lt continuous_const hr
    exact (Complex.continuous_ofReal.comp ((ramp_cont κ δ).comp hr)).continuousAt.mul (hE.continuousAt (ho.mem_nhds hy))
  · have h1 : ∀ᶠ y' in 𝓝 y, r y' < δ/2 := (isOpen_lt hr continuous_const).mem_nhds (show r y < δ/2 by linarith [not_lt.1 hy])
    refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [h1] with y' hy'
    rw [ramp_zero hκ hδ hκδ hy'.le, Complex.ofReal_zero, zero_mul]

theorem ramp_mul_le {κ δ C : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hκδ : 2 ≤ κ * δ) (hC : 0 ≤ C) (hb : ∀ y, δ/2 ≤ r y → ‖E y‖ ≤ C)
    (y : Y) : ‖(ramp κ δ (r y) : ℂ) * E y‖ ≤ C := by
  rcases le_total (r y) (δ/2) with h | h
  · rw [ramp_zero hκ hδ hκδ h, Complex.ofReal_zero, zero_mul, norm_zero]; exact hC
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ramp_nonneg _ _ _)]
    calc ramp κ δ (r y) * ‖E y‖ ≤ 1 * C := mul_le_mul (ramp_le _ _ _) (hb y h) (norm_nonneg _) zero_le_one
      _ = C := one_mul C

/-- The cut and the ramp differ by at most C times the tent. -/
theorem cut_sub_ramp {κ δ C : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hκδ : 2 ≤ κ * δ) (hC : 0 ≤ C) (hb : ∀ y, δ/2 ≤ r y → ‖E y‖ ≤ C)
    (y : Y) : ‖cut E r δ y - (ramp κ δ (r y) : ℂ) * E y‖ ≤ C * tent κ δ (r y) := by
  unfold cut
  by_cases h : δ ≤ r y
  · rw [ite_eq_left h, ramp_one hκ.le h, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact mul_nonneg hC (tent_nonneg _ _ _)
  · rw [ite_eq_right h, zero_sub, norm_neg]
    rcases le_total (r y) (δ/2) with h2 | h2
    · rw [ramp_zero hκ hδ hκδ h2, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg hC (tent_nonneg _ _ _)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ramp_nonneg _ _ _), ramp_eq_tent hκ.le (not_le.1 h), mul_comm]
      exact mul_le_mul_of_nonneg_right (hb y h2) (tent_nonneg _ _ _)

variable [MeasurableSpace Y] [BorelSpace Y]

theorem cut_meas (hr : Continuous r) (hE : ContinuousOn E {y | 0 < r y}) {δ : ℝ} (hδ : 0 < δ) : Measurable (cut E r δ) := by
  classical
  have h1 : IsClosed {y | δ ≤ r y} := isClosed_le continuous_const hr
  have h2 : ContinuousOn E {y | δ ≤ r y} := hE.mono fun y hy => hδ.trans_le hy
  have h3 := ContinuousOn.measurable_piecewise h2 (continuousOn_const (c := (0:ℂ))) h1.measurableSet
  convert h3 using 1
  funext y
  unfold cut Set.piecewise
  by_cases h : δ ≤ r y
  · rw [ite_eq_left h, ite_eq_left (show y ∈ {y | δ ≤ r y} from h)]
  · rw [ite_eq_right h, ite_eq_right (show y ∉ {y | δ ≤ r y} from h)]

/-- The integral of E over r ≥ δ is weakly continuous at every finite measure without mass on r = δ. -/
theorem cut_continuousAt (hr : Continuous r) (hE : ContinuousOn E {y | 0 < r y})
    (hb : ∀ δ, 0 < δ → ∃ C, ∀ y, δ ≤ r y → ‖E y‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) {ν₀ : FiniteMeasure Y}
    (h0 : (ν₀ : Measure Y) {y | r y = δ} = 0) :
    ContinuousAt (fun ν : FiniteMeasure Y => ∫ y, cut E r δ y ∂(ν : Measure Y)) ν₀ := by
  obtain ⟨C, hC'⟩ := hb (δ/2) (by positivity)
  -- a nonnegative constant
  obtain ⟨C, hC, hC2⟩ : ∃ C, 0 < C ∧ ∀ y, δ/2 ≤ r y → ‖E y‖ ≤ C :=
    ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy => (hC' y hy).trans (le_max_left _ _)⟩
  -- the mass of the tents
  have ht : Tendsto (fun m : ℕ => ∫ y, tent (m:ℝ) δ (r y) ∂(ν₀ : Measure Y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ∫ y, tent (m:ℝ) δ (r y) ∂(ν₀ : Measure Y)) atTop (𝓝 (∫ y, (0:ℝ) ∂(ν₀ : Measure Y))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun m => ((tent_cont _ _).comp hr).aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun y => ?_) ?_
      · rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]; exact tent_le (Nat.cast_nonneg m) _ _
      · have h2 : ∀ᵐ y ∂(ν₀ : Measure Y), r y ≠ δ := by rw [ae_iff]; simpa only [ne_eq, not_not] using h0
        filter_upwards [h2] with y hy
        have h3 : 0 < |r y - δ| := abs_pos.2 (sub_ne_zero.2 hy)
        have h4 : ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ) * |r y - δ| := by
          filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/|r y - δ|)] with m hm
          exact (div_le_iff₀ h3).1 hm
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h4] with m hm
        unfold tent
        rw [max_eq_left (by linarith)]
    simpa using h1
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- a steep ramp
  have h5 : ∀ᶠ m : ℕ in atTop, ∫ y, tent (m:ℝ) δ (r y) ∂(ν₀ : Measure Y) < ε / (4*C) := ht.eventually_lt_const (by positivity)
  obtain ⟨m, hm1, hm2⟩ := (h5.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/δ))).exists
  have hκδ : 2 ≤ (m:ℝ) * δ := (div_le_iff₀ hδ).1 hm2
  have hκ : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm2
  -- the two continuous functionals
  have hF := ramp_mul_cont hr hE hκ hδ hκδ
  let F : BoundedContinuousFunction Y ℂ := BoundedContinuousFunction.ofNormedAddCommGroup _ hF C
    (ramp_mul_le hκ hδ hκδ hC.le hC2)
  let W : BoundedContinuousFunction Y ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun y => tent (m:ℝ) δ (r y))
    ((tent_cont _ _).comp hr) 1 (fun y => by rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]; exact tent_le hκ.le _ _)
  have c1 := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 (tendsto_id (x := 𝓝 ν₀)) F
  have c2 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_id (x := 𝓝 ν₀)) W
  have hd : ∀ ν : FiniteMeasure Y, ‖(∫ y, cut E r δ y ∂(ν : Measure Y)) - ∫ y, F y ∂(ν : Measure Y)‖ ≤
      C * ∫ y, W y ∂(ν : Measure Y) := by
    intro ν
    have i1 : Integrable (cut E r δ) (ν : Measure Y) := by
      refine (integrable_const C).mono' (cut_meas hr hE hδ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      unfold cut
      split_ifs with h
      · exact hC2 y (by linarith)
      · rw [norm_zero]; exact hC.le
    rw [← integral_sub i1 (F.integrable _), ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((W.integrable _).const_mul C)
      (Eventually.of_forall fun y => cut_sub_ramp hκ hδ hκδ hC.le hC2 y)
  have e1 := (Metric.tendsto_nhds.1 c1) (ε/4) (by positivity)
  have e2 := (Metric.tendsto_nhds.1 c2) (ε/(4*C)) (by positivity)
  filter_upwards [e1, e2] with ν h6 h7
  rw [dist_eq_norm] at h6 ⊢
  rw [Real.dist_eq] at h7
  have h8 := hd ν
  have h9 := hd ν₀
  have h10 : ∫ y, W y ∂(ν : Measure Y) < 2 * (ε/(4*C)) := by
    have := (abs_lt.1 h7).2
    have h11 : ∫ y, W y ∂(ν₀ : Measure Y) < ε/(4*C) := hm1
    change ∫ y, W y ∂(ν : Measure Y) - ∫ y, W y ∂(ν₀ : Measure Y) < ε/(4*C) at this
    linarith
  have h12 : C * ∫ y, W y ∂(ν : Measure Y) < ε/2 := by
    calc C * ∫ y, W y ∂(ν : Measure Y) < C * (2 * (ε/(4*C))) := mul_lt_mul_of_pos_left h10 hC
      _ = ε/2 := by field_simp; ring
  have h13 : C * ∫ y, W y ∂(ν₀ : Measure Y) < ε/4 := by
    calc C * ∫ y, W y ∂(ν₀ : Measure Y) < C * (ε/(4*C)) := mul_lt_mul_of_pos_left hm1 hC
      _ = ε/4 := by field_simp
  calc ‖(∫ y, cut E r δ y ∂(ν : Measure Y)) - ∫ y, cut E r δ y ∂(ν₀ : Measure Y)‖
      = ‖((∫ y, cut E r δ y ∂(ν : Measure Y)) - ∫ y, F y ∂(ν : Measure Y)) +
          ((∫ y, F y ∂(ν : Measure Y)) - ∫ y, F y ∂(ν₀ : Measure Y)) -
          ((∫ y, cut E r δ y ∂(ν₀ : Measure Y)) - ∫ y, F y ∂(ν₀ : Measure Y))‖ := by congr 1; ring
    _ ≤ ‖(∫ y, cut E r δ y ∂(ν : Measure Y)) - ∫ y, F y ∂(ν : Measure Y)‖ +
          ‖(∫ y, F y ∂(ν : Measure Y)) - ∫ y, F y ∂(ν₀ : Measure Y)‖ +
          ‖(∫ y, cut E r δ y ∂(ν₀ : Measure Y)) - ∫ y, F y ∂(ν₀ : Measure Y)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by
        have h14 : ‖(∫ y, F y ∂(ν : Measure Y)) - ∫ y, F y ∂(ν₀ : Measure Y)‖ < ε/4 := h6
        linarith

/-- The bare energy E on a space of rapidities with r = dist(Re w, 0), a limiting measure ν₀ and the energy e₀. -/
structure CutEnergy (E : Y → ℂ) (r : Y → ℝ) (ν₀ : Measure Y) (e₀ : ℝ) : Prop where
  /-- the integrand is bounded for δ > 0 -/
  bounded : ∀ δ, 0 < δ → ∃ C, ∀ y, δ ≤ r y → ‖E y‖ ≤ C
  /-- the limiting measure gives no mass to the cut -/
  null : ∀ δ, 0 < δ → ν₀ {y | r y = δ} = 0
  /-- the integral over r ≥ δ tends to the equilibrium energy -/
  limit : Tendsto (fun δ => ∫ y, cut E r δ y ∂ν₀) (𝓝[>] 0) (𝓝 (e₀ : ℂ))
  /-- for fixed δ it is weakly continuous at the limiting measure -/
  weak : ∀ (δ : ℝ) (ν : FiniteMeasure Y), 0 < δ → (ν : Measure Y) = ν₀ →
    ContinuousAt (fun ν : FiniteMeasure Y => ∫ y, cut E r δ y ∂(ν : Measure Y)) ν

/-- **The energy from the rapidities.**  If the empirical measures m_L converge to ν₀ in probability and the
energies per site e_L converge to e₀ in probability, then
lim_{δ↓0} limsup_L P(|e_L - ∫_{r ≥ δ} E dm_L| > ε) = 0 for every ε > 0. -/
theorem CutEnergy.in_probability {ν₀ : FiniteMeasure Y} {e₀ : ℝ} (h : CutEnergy E r (ν₀ : Measure Y) e₀)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) (m : ∀ L, Ω L → FiniteMeasure Y)
    (e : ∀ L, Ω L → ℝ) (hm : ∀ U ∈ 𝓝 ν₀, Tendsto (fun L => P L {ω | m L ω ∉ U}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => P L {ω | ε < |e L ω - e₀|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖(e L ω : ℂ) - ∫ y, cut E r δ y ∂(m L ω : Measure Y)‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ‖(∫ y, cut E r δ y ∂(ν₀ : Measure Y)) - (e₀:ℂ)‖ < ε/3 := by
    have := (Metric.tendsto_nhds.1 h.limit) (ε/3) (by positivity)
    simpa only [dist_eq_norm] using this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1, self_mem_nhdsWithin] with δ h2 hδ
  have h3 := h.weak δ ν₀ hδ rfl
  have hU : {ν : FiniteMeasure Y | ‖(∫ y, cut E r δ y ∂(ν : Measure Y)) - ∫ y, cut E r δ y ∂(ν₀ : Measure Y)‖ < ε/3} ∈ 𝓝 ν₀ := by
    have := (Metric.continuousAt_iff'.1 h3) (ε/3) (by positivity)
    simp only [dist_eq_norm] at this
    exact this
  have h4 := (hm _ hU).add (he (ε/3) (by positivity))
  rw [add_zero] at h4
  have h5 : Tendsto (fun L => P L {ω | ε < ‖(e L ω : ℂ) - ∫ y, cut E r δ y ∂(m L ω : Measure Y)‖}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun L => zero_le) (fun L => ?_)
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have c1 : ‖(∫ y, cut E r δ y ∂(m L ω : Measure Y)) - ∫ y, cut E r δ y ∂(ν₀ : Measure Y)‖ < ε/3 := by
      by_contra hc1
      exact hc.1 hc1
    have c2 : |e L ω - e₀| ≤ ε/3 := by
      by_contra hc2
      exact hc.2 (not_le.1 hc2)
    have c3 : ‖(e L ω : ℂ) - (e₀ : ℂ)‖ ≤ ε/3 := by rw [← Complex.ofReal_sub, Complex.norm_real]; exact c2
    have c4 : ε < ‖(e L ω : ℂ) - ∫ y, cut E r δ y ∂(m L ω : Measure Y)‖ := hω
    have c5 : ‖(e L ω : ℂ) - ∫ y, cut E r δ y ∂(m L ω : Measure Y)‖ ≤ ‖(e L ω : ℂ) - (e₀ : ℂ)‖ +
        ‖(∫ y, cut E r δ y ∂(ν₀ : Measure Y)) - (e₀:ℂ)‖ +
        ‖(∫ y, cut E r δ y ∂(m L ω : Measure Y)) - ∫ y, cut E r δ y ∂(ν₀ : Measure Y)‖ := by
      calc ‖(e L ω : ℂ) - ∫ y, cut E r δ y ∂(m L ω : Measure Y)‖
          = ‖((e L ω : ℂ) - (e₀ : ℂ)) - ((∫ y, cut E r δ y ∂(ν₀ : Measure Y)) - (e₀:ℂ)) -
              ((∫ y, cut E r δ y ∂(m L ω : Measure Y)) - ∫ y, cut E r δ y ∂(ν₀ : Measure Y))‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    linarith
  exact h5.limsup_eq.symm

end Weak

#print axioms tendsto_cut
#print axioms cut_continuousAt
#print axioms CutEnergy.in_probability
end XXZ.AnnalsGibbs.TBA.Raw
