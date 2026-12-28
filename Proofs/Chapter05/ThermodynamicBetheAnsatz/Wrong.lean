import AnnalsGibbs.ClaudeTBAGrow
import AnnalsGibbs.ClaudeTBALemma53
import Mathlib.Analysis.PSeries

/-!
Section 5.2: the property of Lemma 5.2 forces E_n = 0 for all n ≥ 1.

If E_{n₀}(x,y) ≠ 0, the increments f_x(nt+y_n) - f_x(nt-y_n) are at least c/n² (Δ = 1) or c/n (Δ > 1)
for large n by (5.9).  At Δ = 1 the sums weighted by n diverge, against Lemma 5.3 and Fatou's lemma.
For Δ > 1 the increments telescope along b_n = nt + y_n, so f_x(b_N) → +∞; but
log |sin((x+iu)/2)| ≤ |u|/2 gives f_x ≤ ν log 2 on u ≥ 0.  No integrability of the remainder
log |1 - e^{-|u|+ix}| is needed.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology OnePoint Real

namespace XXZ.AnnalsGibbs.TBA.Axis
open LogQuad (V fx samp)
open scoped LogQuad

theorem tendsto_harmonic {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c / (n:ℝ)) atTop atTop := by
  refine (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hc).congr fun N => ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

/-- Partial sums of a_n ≥ c/n diverge to +∞. -/
theorem tendsto_of_harmonic {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {n₁ : ℕ}
    (h : ∀ n, n₁ ≤ n → c / (n:ℝ) ≤ a n) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) atTop atTop := by
  have key : ∀ N, n₁ ≤ N → ∑ n ∈ Finset.Icc 1 N, c / (n:ℝ) +
      (∑ n ∈ Finset.Icc 1 n₁, a n - ∑ n ∈ Finset.Icc 1 n₁, c / (n:ℝ)) ≤ ∑ n ∈ Finset.Icc 1 N, a n := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => linarith
    | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have := h (N+1) (by omega)
      linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop
    (∑ n ∈ Finset.Icc 1 n₁, a n - ∑ n ∈ Finset.Icc 1 n₁, c / (n:ℝ)) (tendsto_harmonic hc))
  filter_upwards [eventually_ge_atTop n₁] with N hN using key N hN

/-- Reflection of the unit of height on the product space. -/
theorem ae_reflect {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {t : ℝ}
    {P : X × ℝ → Prop} (h : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo 0 t))), P p) :
    ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo 0 t))), P (p.1, t - p.2) := by
  have h1 : MeasurePreserving (fun y : ℝ => t - y) (volume.restrict (Ioo 0 t))
      (volume.restrict (Ioo 0 t)) := by
    have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
      (s := Ioo 0 t) measurableSet_Ioo
    have e : (fun y : ℝ => t - y) ⁻¹' Ioo 0 t = Ioo 0 t := by
      ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rwa [e] at h2
  have h3 := (MeasurePreserving.id μ).prod h1
  exact h3.quasiMeasurePreserving.ae h

/-- The potential at x + iu as a function of (x,u). -/
def VL (μ : Measure (OnePoint ℂ)) (x u : ℝ) : ℝ := V μ (x + u * I)

/-- (5.9) at Δ = 1: on the wrong branch f_x(n+y) - f_x(n-y) ≥ c/n². -/
theorem line_lowerwrong {ν : ℝ} (hν : ν ≤ 1/2) {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, |x| ≤ R → δ ≤ y →
      y ≤ 1 - δ → ∀ W : ℝ → ℝ, W (n+y) - W (n-y) =
        π * (conv volume (KiL 1 y) (lineModel.a n) x + lineHeights.KH H (n-2) y x) →
      c / (n:ℝ)^2 ≤ (W (n+y) - ν * Real.log (n+y)) - (W (n-y) - ν * Real.log (n-y)) := by
  obtain ⟨c, hc, n₁, h⟩ := line_growth hH hp hlow R hδ
  refine ⟨c, hc, max n₁ 1, fun n hn x y hx h1 h2 W hW => ?_⟩
  have h3 := h n (by omega) x y hx h1 h2
  rw [← hW] at h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : Real.log (n-y) ≤ Real.log (n+y) := Real.log_le_log (by linarith) (by linarith)
  nlinarith

/-- For a point where the property of Lemma 5.2 holds at (x,y) and (x,1-y) and E_{n₀} ≠ 0, the
sums of Lemma 5.3 tend to +∞. -/
theorem line_diverge {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hν : μ.real univ ≤ 1/2)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum H I) {x y : ℝ} (h0 : 0 < y) (hy : y < 1)
    (h1 : lineHeights.Propagates (VL μ) I x y) (h2 : lineHeights.Propagates (VL μ) I x (1 - y))
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hE : lineHeights.E (VL μ) I n₀ x y ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (n:ℝ) * (fx μ x (samp n₀ n y) - fx μ x (samp n₀ (n-1) y))) atTop atTop := by
  obtain ⟨c, hc, n₁, h⟩ := line_lowerwrong hν hH hp hlow |x| (lt_min h0 (sub_pos.2 hy))
  refine tendsto_of_harmonic hc (n₁ := max n₁ (n₀+2)) fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right n₁ (n₀+2)).trans hn)
  have h3 := lineHeights.wrong_branch hH hp hI h0 hy h1 h2 hn₀ hE m
  have e1 : ∀ n, lineHeights.alt n₀ n y = if Even (n + n₀) then y else 1 - y := fun n => rfl
  set y' := lineHeights.alt n₀ (n₀+2+m) y with hy'
  have hy2 : min y (1-y) ≤ y' ∧ y' ≤ 1 - min y (1-y) := by
    rcases lineHeights.alt_mem n₀ (n₀+2+m) y with e | e
    · rw [hy', e]; exact ⟨min_le_left _ _, by linarith [min_le_right y (1-y)]⟩
    · rw [hy', e]; exact ⟨min_le_right _ _, by
        have := min_le_left y (1-y)
        change 1 - y ≤ _; linarith⟩
  have h4 := h (n₀+2+m) ((le_max_left _ _).trans hn) x y' le_rfl hy2.1 hy2.2 (VL μ x) (by
    have e2 : ((n₀+2+m : ℕ):ℝ) * lineHeights.t = ((n₀+2+m : ℕ):ℝ) := mul_one _
    rw [e2] at h3
    rw [h3, show n₀ + 2 + m - 2 = n₀ + m by omega]
    rfl)
  have s1 : samp n₀ (n₀+2+m) y = ((n₀+2+m : ℕ):ℝ) + y' := rfl
  have s2 : samp n₀ (n₀+2+m-1) y = ((n₀+2+m : ℕ):ℝ) - y' := by
    have h5 := lineHeights.alt_succ n₀ (n₀+1+m) y
    rw [show n₀ + 1 + m + 1 = n₀ + 2 + m by ring, ← hy'] at h5
    rw [show n₀ + 2 + m - 1 = n₀ + 1 + m by omega]
    change ((n₀+1+m : ℕ):ℝ) + lineHeights.alt n₀ (n₀+1+m) y = _
    have h6 : lineHeights.t = 1 := rfl
    rw [h6] at h5
    push_cast
    linarith
  rw [s1, s2]
  have hn0 : (0:ℝ) < ((n₀+2+m : ℕ):ℝ) := by positivity
  have h7 : c / ((n₀+2+m : ℕ):ℝ) = ((n₀+2+m : ℕ):ℝ) * (c / ((n₀+2+m : ℕ):ℝ)^2) := by field_simp
  rw [h7]
  exact mul_le_mul_of_nonneg_left h4 hn0.le

/-- Lemma 5.3 and Fatou: the lower limit of the positive parts is finite almost everywhere. -/
theorem line_liminf {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
    (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (n₀ : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Icc 0 1)),
      liminf (fun N : ℕ => ENNReal.ofReal (max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0)) atTop < ⊤ := by
  obtain ⟨C, hC, h⟩ := LogQuad.lemma_5_3
  obtain ⟨-, h1⟩ := h μ hμ
  have h2 := fun N => h1 (-R) R (by linarith) n₀ N
  have hm : ∀ N : ℕ, AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (max (∑ n ∈ Finset.Icc 1 N,
      (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0))
      ((volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Icc 0 1)) := fun N =>
    (h2 N).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine ae_lt_top' (AEMeasurable.liminf hm) (ne_of_lt ?_)
  refine lt_of_le_of_lt (lintegral_liminf_le' hm) ?_
  refine lt_of_le_of_lt (liminf_le_of_frequently_le' (x := ENNReal.ofReal (C * (R - -R) * μ.real univ))
    (Frequently.of_forall fun N => ?_)) ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal (h2 N).1 (Eventually.of_forall fun p => le_max_right _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans (le_of_eq ?_) (h2 N).2
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by
    have := (h2 N).1; rwa [Measure.volume_eq_prod] at this),
    intervalIntegral.integral_of_le (by linarith : -R ≤ R), integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le zero_le_one).symm

/-- Section 5.2 at Δ = 1: if μ is a conjugation invariant measure of mass ν ≤ 1/2 on the sphere
whose potential has the property of Lemma 5.2, then E_n = 0 almost everywhere for all n ≥ 1. -/
theorem line_E_zero {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
    (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (hν : μ.real univ ≤ 1/2)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum H I)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.E (VL μ) I n₀ p.1 p.2 = 0 := by
  have hP2 := ae_reflect hP
  have e : (volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1)) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo 0 1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ k : ℕ, p ∈ Icc (-(k:ℝ)) k ×ˢ Icc (0:ℝ) 1 →
      liminf (fun N : ℕ => ENNReal.ofReal (max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0)) atTop < ⊤ := by
    rw [ae_all_iff]
    intro k
    exact (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).1
      (line_liminf hμ n₀ (Nat.cast_nonneg k))
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ioo (0:ℝ) 1) := MeasurableSet.univ.prod measurableSet_Ioo
  rw [e] at hP hP2 ⊢
  filter_upwards [hP, hP2, ae_restrict_of_ae h1, ae_restrict_mem hs] with p a1 a2 a3 a4
  by_contra hE
  obtain ⟨k, hk⟩ := exists_nat_ge |p.1|
  have hy : p.2 ∈ Ioo (0:ℝ) 1 := a4.2
  have h3 := a3 k ⟨abs_le.1 hk, Ioo_subset_Icc_self hy⟩
  have h4 := line_diverge hν hH hp hlow hI hy.1 hy.2 a1 a2 hn₀ hE
  have h5 : Tendsto (fun N : ℕ => ENNReal.ofReal (max (∑ n ∈ Finset.Icc 1 N,
      (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono (fun N => le_max_left _ _) h4)
  rw [h5.liminf_eq] at h3
  exact lt_irrefl _ h3

/-! ### Δ > 1 -/

/-- The cylinder ℂ/2πℤ with its two ends, as a measurable space: `inl (x', v)` is the point x' + iv,
`inr true` and `inr false` are the ends at +i∞ and -i∞. -/
abbrev Cyl := (Circ × ℝ) ⊕ Bool

/-- The kernel log |φ(w-w')| - c(w') for φ(w) = sin(w/2), c(w') = |Im w'|/2 - log 2, with the limits
∓ Im w/2 at the two ends. -/
def kerCyl (x : Circ) (u : ℝ) : Cyl → ℝ
  | .inl p => UCirc (x - p.1) (u - p.2) - (|p.2| / 2 - Real.log 2)
  | .inr true => -u / 2
  | .inr false => u / 2

/-- The potential V(x+iu) = ∫ 𝓛(x+iu, w') dμ(w'). -/
def VC (μ : Measure Cyl) (x : Circ) (u : ℝ) : ℝ := ∫ p, kerCyl x u p ∂μ

/-- log |sin((x+iu)/2)| ≤ |u|/2. -/
theorem UCirc_le (x : Circ) (u : ℝ) : UCirc x u ≤ |u| / 2 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change UCirc (x : Circ) u ≤ _
  rw [UCirc_coe, USin_eq]
  have h1 : (Real.cosh u - Real.cos x) / 2 ≤ Real.exp |u| := by
    have h2 := Real.neg_one_le_cos x
    have h3 : Real.cosh u ≤ Real.exp |u| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -|u| ≤ |u| by linarith [abs_nonneg u])
      linarith
    have h4 := Real.one_le_exp (abs_nonneg u)
    linarith
  have h5 : 0 ≤ (Real.cosh u - Real.cos x) / 2 := by
    linarith [Real.one_le_cosh u, Real.cos_le_one x]
  have h6 : Real.log ((Real.cosh u - Real.cos x) / 2) ≤ |u| := by
    rcases h5.eq_or_lt with e | e
    · rw [← e, Real.log_zero]; exact abs_nonneg u
    · exact (Real.log_le_log e h1).trans_eq (Real.log_exp _)
  linarith

/-- f_x(u) = V(x+iu) - ν u/2 is bounded above for u ≥ 0. -/
theorem circ_bdd_above (μ : Measure Cyl) [IsFiniteMeasure μ] (x : Circ) {u : ℝ} (hu : 0 ≤ u) :
    VC μ x u - μ.real univ * (u / 2) ≤ μ.real univ * Real.log 2 := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hk : ∀ p, kerCyl x u p ≤ u / 2 + Real.log 2 := by
    rintro (p | b)
    · have h1 := UCirc_le (x - p.1) (u - p.2)
      have h3 : |u - p.2| ≤ u + |p.2| := by
        have := abs_sub u p.2
        rwa [abs_of_nonneg hu] at this
      change UCirc (x - p.1) (u - p.2) - (|p.2| / 2 - Real.log 2) ≤ _
      linarith
    · cases b
      · change u / 2 ≤ _; linarith
      · change -u / 2 ≤ _; linarith
  by_cases hi : Integrable (kerCyl x u) μ
  · have h1 := integral_mono hi (integrable_const (u / 2 + Real.log 2)) hk
    rw [integral_const, smul_eq_mul] at h1
    unfold VC
    linarith
  · unfold VC
    rw [integral_undef hi]
    have h3 : 0 ≤ μ.real univ := measureReal_nonneg
    have h4 := mul_nonneg h3 h2
    have h5 := mul_nonneg h3 (half_pos (show (0:ℝ) < 2 by norm_num)).le
    have h6 : 0 ≤ μ.real univ * (u/2) := by positivity
    linarith

/-- Section 5.2 for Δ > 1.  The increments of f_x along b_n = nt + y_n telescope, so (5.9) would force
f_x(b_N) → +∞, while f_x ≤ ν log 2.  Hence E_n = 0 at every point where the property of Lemma 5.2 holds
at both heights y and t - y. -/
theorem circ_E_zero {Δ : ℝ} (hΔ : 1 < Δ) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hν : μ.real univ ≤ 1/2) {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum H I) {x : Circ} {y : ℝ} (h0 : 0 < y)
    (hy : y < Real.arcosh Δ) (h1 : (circHeights Δ hΔ).Propagates (VC μ) I x y)
    (h2 : (circHeights Δ hΔ).Propagates (VC μ) I x (Real.arcosh Δ - y)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (circHeights Δ hΔ).E (VC μ) I n₀ x y = 0 := by
  by_contra hE
  set h := circHeights Δ hΔ with hh
  set t := Real.arcosh Δ with ht'
  have hth : h.t = t := rfl
  have ht : 0 < t := Real.arcosh_pos hΔ
  obtain ⟨c, hc, n₁, hg⟩ := circ_growth hΔ hH hp hlow (lt_min h0 (sub_pos.2 hy))
  set f : ℝ → ℝ := fun u => VC μ x u - μ.real univ * (u / 2) with hf
  set b : ℕ → ℝ := fun n => n * t + h.alt n₀ n y with hb
  have halt : ∀ n, min y (t-y) ≤ h.alt n₀ n y ∧ h.alt n₀ n y < t ∧ 0 < h.alt n₀ n y := by
    intro n
    rcases h.alt_mem n₀ n y with e | e
    · rw [e]; exact ⟨min_le_left _ _, hy, h0⟩
    · rw [e, hth]; exact ⟨min_le_right _ _, by linarith, by linarith⟩
  -- the increments
  have hinc : ∀ n, max n₁ (n₀+2) ≤ n → c / (n:ℝ) ≤ f (b n) - f (b (n-1)) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right n₁ (n₀+2)).trans hn)
    have h3 := h.wrong_branch hH hp hI h0 hy h1 h2 hn₀ hE m
    have h4 := hg (n₀+2+m) ((le_max_left _ _).trans hn) x (h.alt n₀ (n₀+2+m) y) (halt _).1 (halt _).2.1
    have e1 : b (n₀+2+m-1) = ((n₀+2+m : ℕ):ℝ) * t - h.alt n₀ (n₀+2+m) y := by
      have h5 := h.alt_succ n₀ (n₀+1+m) y
      rw [show n₀ + 1 + m + 1 = n₀ + 2 + m by ring, hth] at h5
      rw [show n₀ + 2 + m - 1 = n₀ + 1 + m by omega]
      change ((n₀+1+m : ℕ):ℝ) * t + h.alt n₀ (n₀+1+m) y = _
      rw [h5]
      push_cast; ring
    have e2 : b (n₀+2+m) = ((n₀+2+m : ℕ):ℝ) * t + h.alt n₀ (n₀+2+m) y := rfl
    rw [e1, e2]
    rw [show n₀ + 2 + m - 2 = n₀ + m by omega] at h4
    rw [hth] at h3
    change VC μ x _ - VC μ x _ = π * (conv volume (KiC t _) _ x + _) at h3
    rw [← h3] at h4
    have h6 : μ.real univ * h.alt n₀ (n₀+2+m) y ≤ 1/2 * h.alt n₀ (n₀+2+m) y :=
      mul_le_mul_of_nonneg_right hν (halt _).2.2.le
    simp only [hf]
    linarith
  -- telescoping
  have htel : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (f (b n) - f (b (n-1)))) atTop atTop :=
    tendsto_of_harmonic hc hinc
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (f (b n) - f (b (n-1))) = f (b N) - f (b 0) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  obtain ⟨N, hN⟩ := (htel.eventually_gt_atTop (μ.real univ * Real.log 2 - f (b 0))).exists
  rw [hsum] at hN
  have h7 : 0 ≤ b N := by
    have := (halt N).2.2
    simp only [hb]
    positivity
  have h8 := circ_bdd_above μ x h7
  simp only [hf] at hN
  linarith

#print axioms line_lowerwrong
#print axioms line_E_zero
#print axioms circ_E_zero
end XXZ.AnnalsGibbs.TBA.Axis
end
