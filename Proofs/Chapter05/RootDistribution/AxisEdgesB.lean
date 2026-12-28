import Original56.AxisGap
import AnnalsGibbs.ClaudeTBAGapC19

/-!
Δ ≥ 1: E_n = 0 with the premise G_n > 0 (10_axisroots.tex:21-40, 79-141).

E_n(x,y) = I_{n+1}(x,y) - V(nt+y) + V(nt-y).  `propagates_exp`: Lemma 5.2 from the limits of the exponents of one segment.
`wrong_pos`: (5.6).  `line_diverge_pos`, `line_zero_pos` (Δ = 1): E_n = 0 for a conjugation invariant measure of mass at most
1/2 at almost every point where Lemma 5.2 holds at the heights y and t-y; the growth on the wrong branch contradicts Lemma 5.3.
`circ_lower_pos` and `circ_zero_pos` (Δ > 1): (5.9), and E_n = 0 for a measure of mass at most 1/2 at almost every such point; the
growth contradicts the summable errors on the cylinder (l. 79-86, `Axis.circ_no_growth`).  0 < G_n(x,·) is a premise here, which
`gap_isotropic` and `gap_easyAxis` provide.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis Seg
open LogQuad (fx samp)
open Bridge.Steps (Exponents)
open Lim Ang
open scoped LogQuad

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H : ℕ → X → ℝ} {I : ℕ → X → ℝ → ℝ}

/-- Lemma 5.2 at one point from the limits [a_L] → -G_n(y), [Z_{0,n+1}] → E_n(y), [Z_{0n}] → -E_{n-1}(t-y), if G_n(y) > 0. -/
theorem propagates_exp {N κ : ℕ → ℝ} {e q : ℕ → ℕ → ℕ → ℂ} {V : X → ℝ → ℝ} {x : X} {y : ℝ}
    (hG : ∀ n : ℕ, 2 ≤ n → 0 < h.G I n x y) (h1 : ∀ n : ℕ, 1 ≤ n → Exponents h N κ (e n) (q n) V I n x y) :
    h.Propagates V I x y := by
  intro n hn
  obtain ⟨-, h2, h3⟩ := h1 n (by omega)
  obtain ⟨⟨hN, he, hq, -, -, -⟩, h4, h5, -⟩ := h3 hn
  refine branch hN (hG n hn) h4.2 h2.2 h5.2 h4.1 h2.1 (h2.1.mono fun k h6 => ?_)
  refine Z_child (hq k) (he k) (by omega) (by omega) (by rw [Fu_succ (hq k)]; exact he k _) fun h7 => h6 ?_
  show Fu (e n k) (q n k) 0 (n+1) * q n k (0+1) / (e n k 0 * q n k (n+1)) = 0
  rw [h7, zero_mul, zero_div]

/-- (5.6): if E_{n₀}(x,y) ≠ 0 and the property of Lemma 5.2 holds at (x,y) and (x,t-y), then
V(nt+y_n) - V(nt-y_n) = I_{n+1}(x,y_n) + G_n(y_n) for all n ≥ n₀ + 2. -/
theorem wrong_pos (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I) {V : X → ℝ → ℝ} {x : X} {y : ℝ}
    (hG0 : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < h.t → 0 < h.G I n x y)
    (h0 : 0 < y) (hy : y < h.t) (h1 : h.Propagates V I x y) (h2 : h.Propagates V I x (h.t - y)) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hE : h.E V I n₀ x y ≠ 0) (m : ℕ) :
    V x (((n₀ + 2 + m : ℕ) : ℝ) * h.t + h.alt n₀ (n₀ + 2 + m) y) -
      V x (((n₀ + 2 + m : ℕ) : ℝ) * h.t - h.alt n₀ (n₀ + 2 + m) y) =
        π * (conv μ (h.Ki (h.alt n₀ (n₀ + 2 + m) y)) (𝓜.a (n₀ + 2 + m)) x +
          h.KH H (n₀ + m) (h.alt n₀ (n₀ + 2 + m) y) x) := by
  have hP : ∀ n, h.Propagates V I x (h.alt n₀ n y) := fun n => by
    rcases h.alt_mem n₀ n y with e | e <;> rw [e] <;> assumption
  have ha : ∀ n, 0 < h.alt n₀ n y ∧ h.alt n₀ n y < h.t := fun n => by
    rcases h.alt_mem n₀ n y with e | e <;> rw [e] <;> constructor <;> linarith
  have hback : ∀ n, h.t - h.alt n₀ (n+1) y = h.alt n₀ n y := fun n => by rw [h.alt_succ]; ring
  have hG : ∀ n, 2 ≤ n → 0 < h.G I n x (h.alt n₀ n y) := fun n hn => hG0 n hn _ (ha _).1 (ha _).2
  have s1 : h.E V I (n₀+1) x (h.alt n₀ (n₀+1) y) < 0 := by
    have h3 := (hP (n₀+1) (n₀+1) (by omega)).1
    rw [Nat.add_sub_cancel, hback, h.alt_self] at h3
    linarith [h3 hE, hG (n₀+1) (by omega)]
  have s2 : ∀ m, h.E V I (n₀+2+m) x (h.alt n₀ (n₀+2+m) y) = -h.G I (n₀+2+m) x (h.alt n₀ (n₀+2+m) y) := by
    intro m
    induction m with
    | zero =>
      have h3 := (hP (n₀+2) (n₀+2) (by omega)).2
      rw [show n₀ + 2 - 1 = n₀ + 1 from rfl, hback (n₀+1)] at h3
      exact h3 s1
    | succ m ih =>
      have h3 := (hP (n₀+2+(m+1)) (n₀+2+(m+1)) (by omega)).2
      rw [show n₀ + 2 + (m+1) - 1 = n₀ + 2 + m from rfl, show n₀ + 2 + (m+1) = n₀ + 2 + m + 1 from rfl,
        hback (n₀+2+m)] at h3
      refine h3 ?_
      rw [ih]
      linarith [hG (n₀+2+m) (by omega)]
  have h4 := s2 m
  have h5 := h.I_add_G hH hI (n₀ + m) x (y := h.alt n₀ (n₀+2+m) y)
    (by rw [abs_of_pos (ha _).1]; exact (ha _).2)
  rw [show n₀ + m + 3 = n₀ + 2 + m + 1 by ring, show n₀ + m + 2 = n₀ + 2 + m by ring] at h5
  unfold Heights.E at h4
  linarith
end General

/-- 10_axisroots.tex:88-130: if E_{n₀} ≠ 0, then the sums of Lemma 5.3 tend to +∞. -/
theorem line_diverge_pos {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hν : μ.real univ ≤ 1/2)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum H I) {x y : ℝ}
    (hG0 : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < 1 → 0 < lineHeights.G I n x y) (h0 : 0 < y) (hy : y < 1)
    (h1 : lineHeights.Propagates (VL μ) I x y) (h2 : lineHeights.Propagates (VL μ) I x (1 - y))
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hE : lineHeights.E (VL μ) I n₀ x y ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (n:ℝ) * (fx μ x (samp n₀ n y) - fx μ x (samp n₀ (n-1) y))) atTop atTop := by
  obtain ⟨c, hc, n₁, h⟩ := line_lowerwrong hν hH hp hlow |x| (lt_min h0 (sub_pos.2 hy))
  refine tendsto_of_harmonic hc (n₁ := max n₁ (n₀+2)) fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right n₁ (n₀+2)).trans hn)
  have h3 := wrong_pos hH hI hG0 h0 hy h1 h2 hn₀ hE m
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

/-- **E_n = 0 at Δ = 1** (10_axisroots.tex:88-141): for a conjugation invariant measure of mass at most 1/2, at almost every
(x,y) at which Lemma 5.2 holds for y and 1-y. -/
theorem line_zero_pos {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
    (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (hν : μ.real univ ≤ 1/2)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum H I)
    (hG0 : ∀ x : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < 1 → 0 < lineHeights.G I n x y) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → lineHeights.Propagates (VL μ) I p.1 p.2 →
      lineHeights.Propagates (VL μ) I p.1 (1 - p.2) → ∀ n₀ : ℕ, 1 ≤ n₀ → lineHeights.E (VL μ) I n₀ p.1 p.2 = 0 := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ n₀ k : ℕ, p ∈ Icc (-(k:ℝ)) k ×ˢ Icc (0:ℝ) 1 →
      liminf (fun N : ℕ => ENNReal.ofReal (max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0)) atTop < ⊤ :=
    ae_all_iff.2 fun n₀ => ae_all_iff.2 fun k => (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).1
      (line_liminf hμ n₀ (Nat.cast_nonneg k))
  refine h1.mono fun p a3 y0 y1 a1 a2 n₀ hn₀ => ?_
  by_contra hE
  obtain ⟨k, hk⟩ := exists_nat_ge |p.1|
  have h3 := a3 n₀ k ⟨abs_le.1 hk, y0.le, y1.le⟩
  have h4 := line_diverge_pos hν hH hp hlow hI (hG0 p.1) y0 y1 a1 a2 hn₀ hE
  have h5 : Tendsto (fun N : ℕ => ENNReal.ofReal (max (∑ n ∈ Finset.Icc 1 N,
      (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono (fun N => le_max_left _ _) h4)
  rw [h5.liminf_eq] at h3
  exact lt_irrefl _ h3

/-- (5.9) for Δ > 1 at a point where Lemma 5.2 holds at the heights y and t-y and E_{n₀} ≠ 0: f_x(nt+y_n) - f_x(nt-y_n) ≥ c/n for
n ≥ n₁, with the same c and n₁ for all x and δ ≤ y ≤ t-δ. -/
theorem circ_lower_pos {Δ : ℝ} (hΔ : 1 < Δ) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hν : μ.real univ ≤ 1/2) {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum H I)
    (hG0 : ∀ x : Circ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < Real.arcosh Δ → 0 < (circHeights Δ hΔ).G I n x y)
    {δ : ℝ} (hδ : 0 < δ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, δ ≤ y → y ≤ Real.arcosh Δ - δ →
      (circHeights Δ hΔ).Propagates (VC μ) I x y → (circHeights Δ hΔ).Propagates (VC μ) I x (Real.arcosh Δ - y) →
      (circHeights Δ hΔ).E (VC μ) I n₀ x y ≠ 0 →
      c / (n:ℝ) ≤ fC μ x (n * Real.arcosh Δ + (circHeights Δ hΔ).alt n₀ n y) -
        fC μ x (n * Real.arcosh Δ - (circHeights Δ hΔ).alt n₀ n y) := by
  obtain ⟨c, hc, n₁, h⟩ := circ_lowerwrong hΔ hν hH hp hlow hδ
  refine ⟨c, hc, max n₁ (n₀+2), fun n hn x y h1 h2 h3 h4 hE => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right n₁ (n₀+2)).trans hn)
  have h5 := wrong_pos hH hI (hG0 x) (hδ.trans_le h1) (h2.trans_lt (sub_lt_self _ hδ)) h3 h4 hn₀ hE m
  have h6 : δ ≤ (circHeights Δ hΔ).alt n₀ (n₀+2+m) y ∧ (circHeights Δ hΔ).alt n₀ (n₀+2+m) y < Real.arcosh Δ := by
    rcases (circHeights Δ hΔ).alt_mem n₀ (n₀+2+m) y with e | e
    · rw [e]; exact ⟨h1, by linarith⟩
    · rw [e]
      change δ ≤ Real.arcosh Δ - y ∧ Real.arcosh Δ - y < Real.arcosh Δ
      constructor <;> linarith
  refine h (n₀+2+m) ((le_max_left _ _).trans hn) x _ h6.1 h6.2 (VC μ x) ?_
  rw [show n₀ + 2 + m - 2 = n₀ + m by omega]
  exact h5

theorem fC_meas (μ : Measure Cyl) [IsFiniteMeasure μ] {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable fun q : Circ × ℝ => fC μ q.1 (u q.2) := by
  have h1 : Measurable fun q : Circ × ℝ => u q.2 := hu.comp measurable_snd
  have h2 : Measurable fun q : Circ × ℝ => (q.1, u q.2) := measurable_fst.prodMk h1
  have h3 := (Lim.VC_meas μ).comp h2
  have h4 : Measurable fun q : Circ × ℝ => μ.real univ * (u q.2 / 2) := measurable_const.mul (h1.div_const 2)
  have h5 := h3.sub h4
  exact h5

/-- The set of the points with δ ≤ y ≤ t-δ at which f_x(nt+y_n) - f_x(nt-y_n) ≥ c/n for all n ≥ n₁ is measurable. -/
theorem growth_meas (μ : Measure Cyl) [IsFiniteMeasure μ] {t : ℝ} {a : ℕ → ℝ → ℝ} (ma : ∀ n, Measurable (a n)) (δ c : ℝ)
    (n₁ : ℕ) : MeasurableSet {q : Circ × ℝ | (δ ≤ q.2 ∧ q.2 ≤ t - δ) ∧ ∀ n : ℕ, n₁ ≤ n →
      c / (n:ℝ) ≤ fC μ q.1 (n * t + a n q.2) - fC μ q.1 (n * t - a n q.2)} := by
  have m1 : MeasurableSet {q : Circ × ℝ | δ ≤ q.2} := measurableSet_le measurable_const measurable_snd
  have m2 : MeasurableSet {q : Circ × ℝ | q.2 ≤ t - δ} := measurableSet_le measurable_snd measurable_const
  have m3 : ∀ n : ℕ, MeasurableSet {q : Circ × ℝ |
      c / (n:ℝ) ≤ fC μ q.1 (n * t + a n q.2) - fC μ q.1 (n * t - a n q.2)} := fun n => by
    have g1 := fC_meas μ (u := fun y => n * t + a n y) (measurable_const.add (ma n))
    have g2 := fC_meas μ (u := fun y => n * t - a n y) (measurable_const.sub (ma n))
    exact measurableSet_le measurable_const (g1.sub g2)
  have m4 := (m1.inter m2).inter (MeasurableSet.iInter fun n : ℕ => MeasurableSet.iInter fun _ : n₁ ≤ n => m3 n)
  convert m4 using 1
  ext q
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- This set is null (10_axisroots.tex:79-86): the positive parts of the increments, integrated over the cylinder, have a finite
sum over n (`Axis.circ_sum`), and Σ 1/n diverges. -/
theorem growth_null (μ : Measure Cyl) [IsFiniteMeasure μ] {t : ℝ} {a : ℕ → ℝ → ℝ}
    (ha : ∀ n, (a n = fun y => y) ∨ a n = fun y => t - y) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (n₁ : ℕ) :
    ∀ᵐ q : Circ × ℝ, δ ≤ q.2 → q.2 ≤ t - δ →
      ¬ ∀ n : ℕ, n₁ ≤ n → c / (n:ℝ) ≤ fC μ q.1 (n * t + a n q.2) - fC μ q.1 (n * t - a n q.2) := by
  have h0 := circ_no_growth ha μ (growth_meas μ (fun n => strip_meas ha n) δ c n₁)
    (fun q hq => ⟨hδ.trans_le hq.1.1, hq.1.2.trans_lt (sub_lt_self t hδ)⟩) hc (n₁ := n₁) fun n hn q hq => hq.2 n hn
  exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun q hq a1 a2 a3 => hq ⟨⟨a1, a2⟩, a3⟩

/-- **E_n = 0 for Δ > 1** (10_axisroots.tex:79-86, 139-141): for a measure of mass at most 1/2, at almost every (x,y) at which
Lemma 5.2 holds for y and t-y.  The lower bound c/n of `circ_lower_pos` cannot hold on a set of positive measure. -/
theorem circ_zero_pos {Δ : ℝ} (hΔ : 1 < Δ) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hν : μ.real univ ≤ 1/2) {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum H I)
    (hG0 : ∀ x : Circ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < Real.arcosh Δ → 0 < (circHeights Δ hΔ).G I n x y) :
    ∀ᵐ p : Circ × ℝ, 0 < p.2 → p.2 < Real.arcosh Δ → (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2 →
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 (Real.arcosh Δ - p.2) → ∀ n₀ : ℕ, 1 ≤ n₀ →
      (circHeights Δ hΔ).E (VC μ) I n₀ p.1 p.2 = 0 := by
  have key : ∀ᵐ p : Circ × ℝ, ∀ n₀ k : ℕ, 1 ≤ n₀ → 1/((k:ℝ)+1) ≤ p.2 → p.2 ≤ Real.arcosh Δ - 1/((k:ℝ)+1) →
      (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2 → (circHeights Δ hΔ).Propagates (VC μ) I p.1 (Real.arcosh Δ - p.2) →
      (circHeights Δ hΔ).E (VC μ) I n₀ p.1 p.2 = 0 := by
    refine ae_all_iff.2 fun n₀ => ae_all_iff.2 fun k => ?_
    by_cases hn₀ : 1 ≤ n₀
    swap
    · exact ae_of_all _ fun p h => absurd h hn₀
    have hδ : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    obtain ⟨c, hc, n₁, h1⟩ := circ_lower_pos hΔ hν hH hp hlow hI hG0 hδ hn₀
    have ha : ∀ n, ((circHeights Δ hΔ).alt n₀ n = fun y => y) ∨ (circHeights Δ hΔ).alt n₀ n = fun y => Real.arcosh Δ - y :=
      fun n => by
        by_cases e : Even (n + n₀)
        · exact .inl (funext fun y => ite_eq_left e)
        · exact .inr (funext fun y => ite_eq_right e)
    filter_upwards [growth_null μ ha hδ hc n₁] with p hp _ a1 a2 a3 a4
    by_contra hE
    exact hp a1 a2 fun n hn => h1 n hn p.1 p.2 a1 a2 a3 a4 hE
  filter_upwards [key] with p hp y0 y1 a1 a2 n₀ hn₀
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min y0 (sub_pos.2 y1))
  exact hp n₀ k hn₀ (hk.le.trans (min_le_left _ _)) (by linarith [hk.le.trans (min_le_right p.2 (Real.arcosh Δ - p.2))]) a1 a2

/-- A statement at almost every point of the circle times the line, for x in one period. -/
theorem ae_period {P : Circ → ℝ → Prop} (h : ∀ᵐ q : Circ × ℝ, P q.1 q.2) :
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)), P (p.1 : Circ) p.2 := by
  have h1 := AddCircle.measurePreserving_mk (2*π) 0
  rw [zero_add] at h1
  exact (h1.prod (MeasurePreserving.id (volume : Measure ℝ))).quasiMeasurePreserving.ae h

/-- `circ_zero_pos` for x in one period. -/
theorem circ_zero_period {Δ : ℝ} (hΔ : 1 < Δ) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hν : μ.real univ ≤ 1/2) {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum H I)
    (hG0 : ∀ x : Circ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < Real.arcosh Δ → 0 < (circHeights Δ hΔ).G I n x y) :
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)), 0 < p.2 → p.2 < Real.arcosh Δ →
      (circHeights Δ hΔ).Propagates (VC μ) I (p.1 : Circ) p.2 →
      (circHeights Δ hΔ).Propagates (VC μ) I (p.1 : Circ) (Real.arcosh Δ - p.2) → ∀ n₀ : ℕ, 1 ≤ n₀ →
      (circHeights Δ hΔ).E (VC μ) I n₀ (p.1 : Circ) p.2 = 0 :=
  ae_period (P := fun x y => 0 < y → y < Real.arcosh Δ → (circHeights Δ hΔ).Propagates (VC μ) I x y →
    (circHeights Δ hΔ).Propagates (VC μ) I x (Real.arcosh Δ - y) → ∀ n₀ : ℕ, 1 ≤ n₀ →
    (circHeights Δ hΔ).E (VC μ) I n₀ x y = 0) (circ_zero_pos hΔ hν hH hp hlow hI hG0)

#print axioms propagates_exp
#print axioms wrong_pos
#print axioms line_zero_pos
#print axioms circ_zero_pos
#print axioms circ_zero_period

end XXZ.AnnalsGibbs.TBA.Original
