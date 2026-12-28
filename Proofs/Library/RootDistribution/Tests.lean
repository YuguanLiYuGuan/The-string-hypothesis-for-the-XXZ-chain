import AnnalsGibbs.ClaudeTBACharM
import AnnalsGibbs.ClaudeTBACircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Test functions determine finite measures.  `ext_line`: a finite measure on ℝ is determined by the integrals of the C² functions
with compact support.  `ext_strip`: the C² functions with support in (-r, r) determine it on (-r, r).  `ext_circ`: a finite
measure on ℝ/2πℤ is determined by the integrals of the periodizations of the C² functions with compact support.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis

/-! ### Smooth cutoffs -/

/-- A smooth cutoff of the interval (c, d]. -/
def cut (n : ℕ) (c d x : ℝ) : ℝ := Real.smoothTransition ((n+1) * (x - c)) * Real.smoothTransition ((n+1) * (d - x) + 1)

/-- A smooth cutoff of the interval (-r, r). -/
def win (n : ℕ) (r x : ℝ) : ℝ :=
  Real.smoothTransition ((n+1) * (x + r) - 1) * Real.smoothTransition ((n+1) * (r - x) - 1)

theorem st_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 fun x => Real.smoothTransition (g x) :=
  (Real.smoothTransition.contDiff (n := 2)).comp hg

theorem cut_smooth (n : ℕ) (c d : ℝ) : ContDiff ℝ 2 (cut n c d) :=
  (st_smooth (by fun_prop)).mul (st_smooth (by fun_prop))

theorem win_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ 2 (win n r) :=
  (st_smooth (by fun_prop)).mul (st_smooth (by fun_prop))

theorem st_mul (x y : ℝ) : Real.smoothTransition x * Real.smoothTransition y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one x) (Real.smoothTransition.le_one y) (Real.smoothTransition.nonneg _)
      zero_le_one).trans_eq (one_mul 1)⟩

theorem lin_atTop {s : ℝ} (hs : 0 < s) (e : ℝ) : Tendsto (fun n : ℕ => ((n:ℝ)+1) * s + e) atTop atTop :=
  tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hs)

/-- S((n+1)s + e) → 1 for s > 0. -/
theorem st_one {s : ℝ} (hs : 0 < s) (e : ℝ) : ∀ᶠ n : ℕ in atTop, Real.smoothTransition (((n:ℝ)+1) * s + e) = 1 := by
  filter_upwards [(lin_atTop hs e).eventually_ge_atTop 1] with n hn using Real.smoothTransition.one_of_one_le hn

/-- S((n+1)s + e) → 0 for s < 0. -/
theorem st_zero {s : ℝ} (hs : s < 0) (e : ℝ) : ∀ᶠ n : ℕ in atTop, Real.smoothTransition (((n:ℝ)+1) * s + e) = 0 := by
  filter_upwards [(lin_atTop (neg_pos.2 hs) (-e)).eventually_ge_atTop 0] with n hn
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_lim (c d x : ℝ) : Tendsto (fun n => cut n c d x) atTop (𝓝 ((Ioc c d).indicator 1 x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt x c with h | h
  · refine Eventually.of_forall fun n => ?_
    show (Ioc c d).indicator 1 x = cut n c d x
    rw [indicator_of_notMem (fun hx : x ∈ Ioc c d => absurd hx.1 (not_lt.2 h)), cut, Real.smoothTransition.zero_of_nonpos,
      zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · rcases le_or_gt x d with h' | h'
    · filter_upwards [st_one (sub_pos.2 h) 0] with n h1
      rw [add_zero] at h1
      rw [cut, h1, one_mul, indicator_of_mem (show x ∈ Ioc c d from ⟨h, h'⟩), Real.smoothTransition.one_of_one_le]
      · rfl
      · have : 0 ≤ ((n:ℝ)+1) * (d - x) := mul_nonneg (by positivity) (by linarith)
        linarith
    · filter_upwards [st_zero (sub_neg.2 h') 1] with n h1
      rw [cut, h1, mul_zero, indicator_of_notMem fun hx : x ∈ Ioc c d => absurd hx.2 (not_le.2 h')]

theorem cut_supp (n : ℕ) (c d : ℝ) : HasCompactSupport (cut n c d) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := c) (b := d + 1)) fun x hx => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  unfold cut
  rcases hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [Real.smoothTransition.zero_of_nonpos (x := ((n:ℝ)+1) * (d - x) + 1), mul_zero]
    nlinarith

theorem win_lim (r x : ℝ) : Tendsto (fun n => win n r x) atTop (𝓝 ((Ioo (-r) r).indicator 1 x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt x (-r) with h | h
  · refine Eventually.of_forall fun n => ?_
    show (Ioo (-r) r).indicator 1 x = win n r x
    rw [indicator_of_notMem (fun hx : x ∈ Ioo (-r) r => absurd hx.1 (not_lt.2 h)), win, Real.smoothTransition.zero_of_nonpos,
      zero_mul]
    have : ((n:ℝ)+1) * (x + r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · rcases lt_or_ge x r with h' | h'
    · filter_upwards [st_one (show 0 < x + r by linarith) (-1), st_one (sub_pos.2 h') (-1)] with n h1 h2
      rw [← sub_eq_add_neg] at h1 h2
      rw [win, h1, h2, indicator_of_mem (show x ∈ Ioo (-r) r from ⟨h, h'⟩), one_mul]
      rfl
    · refine Eventually.of_forall fun n => ?_
      show (Ioo (-r) r).indicator 1 x = win n r x
      rw [indicator_of_notMem (fun hx : x ∈ Ioo (-r) r => absurd hx.2 (not_lt.2 h')), win,
        Real.smoothTransition.zero_of_nonpos (x := ((n:ℝ)+1) * (r - x) - 1), mul_zero]
      have : ((n:ℝ)+1) * (r - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith

/-- The cutoff `win n r` vanishes for |x| > r - 1/(n+1). -/
theorem win_zero (n : ℕ) {r x : ℝ} (h : r - 1 / ((n:ℝ)+1) < |x|) : win n r x = 0 := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have h1 : ((n:ℝ)+1) * (r - |x|) < 1 := by
    have := mul_lt_mul_of_pos_left h hn
    rw [mul_sub, mul_one_div_cancel hn.ne'] at this
    linarith
  unfold win
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at h1
    rw [Real.smoothTransition.zero_of_nonpos (x := ((n:ℝ)+1) * (r - x) - 1) (by linarith), mul_zero]
  · rw [abs_of_nonpos h0] at h1
    rw [Real.smoothTransition.zero_of_nonpos (x := ((n:ℝ)+1) * (x + r) - 1) (by linarith), zero_mul]

/-! ### Measures on the line and on the circle -/

section Line
variable {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]

theorem lim_set {s : Set ℝ} (hs : MeasurableSet s) {g : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (g n))
    (h01 : ∀ n x, g n x ∈ Icc (0:ℝ) 1) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (s.indicator 1 x)))
    (h : ∀ n, ∫ x, g n x ∂α = ∫ x, g n x ∂β) : α s = β s := by
  have key : ∀ (γ : Measure ℝ) [IsFiniteMeasure γ], Tendsto (fun n => ∫ x, g n x ∂γ) atTop (𝓝 (γ.real s)) := fun γ _ => by
    have := tendsto_integral_of_dominated_convergence (μ := γ) (F := g) (f := s.indicator 1) (fun _ => (1:ℝ))
      (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h01 n x).1]; exact (h01 n x).2) (ae_of_all _ hl)
    rwa [integral_indicator_one hs] at this
  have e := tendsto_nhds_unique ((key α).congr h) (key β)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

/-- The C² functions with support in (-r, r) determine a finite measure on (-r, r). -/
theorem ext_strip {r : ℝ} (h : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → (∀ y, η y ∈ Icc (0:ℝ) 1) → (∃ ρ < r, ∀ y, ρ < |y| → η y = 0) →
    ∫ y, η y ∂α = ∫ y, η y ∂β) : α.restrict (Ioo (-r) r) = β.restrict (Ioo (-r) r) := by
  refine Measure.ext_of_Ioc _ _ fun c d _ => ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  have h01 : ∀ n x, cut n c d x * win n r x ∈ Icc (0:ℝ) 1 := fun n x => by
    have h1 : cut n c d x ∈ Icc (0:ℝ) 1 := st_mul _ _
    have h2 : win n r x ∈ Icc (0:ℝ) 1 := st_mul _ _
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hsm : ∀ n, ContDiff ℝ 2 fun x => cut n c d x * win n r x := fun n => (cut_smooth n c d).mul (win_smooth n r)
  refine lim_set (measurableSet_Ioc.inter measurableSet_Ioo) (g := fun n x => cut n c d x * win n r x)
    (fun n => (hsm n).continuous) h01 (fun x => ?_) fun n => h _ (hsm n) (h01 n)
      ⟨r - 1 / ((n:ℝ)+1), sub_lt_self _ (by positivity), fun y hy => by rw [win_zero n hy, mul_zero]⟩
  rw [inter_indicator_one]
  exact (cut_lim c d x).mul (win_lim r x)

/-- The C² functions with compact support determine a finite measure on ℝ. -/
theorem ext_line (h : ∀ a : ℝ → ℝ, ContDiff ℝ 2 a → HasCompactSupport a → ∫ x, a x ∂α = ∫ x, a x ∂β) : α = β := by
  refine Measure.ext_of_Ioc _ _ fun c d _ => ?_
  exact lim_set measurableSet_Ioc (g := fun n => cut n c d) (fun n => (cut_smooth n c d).continuous) (fun n x => st_mul _ _)
    (cut_lim c d) fun n => h _ (cut_smooth n c d) (cut_supp n c d)

end Line

/-- A smooth function with compact support whose translates by 2πℤ add up to 1. -/
def unit (x : ℝ) : ℝ := Real.smoothTransition (x / (2*π) + 1) - Real.smoothTransition (x / (2*π))

theorem unit_smooth : ContDiff ℝ 2 unit := (st_smooth (by fun_prop)).sub (st_smooth (by fun_prop))

theorem unit_zero {x : ℝ} (h : 2 * π ≤ |x|) : unit x = 0 := by
  have hp : 0 < 2 * π := Real.two_pi_pos
  unfold unit
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have h1 : 1 ≤ x / (2*π) := (one_le_div hp).2 h
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [abs_of_nonpos h0] at h
    have h1 : x / (2*π) ≤ -1 := by rw [div_le_iff₀ hp]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem unit_supp : HasCompactSupport unit :=
  HasCompactSupport.intro (isCompact_Icc (a := -(2*π)) (b := 2*π)) fun x hx => unit_zero (by
    by_contra h; exact hx (abs_le.1 (not_le.1 h).le))

/-- The periodization of `unit` times a 2π-periodic function g is g. -/
theorem periodize_unit {g : ℝ → ℝ} (hg : ∀ (x : ℝ) (n : ℤ), g (x + n * (2 * π)) = g x) (x : ℝ) :
    periodize (fun x => unit x * g x) (x : Circ) = g x := by
  have hp : 0 < 2 * π := Real.two_pi_pos
  set y := toIcoMod hp 0 x with hy
  have hm := toIcoMod_mem_Ico hp 0 x
  rw [← hy, zero_add] at hm
  have hx : x = y + toIcoDiv hp 0 x * (2 * π) := by
    have := toIcoMod_add_toIcoDiv_zsmul hp 0 x
    rw [zsmul_eq_mul] at this; exact this.symm
  have hc : (x : Circ) = (y : Circ) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-toIcoDiv hp 0 x, by rw [zsmul_eq_mul]; push_cast; linarith⟩
  have hgx : g x = g y := by rw [hx]; exact hg _ _
  rw [hc, hgx, periodize_coe, tsum_eq_sum (s := {0, -1}) fun n hn => ?_]
  · rw [Finset.sum_pair (by norm_num), hg, hg, ← add_mul]
    have h1 : y / (2*π) < 1 := (div_lt_one hp).2 hm.2
    have h0 : 0 ≤ y / (2*π) := div_nonneg hm.1 hp.le
    have e1 : (y + ((0:ℤ):ℝ) * (2*π)) / (2*π) = y / (2*π) := by push_cast; ring
    have e2 : (y + ((-1:ℤ):ℝ) * (2*π)) / (2*π) = y / (2*π) - 1 := by push_cast; field_simp; ring
    unfold unit
    rw [e1, e2, sub_add_cancel, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y / (2*π) + 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : y / (2*π) - 1 ≤ 0)]
    ring
  · have h2 : 2 * π ≤ |y + n * (2*π)| := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rcases (by omega : 1 ≤ n ∨ n ≤ -2) with h | h
      · have : (1:ℝ) ≤ n := by exact_mod_cast h
        refine le_trans ?_ (le_abs_self _)
        nlinarith [hm.1]
      · have : (n:ℝ) ≤ -2 := by exact_mod_cast h
        refine le_trans ?_ (neg_le_abs _)
        nlinarith [hm.2]
    rw [unit_zero h2, zero_mul]

theorem ek_re_im (k : ℤ) (x : ℝ) : ek k (x : Circ) = (Real.cos (k * x) : ℂ) + (Real.sin (k * x) : ℂ) * Complex.I := by
  rw [ek_coe, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  push_cast; rfl

/-- The periodizations of the C² functions with compact support determine a finite measure on the circle.  The proof compares the
Fourier coefficients of the two measures; no measure is computed from its transform here. -/
theorem ext_circ {α β : Measure Circ} [IsFiniteMeasure α] [IsFiniteMeasure β] (h : ∀ a : ℝ → ℝ, ContDiff ℝ 2 a →
    HasCompactSupport a → ∫ x, periodize a x ∂α = ∫ x, periodize a x ∂β) : α = β := by
  have per : ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → (∀ (x : ℝ) (n : ℤ), g (x + n * (2 * π)) = g x) → ∀ G : Circ → ℝ,
      (∀ x : ℝ, G (x : Circ) = g x) → ∫ x, G x ∂α = ∫ x, G x ∂β := fun g hg hp G hG => by
    have e : G = periodize fun x => unit x * g x := by
      funext x
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (hG x).trans (periodize_unit hp x).symm
    rw [e]
    exact h _ (unit_smooth.mul hg) unit_supp.mul_right
  have hint : ∀ (k : ℤ) (γ : Measure Circ) [IsFiniteMeasure γ], Integrable (ek k) γ := fun k γ _ =>
    Integrable.of_bound (continuous_ek k).aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_ek k x).le)
  have key : ∀ k : ℤ, ∫ x, ek k x ∂α = ∫ x, ek k x ∂β := fun k => by
    have hc : ∀ (f : ℝ → ℝ), Function.Periodic f (2*π) → ∀ (x : ℝ) (n : ℤ), f (k * (x + n * (2*π))) = f (k * x) := by
      intro f hf x n
      have := hf.int_mul (k * n) (k * x)
      rw [← this]; congr 1; push_cast; ring
    have h1 := per (fun x => Real.cos (k * x)) (by fun_prop) (hc _ Real.cos_periodic) (fun x => (ek k x).re)
      fun x => by rw [ek_re_im, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have h2 := per (fun x => Real.sin (k * x)) (by fun_prop) (hc _ Real.sin_periodic) (fun x => (ek k x).im)
      fun x => by rw [ek_re_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    refine Complex.ext ?_ ?_
    · have a1 := integral_re (𝕜 := ℂ) (hint k α)
      have a2 := integral_re (𝕜 := ℂ) (hint k β)
      exact (a1.symm.trans h1).trans a2
    · have a1 := integral_im (𝕜 := ℂ) (hint k α)
      have a2 := integral_im (𝕜 := ℂ) (hint k β)
      exact (a1.symm.trans h2).trans a2
  have hm : Measurable fun x : Circ => (x, (0:ℝ)) := by fun_prop
  have hw : ∀ (γ : Measure Circ) [IsFiniteMeasure γ] (k : ℤ) (q : ℝ),
      ∫ p, circChars.wave k q p ∂(γ.map fun x => (x, (0:ℝ))) = ∫ x, ek k x ∂γ := fun γ _ k q => by
    rw [integral_map hm.aemeasurable (circChars.continuous_wave k q).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ek k x * Complex.exp (q * ((0:ℝ):ℂ) * Complex.I) = ek k x
    simp
  have e : α.map (fun x => (x, (0:ℝ))) = β.map fun x => (x, (0:ℝ)) :=
    circChars.ext_measure fun k q => by rw [hw α k q, hw β k q]; exact key k
  have := congrArg (fun m => Measure.map Prod.fst m) e
  simp only [Measure.map_map measurable_fst hm] at this
  simpa [Function.comp_def] using this

#print axioms ext_line
#print axioms ext_circ

end XXZ.AnnalsGibbs.TBA.Original
