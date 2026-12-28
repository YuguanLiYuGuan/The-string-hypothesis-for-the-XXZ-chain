import AnnalsGibbs.ClaudeTBAGrowC
import AnnalsGibbs.ClaudeTBAGradC
import AnnalsGibbs.ClaudeTBARootsC
import AnnalsGibbs.ClaudeTBATrunc3
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

/-!
The increments of the function f_x of (5.8) on the cylinder (10_axisroots.tex:79-86).

For Δ > 1 write log|2 sin((x+iu)/2)| = |u|/2 + log|1 - e^{-|u|+ix}|.  The first term has slope at most 1/2, so that its part of
the increment f_x(u₂) - f_x(u₁), u₁ ≤ u₂, is at most zero, also for sources at the two ends.  The second term is absolutely
integrable on the cylinder, with ∫∫ |log|1 - e^{-|u|+ix}|| dx du ≤ 8π, and does not occur for sources at the ends.  The strips
sampled at nt ± y_n cover every height at most twice.  Hence the positive parts of the increments f_x(nt+y_n) - f_x(nt-y_n),
integrated over x and 0 < y < t and summed over n, are at most 16πν (`circ_sum`), where ν is the mass of μ, and a lower bound c/n
on a set of positive measure is impossible (`circ_no_growth`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis

/-! ### The remainder -/

/-- log|1 - e^{-|u|+ix}|. -/
def RU (u x : ℝ) : ℝ := Real.log ‖1 - Complex.exp (((-|u| : ℝ) : ℂ) + x * Complex.I)‖

theorem exp_cosh (u : ℝ) : 2 * Real.exp (-|u|) * Real.cosh u = 1 + Real.exp (-|u|)^2 := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 : Real.exp (-|u|) * Real.exp |u| = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination h1

theorem normSq_one_sub (u x : ℝ) : Complex.normSq (1 - Complex.exp (((-|u| : ℝ) : ℂ) + x * Complex.I)) =
    2 * Real.exp (-|u|) * (Real.cosh u - Real.cos x) := by
  have h1 := exp_cosh u
  have h2 := Real.sin_sq_add_cos_sq x
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination Real.exp (-|u|)^2 * h2 - h1

/-- log|2 sin((x+iu)/2)| = |u|/2 + log|1 - e^{-|u|+ix}|. -/
theorem log_two_sin (x u : ℝ) : Real.log ‖2 * Complex.sin (((x:ℂ) + u * Complex.I) / 2)‖ = |u| / 2 + RU u x := by
  have e : Complex.normSq 2 = 4 := by rw [Complex.normSq_apply]; norm_num
  rw [RU, log_norm_eq, log_norm_eq, Complex.normSq_mul, normSq_sin_half, normSq_one_sub, e]
  by_cases h : Real.cosh u - Real.cos x = 0
  · have h1 : u = 0 := by
      by_contra hu
      have := Real.one_lt_cosh.2 hu
      linarith [Real.cos_le_one x]
    rw [h, h1]; simp
  · rw [show 2 * Real.exp (-|u|) * (Real.cosh u - Real.cos x) = Real.exp (-|u|) * (4 * ((Real.cosh u - Real.cos x) / 2)) by ring,
      Real.log_mul (Real.exp_pos _).ne' (by simpa using h), Real.log_exp]
    ring

theorem RU_le (u x : ℝ) : RU u x ≤ Real.exp (-|u|) := by
  have h2 : ‖Complex.exp (((-|u| : ℝ) : ℂ) + x * Complex.I)‖ = Real.exp (-|u|) := by
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, Complex.ofReal_re]
  unfold RU
  rcases (norm_nonneg (1 - Complex.exp (((-|u| : ℝ) : ℂ) + x * Complex.I))).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact (Real.exp_pos _).le
  · have h3 := Real.log_le_sub_one_of_pos h
    have h4 := norm_sub_le (1:ℂ) (Complex.exp (((-|u| : ℝ) : ℂ) + x * Complex.I))
    rw [h2, norm_one] at h4
    linarith

theorem RU_circle (u θ : ℝ) : Real.log ‖circleMap 0 1 θ - ((Real.exp (-|u|) : ℝ) : ℂ)‖ = RU u θ := by
  rw [RU, log_norm_eq, log_norm_eq, normSq_one_sub]
  have h1 := exp_cosh u
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : circleMap 0 1 θ = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I]
  rw [h3, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  congr 2
  linear_combination h2 - h1

theorem RU_int (u : ℝ) : IntervalIntegrable (RU u) volume 0 (2 * π) := by
  have h1 := Trunc.log_circ_int (f := fun z => z - ((Real.exp (-|u|) : ℝ) : ℂ)) (w := 0) one_pos fun z _ => by fun_prop
  unfold CircleIntegrable at h1
  simp only [RU_circle] at h1
  exact h1

/-- ∫₀^{2π} log|1 - e^{-|u|+ix}| dx = 0. -/
theorem RU_mean (u : ℝ) : ∫ x in (0:ℝ)..2 * π, RU u x = 0 := by
  have h1 := circleAverage_log_norm_sub_const_eq_posLog (a := ((Real.exp (-|u|) : ℝ) : ℂ))
  rw [Real.circleAverage_def, Real.posLog_eq_zero_iff _ |>.2, smul_eq_mul] at h1
  · simp only [RU_circle] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  · rw [abs_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (abs_nonneg u)

/-- The remainder on the circle: log|sin(w/2)| + log 2 - |u|/2 for w = x + iu. -/
def remC (x : Circ) (u : ℝ) : ℝ := UCirc x u + Real.log 2 - |u| / 2

/-- Off the zero of the sine the remainder is log|1 - e^{-|u|+ix}|. -/
theorem remC_eq {x u : ℝ} (h : Real.cosh u - Real.cos x ≠ 0) : remC (x : Circ) u = RU u x := by
  have h1 := log_two_sin x u
  have h2 : Complex.sin (((x:ℂ) + u * Complex.I) / 2) ≠ 0 := fun h3 => h (by
    have h4 := normSq_sin_half x u
    rw [h3, map_zero] at h4
    linarith)
  rw [norm_mul, Real.log_mul (by norm_num) (norm_ne_zero_iff.2 h2), show ‖(2:ℂ)‖ = 2 by norm_num] at h1
  unfold remC
  rw [UCirc_coe, USin]
  linarith

theorem remC_meas₂ : Measurable fun p : Circ × ℝ => remC p.1 p.2 :=
  (Lim.meas_UCirc₂.add_const _).sub ((continuous_abs.measurable.comp measurable_snd).div_const 2)

/-- ∫|log|1 - e^{-|u|+ix}||dx ≤ 4πe^{-|u|} over the circle. -/
theorem remC_int (u : ℝ) : ∫⁻ x : Circ, ENNReal.ofReal |remC x u| ≤ ENNReal.ofReal (4 * π * Real.exp (-|u|)) := by
  have hpi := Real.two_pi_pos
  have h1 : IntegrableOn (RU u) (Ioc 0 (2 * π)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1 (RU_int u)
  have h2 : ∫ x in Ioc 0 (2 * π), RU u x = 0 := by rw [← intervalIntegral.integral_of_le hpi.le, RU_mean]
  have h3 : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc 0 (2 * π))), remC (x : Circ) u = RU u x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume (2 * π))] with x hx hx2
    refine remC_eq fun h => ?_
    have h4 : Real.cos x = 1 := le_antisymm (Real.cos_le_one x) (by linarith [Real.one_le_cosh u])
    have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1] : -(2 * π) < x) (lt_of_le_of_ne hx.2 hx2)).1 h4
    exact hx.1.ne' h5
  rw [← AddCircle.lintegral_preimage (2 * π) 0, zero_add, lintegral_congr_ae (h3.mono fun x hx => by beta_reduce; rw [hx]),
    ← ofReal_integral_eq_lintegral_ofReal h1.abs (ae_of_all _ fun x => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : Integrable (fun _ : ℝ => 2 * Real.exp (-|u|)) (volume.restrict (Ioc 0 (2 * π))) := integrable_const _
  calc ∫ x in Ioc 0 (2 * π), |RU u x| ≤ ∫ x in Ioc 0 (2 * π), (2 * Real.exp (-|u|) - RU u x) := by
        refine integral_mono h1.abs (hc.sub h1) fun x => ?_
        have h4 := RU_le u x
        have h5 := Real.exp_pos (-|u|)
        change |RU u x| ≤ 2 * Real.exp (-|u|) - RU u x
        rw [abs_le]; constructor <;> linarith
    _ = 4 * π * Real.exp (-|u|) := by
        rw [integral_sub hc h1, h2, setIntegral_const, Real.volume_real_Ioc_of_le hpi.le, smul_eq_mul]
        ring

/-- ∫∫|log|1 - e^{-|u|+ix}||dx du ≤ 8π on the cylinder. -/
theorem bound_total : ∫⁻ u : ℝ, ENNReal.ofReal (4 * π * Real.exp (-|u|)) = ENNReal.ofReal (8 * π) := by
  have h1 : ∫ u : ℝ, Real.exp (-|u|) = 2 := by
    rw [integral_comp_abs (f := fun u => Real.exp (-u)), integral_exp_neg_Ioi_zero, mul_one]
  have h2 : Integrable fun u : ℝ => Real.exp (-|u|) := .of_integral_ne_zero (by rw [h1]; norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal (h2.const_mul _) (ae_of_all _ fun u => by positivity), integral_const_mul, h1]
  congr 1; ring

theorem remC_total : ∫⁻ u : ℝ, ∫⁻ x : Circ, ENNReal.ofReal |remC x u| ≤ ENNReal.ofReal (8 * π) :=
  (lintegral_mono remC_int).trans bound_total.le

/-! ### The increments -/

/-- |log|1 - e^{…}|| at the distance from a finite source; zero for the two ends. -/
def remE (x : Circ) (u : ℝ) : Cyl → ℝ≥0∞ := Sum.elim (fun p => ENNReal.ofReal |remC (x - p.1) (u - p.2)|) fun _ => 0

/-- The linear part of the increment of f_x is at most zero, also for sources at the ends: for u₁ ≤ u₂ the increment
f_x(u₂) - f_x(u₁) is at most the integral of the absolute values of the two remainders. -/
theorem fC_incr {μ : Measure Cyl} [IsFiniteMeasure μ] {x : Circ} {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (h1 : Integrable (kerCyl x u₁) μ)
    (h2 : Integrable (kerCyl x u₂) μ) :
    ENNReal.ofReal (fC μ x u₂ - fC μ x u₁) ≤ ∫⁻ c, (remE x u₂ c + remE x u₁ c) ∂μ := by
  set g : Cyl → ℝ := fun c => kerCyl x u₂ c - kerCyl x u₁ c - (u₂ - u₁) / 2 with hg
  have hi : Integrable g μ := (h2.sub h1).sub (integrable_const _)
  have e1 : fC μ x u₂ - fC μ x u₁ = ∫ c, g c ∂μ := by
    have e3 : ∫ c, g c ∂μ = (∫ c, (kerCyl x u₂ c - kerCyl x u₁ c) ∂μ) - ∫ _c : Cyl, (u₂ - u₁) / 2 ∂μ :=
      integral_sub (h2.sub h1) (integrable_const _)
    rw [e3, integral_sub h2 h1, integral_const, smul_eq_mul]
    unfold fC VC; ring
  have e2 : ∫ c, g c ∂μ ≤ ∫ c, max (g c) 0 ∂μ := integral_mono hi hi.pos_part fun c => le_max_left _ _
  rw [e1]
  refine (ENNReal.ofReal_le_ofReal e2).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part (ae_of_all _ fun c => le_max_right _ _)]
  refine lintegral_mono fun c => ?_
  rcases c with p | b
  · change ENNReal.ofReal (max (g (.inl p)) 0) ≤ ENNReal.ofReal |remC (x - p.1) (u₂ - p.2)| +
      ENNReal.ofReal |remC (x - p.1) (u₁ - p.2)|
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
    have h3 : |u₂ - p.2| ≤ |u₁ - p.2| + (u₂ - u₁) := by
      have := abs_add_le (u₁ - p.2) (u₂ - u₁)
      rwa [show u₁ - p.2 + (u₂ - u₁) = u₂ - p.2 by ring, abs_of_nonneg (sub_nonneg.2 hu)] at this
    have h4 := le_abs_self (remC (x - p.1) (u₂ - p.2))
    have h5 := neg_le_abs (remC (x - p.1) (u₁ - p.2))
    have h6 : g (.inl p) = (|u₂ - p.2| - |u₁ - p.2| - (u₂ - u₁)) / 2 + remC (x - p.1) (u₂ - p.2) - remC (x - p.1) (u₁ - p.2) := by
      change UCirc (x - p.1) (u₂ - p.2) - (|p.2| / 2 - Real.log 2) - (UCirc (x - p.1) (u₁ - p.2) - (|p.2| / 2 - Real.log 2)) -
        (u₂ - u₁) / 2 = _
      unfold remC; ring
    rw [h6]; linarith
  · have h3 : g (.inr b) ≤ 0 := by
      cases b
      · change u₂ / 2 - u₁ / 2 - (u₂ - u₁) / 2 ≤ 0; linarith
      · change -u₂ / 2 - -u₁ / 2 - (u₂ - u₁) / 2 ≤ 0; linarith
    rw [max_eq_right h3, ENNReal.ofReal_zero]
    exact bot_le

/-! ### The strips -/

theorem flip_int {t : ℝ} (F : ℝ → ℝ≥0∞) : ∫⁻ y in Ioo 0 t, F (t - y) = ∫⁻ y in Ioo 0 t, F y := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self ((Ioo 0 t).indicator F) t]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Ioo 0 t
  · rw [indicator_of_mem hy, indicator_of_mem (show t - y ∈ Ioo 0 t from ⟨by linarith [hy.2], by linarith [hy.1]⟩)]
  · rw [indicator_of_notMem hy, indicator_of_notMem fun h : t - y ∈ Ioo 0 t => hy ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- The strips (nt, nt+t) and (nt-t, nt), n ≥ 0, cover every height at most twice; y_n is y or t - y. -/
theorem strips {t : ℝ} {a : ℕ → ℝ → ℝ} (ha : ∀ n, (a n = fun y => y) ∨ a n = fun y => t - y)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∑' n : ℕ, ∫⁻ y in Ioo 0 t, (g (n * t + a n y) + g (n * t - a n y)) ≤ 2 * ∫⁻ u, g u := by
  have h1 : ∀ n : ℕ, ∫⁻ y in Ioo 0 t, (g (n * t + a n y) + g (n * t - a n y)) =
      ∫⁻ y in Ioo 0 t, (g (n * t + y) + g (n * t - y)) := fun n => by
    rcases ha n with e | e <;> rw [e]
    exact flip_int fun y => g (n * t + y) + g (n * t - y)
  have h2 : ∀ n : ℕ, ∫⁻ y in Ioo 0 t, g (n * t + y) = ∫⁻ u in Ioo (0 + (n:ℤ) • t) (0 + ((n:ℤ) + 1) • t), g u := fun n => by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_left_eq_self ((Ioo (0 + (n:ℤ) • t) (0 + ((n:ℤ) + 1) • t)).indicator g) ((n:ℝ) * t)]
    refine lintegral_congr fun y => ?_
    have e : (n:ℝ) * t + y ∈ Ioo (0 + (n:ℤ) • t) (0 + ((n:ℤ) + 1) • t) ↔ y ∈ Ioo 0 t := by
      simp only [mem_Ioo, zsmul_eq_mul]; push_cast
      constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ Ioo 0 t
    · rw [indicator_of_mem hy, indicator_of_mem (e.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (e.1 h)]
  have h3 : ∀ n : ℕ, ∫⁻ y in Ioo 0 t, g (n * t - y) = ∫⁻ u in Ioo (-t + (n:ℤ) • t) (-t + ((n:ℤ) + 1) • t), g u := fun n => by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self ((Ioo (-t + (n:ℤ) • t) (-t + ((n:ℤ) + 1) • t)).indicator g) ((n:ℝ) * t)]
    refine lintegral_congr fun y => ?_
    have e : (n:ℝ) * t - y ∈ Ioo (-t + (n:ℤ) • t) (-t + ((n:ℤ) + 1) • t) ↔ y ∈ Ioo 0 t := by
      simp only [mem_Ioo, zsmul_eq_mul]; push_cast
      constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ Ioo 0 t
    · rw [indicator_of_mem hy, indicator_of_mem (e.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (e.1 h)]
  have h4 : ∀ b : ℝ, ∑' n : ℕ, ∫⁻ u in Ioo (b + (n:ℤ) • t) (b + ((n:ℤ) + 1) • t), g u ≤ ∫⁻ u, g u := fun b => by
    have h5 := (pairwise_disjoint_Ioo_add_zsmul b t).comp_of_injective Nat.cast_injective
    rw [← lintegral_iUnion (s := fun n : ℕ => Ioo (b + (n:ℤ) • t) (b + ((n:ℤ) + 1) • t)) (fun _ => measurableSet_Ioo) h5]
    exact setLIntegral_le_lintegral _ _
  have h6 : ∀ n : ℕ, ∫⁻ y in Ioo 0 t, (g (n * t + y) + g (n * t - y)) =
      (∫⁻ u in Ioo (0 + (n:ℤ) • t) (0 + ((n:ℤ) + 1) • t), g u) +
        ∫⁻ u in Ioo (-t + (n:ℤ) • t) (-t + ((n:ℤ) + 1) • t), g u := fun n => by
    have h7 : Measurable fun y : ℝ => g (n * t + y) := hg.comp (measurable_const.add measurable_id)
    rw [lintegral_add_left h7, h2, h3]
  simp only [h1, h6]
  rw [tsum_add, two_mul]
  exact add_le_add (h4 0) (h4 (-t))

/-! ### The sum over the strips -/

/-- Integrals over the cylinder with its ends of functions that vanish at the ends. -/
theorem cyl_lint (μ : Measure Cyl) (F : Cyl → ℝ≥0∞) (h : ∀ b, F (.inr b) = 0) :
    ∫⁻ c, F c ∂μ = ∫⁻ p, F (.inl p) ∂(mC μ) := by
  unfold mC
  rw [← inl_emb.lintegral_map, inl_emb.map_comap, ← lintegral_indicator inl_emb.measurableSet_range]
  refine lintegral_congr fun c => ?_
  rcases c with p | b
  · rw [indicator_of_mem (mem_range_self p)]
  · rw [indicator_of_notMem (by rintro ⟨p, hp⟩; exact Sum.inl_ne_inr hp), h]

/-- 4πe^{-|v|}, the bound of `remC_int`. -/
def bR (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal (4 * π * Real.exp (-|v|))

theorem bR_meas : Measurable bR := by unfold bR; fun_prop

theorem rem_meas (u : ℝ) : Measurable fun s : Circ × (Circ × ℝ) => ENNReal.ofReal |remC (s.1 - s.2.1) (u - s.2.2)| := by
  have h1 : Measurable fun s : Circ × (Circ × ℝ) => (s.1 - s.2.1, u - s.2.2) :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).prodMk
      (measurable_const.sub (measurable_snd.comp measurable_snd))
  exact (continuous_abs.measurable.comp (remC_meas₂.comp h1)).ennreal_ofReal

theorem rem_x (u : ℝ) (p : Circ × ℝ) : ∫⁻ x : Circ, ENNReal.ofReal |remC (x - p.1) (u - p.2)| ≤ bR (u - p.2) := by
  rw [lintegral_sub_right_eq_self (fun x : Circ => ENNReal.ofReal |remC x (u - p.2)|) p.1]
  exact remC_int _

theorem rem_swap (μ : Measure Cyl) [IsFiniteMeasure μ] (u₁ u₂ : ℝ) :
    ∫⁻ x : Circ, ∫⁻ c, (remE x u₂ c + remE x u₁ c) ∂μ ≤ ∫⁻ p, (bR (u₂ - p.2) + bR (u₁ - p.2)) ∂(mC μ) := by
  have h1 : ∀ x : Circ, ∫⁻ c, (remE x u₂ c + remE x u₁ c) ∂μ = ∫⁻ p, (ENNReal.ofReal |remC (x - p.1) (u₂ - p.2)| +
      ENNReal.ofReal |remC (x - p.1) (u₁ - p.2)|) ∂(mC μ) := fun x =>
    cyl_lint μ (fun c => remE x u₂ c + remE x u₁ c) fun b => add_zero 0
  rw [lintegral_congr h1, lintegral_lintegral_swap ((rem_meas u₂).add (rem_meas u₁)).aemeasurable]
  refine lintegral_mono fun p => ?_
  have h2 : Measurable fun x : Circ => ENNReal.ofReal |remC (x - p.1) (u₂ - p.2)| := by
    have h3 : Measurable fun x : Circ => (x, p) := measurable_id.prodMk measurable_const
    have h4 := (rem_meas u₂).comp h3
    exact h4
  rw [lintegral_add_left h2]
  exact add_le_add (rem_x u₂ p) (rem_x u₁ p)

/-- At almost every height the kernel is integrable for almost every x. -/
theorem int_height (μ : Measure Cyl) [IsFiniteMeasure μ] : ∀ᵐ u : ℝ, ∀ᵐ x : Circ, Integrable (kerCyl x u) μ := by
  have h1 : ∀ᵐ q : Circ × ℝ, Integrable (kerCyl q.1 q.2) μ := (Lim.int_circ μ).mono fun q hq => hq.1
  have h2 : ∀ᵐ q : ℝ × Circ ∂((volume : Measure ℝ).prod volume), Integrable (kerCyl q.2 q.1) μ :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure Circ))).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

section Sum
variable {t : ℝ} {a : ℕ → ℝ → ℝ} (ha : ∀ n, (a n = fun y => y) ∨ a n = fun y => t - y)
include ha

theorem strip_ae (μ : Measure Cyl) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ᵐ y : ℝ, (∀ᵐ x : Circ, Integrable (kerCyl x (n * t + a n y)) μ) ∧
      ∀ᵐ x : Circ, Integrable (kerCyl x (n * t - a n y)) μ := by
  have p1 : ∀ b : ℝ, ∀ᵐ y : ℝ, ∀ᵐ x : Circ, Integrable (kerCyl x (b + y)) μ := fun b =>
    (measurePreserving_add_left volume b).quasiMeasurePreserving.ae
      (p := fun u => ∀ᵐ x : Circ, Integrable (kerCyl x u) μ) (int_height μ)
  have p2 : ∀ b : ℝ, ∀ᵐ y : ℝ, ∀ᵐ x : Circ, Integrable (kerCyl x (b - y)) μ := fun b =>
    (Measure.measurePreserving_sub_left volume b).quasiMeasurePreserving.ae
      (p := fun u => ∀ᵐ x : Circ, Integrable (kerCyl x u) μ) (int_height μ)
  rcases ha n with e | e <;> rw [e]
  · exact (p1 _).and (p2 _)
  · filter_upwards [p2 (n * t + t), p1 (n * t - t)] with y h1 h2
    have e1 : (n:ℝ) * t + (t - y) = n * t + t - y := by ring
    have e2 : (n:ℝ) * t - (t - y) = n * t - t + y := by ring
    rw [e1, e2]
    exact ⟨h1, h2⟩

theorem strip_meas (n : ℕ) : Measurable (a n) := by
  rcases ha n with e | e <;> rw [e]
  · exact measurable_id
  · exact measurable_const.sub measurable_id

theorem strip_le (μ : Measure Cyl) [IsFiniteMeasure μ] (n : ℕ) :
    ∫⁻ y in Ioo 0 t, ∫⁻ x : Circ, ENNReal.ofReal (fC μ x (n * t + a n y) - fC μ x (n * t - a n y)) ≤
      ∫⁻ y in Ioo 0 t, ∫⁻ p, (bR (n * t + a n y - p.2) + bR (n * t - a n y - p.2)) ∂(mC μ) := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (strip_ae ha μ n), ae_restrict_mem measurableSet_Ioo] with y hy hy2
  have h2 : 0 ≤ a n y := by
    rcases ha n with e | e <;> rw [e]
    · exact hy2.1.le
    · exact sub_nonneg.2 hy2.2.le
  refine (lintegral_mono_ae ?_).trans (rem_swap μ (n * t - a n y) (n * t + a n y))
  filter_upwards [hy.1, hy.2] with x h3 h4
  exact fC_incr (by linarith) h4 h3

theorem strip_meas₁ (n : ℕ) :
    Measurable fun s : ℝ × (Circ × ℝ) => bR (n * t + a n s.1 - s.2.2) + bR (n * t - a n s.1 - s.2.2) := by
  have q1 : Measurable fun s : ℝ × (Circ × ℝ) => a n s.1 := (strip_meas ha n).comp measurable_fst
  have q2 : Measurable fun s : ℝ × (Circ × ℝ) => s.2.2 := measurable_snd.comp measurable_snd
  exact (bR_meas.comp ((measurable_const.add q1).sub q2)).add (bR_meas.comp ((measurable_const.sub q1).sub q2))

theorem strip_meas₂ (n : ℕ) : Measurable fun p : Circ × ℝ =>
    ∫⁻ y in Ioo 0 t, (bR (n * t + a n y - p.2) + bR (n * t - a n y - p.2)) := by
  have hm : Measurable fun s : (Circ × ℝ) × ℝ => bR (n * t + a n s.2 - s.1.2) + bR (n * t - a n s.2 - s.1.2) := by
    have h1 := (strip_meas₁ ha n).comp (measurable_swap (α := Circ × ℝ) (β := ℝ))
    exact h1
  exact hm.lintegral_prod_right'

/-- **The increments of f_x are summable** (10_axisroots.tex:79-86).  For a measure of mass ν on the cylinder with its ends and
y_n = y or t - y, the positive parts of f_x(nt+y_n) - f_x(nt-y_n), integrated over the circle and over 0 < y < t and summed over
all n ≥ 0, are at most 16πν. -/
theorem circ_sum (μ : Measure Cyl) [IsFiniteMeasure μ] :
    ∑' n : ℕ, ∫⁻ y in Ioo 0 t, ∫⁻ x : Circ, ENNReal.ofReal (fC μ x (n * t + a n y) - fC μ x (n * t - a n y)) ≤
      ENNReal.ofReal (16 * π) * μ univ := by
  have h1 : ∀ n : ℕ, ∫⁻ y in Ioo 0 t, ∫⁻ x : Circ, ENNReal.ofReal (fC μ x (n * t + a n y) - fC μ x (n * t - a n y)) ≤
      ∫⁻ p, (∫⁻ y in Ioo 0 t, (bR (n * t + a n y - p.2) + bR (n * t - a n y - p.2))) ∂(mC μ) := fun n => by
    refine (strip_le ha μ n).trans (le_of_eq ?_)
    exact lintegral_lintegral_swap (strip_meas₁ ha n).aemeasurable
  refine (tsum_le_tsum h1).trans ?_
  rw [← lintegral_tsum fun n => (strip_meas₂ ha n).aemeasurable]
  have h5 : ∀ p : Circ × ℝ, ∑' n : ℕ, ∫⁻ y in Ioo 0 t, (bR (n * t + a n y - p.2) + bR (n * t - a n y - p.2)) ≤
      ENNReal.ofReal (16 * π) := fun p => by
    refine (strips ha (fun u => bR (u - p.2)) (bR_meas.comp (measurable_id.sub_const _))).trans ?_
    rw [lintegral_sub_right_eq_self bR p.2, show ∫⁻ v, bR v = ENNReal.ofReal (8 * π) from bound_total,
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (lintegral_mono h5).trans ?_
  rw [lintegral_const]
  refine mul_le_mul' le_rfl ?_
  rw [mC, inl_emb.comap_apply]
  exact measure_mono (subset_univ _)

/-- **No growth on a set of positive measure.**  If f_x(nt+y_n) - f_x(nt-y_n) ≥ c/n for all n ≥ n₁ and all (x,y) in a measurable
set 𝓑 with 0 < y < t, where c > 0, then 𝓑 has measure zero. -/
theorem circ_no_growth (μ : Measure Cyl) [IsFiniteMeasure μ] {B : Set (Circ × ℝ)} (hB : MeasurableSet B)
    (hBt : ∀ q ∈ B, q.2 ∈ Ioo 0 t) {c : ℝ} (hc : 0 < c) {n₁ : ℕ} (h : ∀ n : ℕ, n₁ ≤ n → ∀ q ∈ B,
      c / (n:ℝ) ≤ fC μ q.1 (n * t + a n q.2) - fC μ q.1 (n * t - a n q.2)) : volume B = 0 := by
  by_contra h0
  have h1 : ∀ n : ℕ, n₁ ≤ n → ENNReal.ofReal (c / (n:ℝ)) * volume B ≤ ∫⁻ y in Ioo 0 t, ∫⁻ x : Circ,
      ENNReal.ofReal (fC μ x (n * t + a n y) - fC μ x (n * t - a n y)) := fun n hn => by
    have e : volume B = ∫⁻ y : ℝ, volume ((fun x : Circ => (x, y)) ⁻¹' B) := Measure.prod_apply_symm hB
    rw [e, ← lintegral_const_mul _ (measurable_measure_prodMk_right hB), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Ioo 0 t
    · rw [indicator_of_mem hy, ← lintegral_indicator_const (measurable_prodMk_right hB)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ (fun x : Circ => (x, y)) ⁻¹' B
      · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (h n hn (x, y) hx)
      · rw [indicator_of_notMem hx]; exact bot_le
    · have e2 : (fun x : Circ => (x, y)) ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun x hx => hy (hBt (x, y) hx)
      rw [e2, measure_empty, mul_zero]; exact bot_le
  have h2 : ∑' m : ℕ, ENNReal.ofReal (c / ((m + n₁ : ℕ):ℝ)) * volume B ≤ ENNReal.ofReal (16 * π) * μ univ :=
    (tsum_le_tsum fun m => h1 (m + n₁) (by omega)).trans
      ((tsum_comp_le_tsum_of_injective (add_left_injective n₁) _).trans (circ_sum ha μ))
  rw [ENNReal.tsum_mul_right] at h2
  have h3 : ∑' m : ℕ, ENNReal.ofReal (c / ((m + n₁ : ℕ):ℝ)) ≠ ∞ := fun h4 => by
    rw [h4, ENNReal.top_mul h0] at h2
    exact absurd h2 (not_le.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have h6 : Summable fun m : ℕ => c / ((m + n₁ : ℕ):ℝ) :=
    (ENNReal.summable_toReal h3).congr fun m => ENNReal.toReal_ofReal (by positivity)
  have h7 := (summable_nat_add_iff (f := fun n : ℕ => c / (n:ℝ)) n₁).1 h6
  have h8 : Summable fun n : ℕ => 1 / (n:ℝ) := (h7.mul_left c⁻¹).congr fun n => by field_simp
  exact Real.not_summable_one_div_natCast h8

end Sum

/-- The argument of 10_axisroots.tex:79-86 for Δ > 1: for a measure of mass at most 1/2 the points with δ ≤ y ≤ t - δ and
E_{n₀}(x,y) ≠ 0 at which the property of Lemma 5.2 holds at both heights y and t - y form no set of positive measure.  Premises:
H_j bounded, measurable and positive, H_j ≥ c/j for large j (Lemma 4.2), and (4.14) for I (`Momentum`). -/
theorem circ_wrong_null {Δ : ℝ} (hΔ : 1 < Δ) {μ : Measure Cyl} [IsFiniteMeasure μ] (hν : μ.real univ ≤ 1/2)
    {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum H I) {δ : ℝ} (hδ : 0 < δ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {B : Set (Circ × ℝ)} (hB : MeasurableSet B) (h : ∀ q ∈ B, δ ≤ q.2 ∧ q.2 ≤ Real.arcosh Δ - δ ∧
      (circHeights Δ hΔ).Propagates (VC μ) I q.1 q.2 ∧ (circHeights Δ hΔ).Propagates (VC μ) I q.1 (Real.arcosh Δ - q.2) ∧
      (circHeights Δ hΔ).E (VC μ) I n₀ q.1 q.2 ≠ 0) : volume B = 0 := by
  obtain ⟨c, hc, n₁, h1⟩ := circ_wrong hΔ hν hH hp hlow hI hδ hn₀
  refine circ_no_growth (t := Real.arcosh Δ) (a := fun n => (circHeights Δ hΔ).alt n₀ n) (fun n => ?_) μ hB
    (fun q hq => ⟨hδ.trans_le (h q hq).1, (h q hq).2.1.trans_lt (sub_lt_self _ hδ)⟩) hc (n₁ := n₁) fun n hn q hq => ?_
  · by_cases e : Even (n + n₀)
    · exact .inl (funext fun y => ite_eq_left e)
    · exact .inr (funext fun y => ite_eq_right e)
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h q hq
    exact h1 n hn q.1 q.2 g1 g2 g3 g4 g5

#print axioms log_two_sin
#print axioms remC_total
#print axioms circ_sum
#print axioms circ_wrong_null

end XXZ.AnnalsGibbs.TBA.Axis
end
