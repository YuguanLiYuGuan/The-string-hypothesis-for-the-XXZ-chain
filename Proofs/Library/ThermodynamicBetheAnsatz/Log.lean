import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Prod

/-!
The one-dimensional estimate behind Lemma 5.3 (lem:logquad).

Write g(u) = log |u - (c + i r)|.  The sample points are b_n = n + y for even n and
b_n = n + 1 - y for odd n.  The quadrature error
  Σ_{n<N} (∫_n^{n+1} g - g(b_n)) + ∫_N^{b_N} (g(u) - g(b_N)) du
has absolute integral over 0 < y < 1 bounded uniformly in N, r and c.
Up to a constant |g(u)| ≤ |log |u - c||, for every r.  This replaces the separate
discussion of sources near to and far from the line.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA.LogQuad

/-- log |u - (c + i r)|. -/
def lg (r c u : ℝ) : ℝ := Real.log (r ^ 2 + (u - c) ^ 2) / 2

@[fun_prop] theorem measurable_lg (r c : ℝ) : Measurable (lg r c) := by
  unfold lg; fun_prop

theorem lg_zero (u : ℝ) : lg 0 0 u = Real.log u := by
  unfold lg
  rw [show (0:ℝ) ^ 2 + (u - 0) ^ 2 = u ^ 2 by ring, Real.log_pow]
  push_cast; ring

/-- The bound by the source on the real line, uniform in r. -/
theorem abs_lg_sub_le (r c : ℝ) {u : ℝ} (hu : u ≠ c) :
    |lg r c u - Real.log (1 + r ^ 2) / 2| ≤ |Real.log (u - c)| := by
  have hs : 0 < (u - c) ^ 2 := by
    have := sub_ne_zero.2 hu
    positivity
  have hr : 0 < 1 + r ^ 2 := by positivity
  have h1 : 0 < r ^ 2 + (u - c) ^ 2 := by positivity
  have h2 : Real.log ((u - c) ^ 2) = 2 * Real.log (u - c) := by
    rw [Real.log_pow]; push_cast; ring
  have h3 : Real.log ((u - c) ^ 2 * (1 + r ^ 2)) =
      2 * Real.log (u - c) + Real.log (1 + r ^ 2) := by
    rw [Real.log_mul hs.ne' hr.ne', h2]
  unfold lg
  rcases le_total ((u - c) ^ 2) 1 with h | h
  · have a : Real.log ((u - c) ^ 2 * (1 + r ^ 2)) ≤ Real.log (r ^ 2 + (u - c) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg r])
    have b : Real.log (r ^ 2 + (u - c) ^ 2) ≤ Real.log (1 + r ^ 2) :=
      Real.log_le_log h1 (by linarith)
    rw [h3] at a
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (u - c))]
    · linarith [abs_nonneg (Real.log (u - c))]
  · have a : Real.log (r ^ 2 + (u - c) ^ 2) ≤ Real.log ((u - c) ^ 2 * (1 + r ^ 2)) :=
      Real.log_le_log h1 (by nlinarith [sq_nonneg r])
    have b : Real.log (1 + r ^ 2) ≤ Real.log (r ^ 2 + (u - c) ^ 2) :=
      Real.log_le_log hr (by linarith)
    rw [h3] at a
    rw [abs_le]
    constructor
    · linarith [abs_nonneg (Real.log (u - c))]
    · linarith [le_abs_self (Real.log (u - c))]

/-- |log| restricted to |s| ≤ R. -/
def near (R s : ℝ) : ℝ := (Icc (-R) R).indicator (fun s => |Real.log s|) s

theorem near_nonneg (R s : ℝ) : 0 ≤ near R s := indicator_nonneg (fun _ _ => abs_nonneg _) s

@[fun_prop] theorem measurable_near (R : ℝ) : Measurable (near R) := by
  have h : Measurable fun s : ℝ => |Real.log s| := by fun_prop
  exact h.indicator measurableSet_Icc

theorem near_eq {R s : ℝ} (h : |s| ≤ R) : near R s = |Real.log s| :=
  indicator_of_mem (abs_le.1 h) _

theorem integrable_near (R : ℝ) : Integrable (near R) := by
  refine (integrable_indicator_iff measurableSet_Icc).2 ?_
  have h : IntervalIntegrable Real.log volume (-R) R := intervalIntegral.intervalIntegrable_log'
  rcases le_total (-R) R with hR | hR
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).1 h).abs
  · rcases hR.eq_or_lt with e | e
    · have e0 : R = 0 := by linarith
      subst e0
      simp [IntegrableOn]
    · rw [Icc_eq_empty (not_le.2 e)]
      exact integrableOn_empty

/-- Two values at distance at most one from each other, uniformly in r. -/
theorem abs_lg_sub_lg_le (r c : ℝ) {u v : ℝ} (hu : u ≠ c) (hv : v ≠ c) (h : |u - v| ≤ 1) :
    |lg r c u - lg r c v| ≤ (1 + near 1 (u - c)) + (1 + near 1 (v - c)) := by
  wlog huv : (v - c) ^ 2 ≤ (u - c) ^ 2 generalizing u v
  · rw [abs_sub_comm, add_comm]
    exact this hv hu (by rwa [abs_sub_comm]) (le_of_not_ge huv)
  have hs : 0 < (u - c) ^ 2 := by have := sub_ne_zero.2 hu; positivity
  have ht : 0 < (v - c) ^ 2 := by have := sub_ne_zero.2 hv; positivity
  have h1 : 0 < r ^ 2 + (u - c) ^ 2 := by positivity
  have h2 : 0 < r ^ 2 + (v - c) ^ 2 := by positivity
  have a : Real.log (r ^ 2 + (v - c) ^ 2) ≤ Real.log (r ^ 2 + (u - c) ^ 2) :=
    Real.log_le_log h2 (by linarith)
  have b : Real.log (r ^ 2 + (u - c) ^ 2) + Real.log ((v - c) ^ 2) ≤
      Real.log (r ^ 2 + (v - c) ^ 2) + Real.log ((u - c) ^ 2) := by
    rw [← Real.log_mul h1.ne' ht.ne', ← Real.log_mul h2.ne' hs.ne']
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg r])
  have e1 : Real.log ((u - c) ^ 2) = 2 * Real.log |u - c| := by
    rw [← sq_abs, Real.log_pow]; push_cast; ring
  have e2 : Real.log ((v - c) ^ 2) = 2 * Real.log |v - c| := by
    rw [← sq_abs, Real.log_pow]; push_cast; ring
  have hv0 : 0 < |v - c| := abs_pos.2 (sub_ne_zero.2 hv)
  have hu0 : 0 < |u - c| := abs_pos.2 (sub_ne_zero.2 hu)
  have key : Real.log |u - c| - Real.log |v - c| ≤ 1 + near 1 (v - c) := by
    have h4 : |u - c| ≤ |v - c| + 1 := by
      have := abs_add_le (v - c) (u - v)
      rw [show v - c + (u - v) = u - c by ring] at this
      linarith
    rcases le_total (|v - c|) 1 with h3 | h3
    · rw [near_eq h3, Real.log_abs (v - c)]
      have h5 : Real.log |u - c| ≤ |u - c| - 1 := Real.log_le_sub_one_of_pos hu0
      linarith [neg_abs_le (Real.log (v - c))]
    · have h5 : Real.log (|u - c| / |v - c|) ≤ |u - c| / |v - c| - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hu0.ne' hv0.ne'] at h5
      have h6 : |u - c| / |v - c| ≤ 2 := by
        rw [div_le_iff₀ hv0]; linarith
      linarith [near_nonneg 1 (v - c)]
  unfold lg
  rw [abs_of_nonneg (by linarith)]
  linarith [near_nonneg 1 (u - c)]

/-- The second difference far from the source. -/
theorem second_diff (r c q : ℝ) {s : ℝ} (hq : 4 ≤ |q - c|) (hs : |s| ≤ 1) :
    |lg r c (q + s) + lg r c (q - s) - 2 * lg r c q| ≤ 2 / (q - c) ^ 2 := by
  set d := q - c with hd
  have hd2 : 16 ≤ d ^ 2 := by
    rw [← sq_abs]; nlinarith
  have hs2 : s ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hs0 := sq_nonneg s
  set A := r ^ 2 + d ^ 2 with hA
  have hAd : d ^ 2 ≤ A := by nlinarith [sq_nonneg r]
  have hA0 : 0 < A := by linarith
  have h1 : 0 < r ^ 2 + (d + s) ^ 2 := by
    have : d + s ≠ 0 := by
      intro h
      have : d ^ 2 = s ^ 2 := by rw [show d = -s by linarith]; ring
      linarith
    positivity
  have h2 : 0 < r ^ 2 + (d - s) ^ 2 := by
    have : d - s ≠ 0 := by
      intro h
      have : d ^ 2 = s ^ 2 := by rw [show d = s by linarith]
      linarith
    positivity
  have e : lg r c (q + s) + lg r c (q - s) - 2 * lg r c q =
      Real.log ((r ^ 2 + (d + s) ^ 2) * (r ^ 2 + (d - s) ^ 2) / A ^ 2) / 2 := by
    unfold lg
    rw [show q + s - c = d + s by rw [hd]; ring, show q - s - c = d - s by rw [hd]; ring, ← hd, ← hA,
      Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne', Real.log_pow]
    push_cast; ring
  set X := (r ^ 2 + (d + s) ^ 2) * (r ^ 2 + (d - s) ^ 2) / A ^ 2 with hX
  have eX : (r ^ 2 + (d + s) ^ 2) * (r ^ 2 + (d - s) ^ 2) =
      A ^ 2 + (2 * A * s ^ 2 + s ^ 4 - 4 * d ^ 2 * s ^ 2) := by rw [hA]; ring
  have hX0 : 0 < X := by rw [hX]; positivity
  have up : X ≤ 1 + 3 / A := by
    rw [hX, div_le_iff₀ (by positivity), eX]
    have : (1 + 3 / A) * A ^ 2 = A ^ 2 + 3 * A := by field_simp
    rw [this]
    nlinarith [mul_nonneg hA0.le (sub_nonneg.2 hs2), mul_nonneg hs0 (sub_nonneg.2 hs2),
      mul_nonneg (sq_nonneg d) hs0]
  have lo : 1 - 2 / A ≤ X := by
    rw [hX, le_div_iff₀ (by positivity), eX]
    have : (1 - 2 / A) * A ^ 2 = A ^ 2 - 2 * A := by field_simp
    rw [this]
    nlinarith [mul_nonneg hA0.le (sub_nonneg.2 hs2), mul_nonneg hs0 hs0,
      mul_nonneg (sub_nonneg.2 hAd) hs0]
  have b1 : Real.log X ≤ 4 / A := by
    have h3 : (3:ℝ) / A ≤ 4 / A := by gcongr; norm_num
    linarith [Real.log_le_sub_one_of_pos hX0]
  have b2 : -(4 / A) ≤ Real.log X := by
    have h3 : 1 - X⁻¹ ≤ Real.log X := Real.one_sub_inv_le_log_of_pos hX0
    have h4 : 0 < 1 - 2 / A := by
      have : 2 / A ≤ 1 / 8 := by rw [div_le_iff₀ hA0]; linarith
      linarith
    have h5 : X⁻¹ ≤ (1 - 2 / A)⁻¹ := inv_anti₀ h4 lo
    have h6 : (1 - 2 / A)⁻¹ ≤ 1 + 4 / A := by
      rw [inv_le_iff_one_le_mul₀ h4]
      have : (1 + 4 / A) * (1 - 2 / A) = 1 + 2 / A * (1 - 4 / A) := by ring
      rw [this]
      have h7 : 4 / A ≤ 1 := by rw [div_le_iff₀ hA0]; linarith
      nlinarith [div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hA0.le]
    linarith
  rw [e]
  have h8 : 2 / A ≤ 2 / d ^ 2 := by gcongr
  have h9 : 4 / A = 2 * (2 / A) := by ring
  rw [abs_le]
  constructor <;> linarith

/-! ### Integrals over unit intervals -/

theorem lint_shift (a : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc (0:ℝ) 1, h (a + y) = ∫⁻ u in Icc a (a+1), h u := by
  have := (measurePreserving_add_left volume a).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding h (Icc a (a+1))
  rw [← this]
  congr 2
  ext y
  simp

theorem lint_refl (a : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc (0:ℝ) 1, h (a + 1 - y) = ∫⁻ u in Icc a (a+1), h u := by
  have := (Measure.measurePreserving_sub_left volume (a+1)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft (a+1)).measurableEmbedding h (Icc a (a+1))
  rw [← this]
  congr 2
  ext y
  simp only [mem_Icc, mem_preimage]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem lint_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h : ℝ → ℝ≥0∞) :
    (∫⁻ u in Icc a b, h u) + ∫⁻ u in Icc b c, h u = ∫⁻ u in Icc a c, h u := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc, ← setLIntegral_congr Ioc_ae_eq_Icc,
    ← setLIntegral_congr Ioc_ae_eq_Icc, ← lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun x (h1 : x ∈ Ioc a b) (h2 : x ∈ Ioc b c) => not_lt.2 h1.2 h2.1),
    Ioc_union_Ioc_eq_Ioc hab hbc]

theorem intervalIntegrable_lg (r c a b : ℝ) : IntervalIntegrable (lg r c) volume a b := by
  have h : IntervalIntegrable (fun u => Real.log (u - c)) volume a b := by
    have := (intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c
    simpa using this
  have h2 : IntervalIntegrable (fun u => lg r c u - Real.log (1 + r ^ 2) / 2) volume a b := by
    refine h.abs.mono_fun ?_ ?_
    · exact ((measurable_lg r c).sub_const _).aestronglyMeasurable
    · refine ae_restrict_of_ae ?_
      filter_upwards [Measure.ae_ne volume c] with u hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact abs_lg_sub_le r c hu
  have e : lg r c = fun u => (lg r c u - Real.log (1 + r ^ 2) / 2) + Real.log (1 + r ^ 2) / 2 := by
    ext u; ring
  rw [e]
  exact h2.add intervalIntegrable_const

theorem symm_integral {f : ℝ → ℝ} (hi : ∀ p q, IntervalIntegrable f volume p q) (q : ℝ) :
    IntervalIntegrable (fun s => f (q + s) + f (q - s)) volume 0 1 ∧
      ∫ s in (0:ℝ)..1, (f (q + s) + f (q - s)) = ∫ u in (q-1)..(q+1), f u := by
  have h1 : IntervalIntegrable (fun s => f (q + s)) volume 0 1 := by
    have := (hi q (q+1)).comp_add_left q
    rwa [sub_self, add_sub_cancel_left] at this
  have h2 : IntervalIntegrable (fun s => f (q - s)) volume 0 1 := by
    have := (hi q (q-1)).comp_sub_left q
    rwa [sub_self, sub_sub_cancel] at this
  refine ⟨h1.add h2, ?_⟩
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_comp_add_left f,
    intervalIntegral.integral_comp_sub_left f, sub_zero, add_zero, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)

theorem enorm_intervalIntegral_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ‖∫ u in a..b, f u‖ₑ ≤ ∫⁻ u in Icc a c, ‖f u‖ₑ := by
  rw [intervalIntegral.integral_of_le hab]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set fun x hx =>
    ⟨hx.1.le, hx.2.trans hbc⟩)

/-- The integrable majorant, independent of the source. -/
def maj (s : ℝ) : ℝ≥0∞ := 2 * ENNReal.ofReal (near 5 s) + ENNReal.ofReal (4 * (1 + s ^ 2)⁻¹)

@[fun_prop] theorem measurable_maj : Measurable maj := by
  unfold maj; fun_prop

theorem lintegral_maj_ne_top : ∫⁻ s, maj s ≠ ∞ := by
  unfold maj
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) ?_, ?_⟩
  · exact (integrable_near 5).lintegral_lt_top.ne
  · exact (integrable_inv_one_add_sq.const_mul 4).lintegral_lt_top.ne

/-- The error over a pair of intervals [a, a+2] is bounded by the majorant. -/
theorem pair_le (r c a : ℝ) :
    ∫⁻ y in Icc (0:ℝ) 1, ‖(∫ u in a..(a+2), lg r c u) - lg r c (a + y) - lg r c (a + 1 + 1 - y)‖ₑ ≤
      ∫⁻ u in Icc a (a+2), maj (u - c) := by
  by_cases hd : 4 ≤ |a + 1 - c|
  · -- far from the source
    set d := a + 1 - c with hdd
    have hd2 : 16 ≤ d ^ 2 := by rw [← sq_abs]; nlinarith
    have hP : ∀ y ∈ Icc (0:ℝ) 1, ‖(∫ u in a..(a+2), lg r c u) - lg r c (a + y) -
        lg r c (a + 1 + 1 - y)‖ₑ ≤ ENNReal.ofReal (4 / d ^ 2) := by
      intro y hy
      obtain ⟨hint, e1⟩ := symm_integral (intervalIntegrable_lg r c) (a+1)
      rw [show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring] at e1
      have e2 : (∫ u in a..(a+2), lg r c u) - lg r c (a + y) - lg r c (a + 1 + 1 - y) =
          (∫ s in (0:ℝ)..1, (lg r c (a + 1 + s) + lg r c (a + 1 - s) - 2 * lg r c (a+1))) -
          (lg r c (a + 1 + (1 - y)) + lg r c (a + 1 - (1 - y)) - 2 * lg r c (a+1)) := by
        rw [intervalIntegral.integral_sub hint intervalIntegrable_const, ← e1,
          intervalIntegral.integral_const, show a + 1 - (1 - y) = a + y by ring,
          show a + 1 + (1 - y) = a + 1 + 1 - y by ring]
        simp only [sub_zero, one_smul]
        ring
      have b1 : |∫ s in (0:ℝ)..1, (lg r c (a + 1 + s) + lg r c (a + 1 - s) -
          2 * lg r c (a+1))| ≤ 2 / d ^ 2 := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
          (C := 2 / d ^ 2) (f := fun s => lg r c (a + 1 + s) + lg r c (a + 1 - s) -
          2 * lg r c (a+1)) (fun s hs => by
            rw [uIoc_of_le zero_le_one] at hs
            exact second_diff r c (a+1) hd (abs_le.2 ⟨by linarith [hs.1], hs.2⟩))
        simpa using this
      have b2 := second_diff r c (a+1) (s := 1 - y) hd
        (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      rw [e2, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      rw [← hdd] at b2
      have : 4 / d ^ 2 = 2 / d ^ 2 + 2 / d ^ 2 := by ring
      linarith
    calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (4 / d ^ 2) := setLIntegral_mono' measurableSet_Icc hP
      _ = ENNReal.ofReal (4 / d ^ 2) := by simp
      _ = ∫⁻ u in Icc a (a+2), ENNReal.ofReal (2 / d ^ 2) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
          unfold maj
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
          have hu1 : |u - c| ≤ |d| + 1 := by
            have h1 := abs_add_le d (u - (a+1))
            rw [show d + (u - (a+1)) = u - c by rw [hdd]; ring] at h1
            have h2 : |u - (a+1)| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
            linarith
          have hu2 : 1 + (u - c) ^ 2 ≤ 2 * d ^ 2 := by
            rw [← sq_abs (u - c), ← sq_abs d]
            nlinarith [abs_nonneg (u - c)]
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  · -- close to the source
    set κ := Real.log (1 + r ^ 2) / 2
    set G : ℝ → ℝ := fun u => lg r c u - κ
    have hGm : Measurable G := (measurable_lg r c).sub_const κ
    have hP : ∀ y, ‖(∫ u in a..(a+2), lg r c u) - lg r c (a + y) - lg r c (a + 1 + 1 - y)‖ₑ ≤
        (∫⁻ u in Icc a (a+2), ‖G u‖ₑ) + ‖G (a + y)‖ₑ + ‖G (a + 1 + 1 - y)‖ₑ := by
      intro y
      have e : (∫ u in a..(a+2), lg r c u) - lg r c (a + y) - lg r c (a + 1 + 1 - y) =
          (∫ u in a..(a+2), G u) - G (a + y) - G (a + 1 + 1 - y) := by
        simp only [G]
        rw [intervalIntegral.integral_sub (intervalIntegrable_lg r c _ _) intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      rw [e]
      refine (eNorm_sub_le).trans (add_le_add ((eNorm_sub_le).trans (add_le_add ?_ le_rfl)) le_rfl)
      exact enorm_intervalIntegral_le (by linarith) le_rfl
    calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, ((∫⁻ u in Icc a (a+2), ‖G u‖ₑ) + ‖G (a + y)‖ₑ +
          ‖G (a + 1 + 1 - y)‖ₑ) := lintegral_mono fun y => hP y
      _ = (∫⁻ u in Icc a (a+2), ‖G u‖ₑ) + ∫⁻ u in Icc a (a+2), ‖G u‖ₑ := by
          have m1 : Measurable fun y => ‖G (a + y)‖ₑ :=
            (hGm.comp (measurable_const_add a)).eNorm
          have m2 : Measurable fun y => ‖G (a + 1 + 1 - y)‖ₑ :=
            (hGm.comp (measurable_id.const_sub (a+1+1))).eNorm
          rw [lintegral_add_right _ m2, lintegral_add_right _ m1, lint_shift a (fun u => ‖G u‖ₑ),
            lint_refl (a+1) (fun u => ‖G u‖ₑ), add_assoc,
            lint_add (by linarith) (by linarith) (fun u => ‖G u‖ₑ),
            show a + 1 + 1 = a + 2 by ring]
          simp
      _ = ∫⁻ u in Icc a (a+2), 2 * ‖G u‖ₑ := by
          rw [lintegral_const_mul _ hGm.eNorm, two_mul]
      _ ≤ _ := by
          refine setLIntegral_mono_ae' measurableSet_Icc ?_
          filter_upwards [Measure.ae_ne volume c] with u hu hua
          unfold maj
          refine le_trans ?_ le_self_add
          gcongr
          rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ((abs_lg_sub_le r c hu).trans (near_eq ?_).ge)
          have h1 := abs_add_le (a + 1 - c) (u - (a+1))
          rw [show a + 1 - c + (u - (a+1)) = u - c by ring] at h1
          have h2 : |u - (a+1)| ≤ 1 := abs_le.2 ⟨by linarith [hua.1], by linarith [hua.2]⟩
          linarith [not_le.1 hd]

#print axioms pair_le
end XXZ.AnnalsGibbs.TBA.LogQuad
end
