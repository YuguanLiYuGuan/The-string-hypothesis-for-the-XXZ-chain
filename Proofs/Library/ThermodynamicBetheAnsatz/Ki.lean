import AnnalsGibbs.ClaudeTBAShift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
Kernels at real heights for Section 5.2 (10_axisroots.tex).  K_y is the integral of
κ_{y'} = s(· + iy') + s(· - iy') over 0 ≤ y' ≤ y, with transform sinh(yk)/(k cosh(tk)).  On the
line it is (2π)⁻¹ log ((cosh X + sin Y)/(cosh X - sin Y)) with X = πx/2t, Y = πy/2t; on the circle
it is the periodization.  For 0 < y < t it lies between two positive multiples of s.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-- 2v ≤ log(1+v) - log(1-v) ≤ 2v/(1-v²) for 0 ≤ v < 1. -/
theorem log_ratio_bounds {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    2 * v ≤ Real.log (1 + v) - Real.log (1 - v) ∧
      Real.log (1 + v) - Real.log (1 - v) ≤ 2 * v / (1 - v^2) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have hn : ∀ k : ℕ, 0 ≤ (2:ℝ) * (1 / (2 * k + 1)) * v ^ (2 * k + 1) := fun k => by positivity
  constructor
  · have h2 := h.summable.sum_le_tsum {0} fun k _ => hn k
    rw [h.tsum_eq] at h2
    simpa using h2
  · have hv2 : v^2 < 1 := by nlinarith
    have h3 : HasSum (fun k : ℕ => 2 * v * (v^2)^k) (2 * v / (1 - v^2)) := by
      have := (hasSum_geometric_of_lt_one (sq_nonneg v) hv2).mul_left (2 * v)
      rwa [← div_eq_mul_inv] at this
    refine hasSum_le (fun k => ?_) h h3
    have h4 : (1:ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc 2 * (1 / (2 * (k:ℝ) + 1)) * v ^ (2 * k + 1) ≤ 2 * 1 * v ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * v * (v^2)^k := by rw [pow_succ, pow_mul]; ring

/-- The integral of κ over [0, y] on the line. -/
def KiL (t y x : ℝ) : ℝ :=
  (Real.log (Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y)) -
    Real.log (Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y))) / (2 * π)

variable {t y : ℝ}

theorem KiL_zero (t x : ℝ) : KiL t 0 x = 0 := by simp [KiL]
theorem KiL_even (t y x : ℝ) : KiL t y (-x) = KiL t y x := by
  unfold KiL; rw [mul_neg, Real.cosh_neg]
theorem KiL_odd (t y x : ℝ) : KiL t (-y) x = -KiL t y x := by
  unfold KiL; rw [mul_neg, Real.sin_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem abs_sin_lt (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    |Real.sin (π / (2*t) * y)| < Real.cosh (π / (2*t) * x) := by
  have h1 := cos_pos_of_lt ht hy
  have h2 : |Real.sin (π / (2*t) * y)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [Real.sin_sq_add_cos_sq (π / (2*t) * y)]
  exact h2.trans_le (Real.one_le_cosh _)

theorem hasDerivAt_KiL (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    HasDerivAt (fun y => KiL t y x) (kL t y x) y := by
  have h := abs_lt.1 (abs_sin_lt ht hy x)
  have hs : HasDerivAt (fun y => Real.sin (π / (2*t) * y))
      (Real.cos (π / (2*t) * y) * (π / (2*t))) y := by
    have := ((hasDerivAt_id y).const_mul (π / (2*t))).sin
    simpa using this
  have h1 := (hs.const_add (Real.cosh (π / (2*t) * x))).log (by linarith [h.1])
  have h2 := (hs.const_sub (Real.cosh (π / (2*t) * x))).log (by linarith [h.2])
  have h3 := (h1.sub h2).div_const (2 * π)
  refine h3.congr_deriv ?_
  rw [kL_formula ht]
  have e : Real.sinh (π / (2*t) * x) ^ 2 + Real.cos (π / (2*t) * y) ^ 2 =
      (Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y)) *
        (Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y)) := by
    have a1 := Real.cosh_sq (π / (2*t) * x)
    have a2 := Real.sin_sq_add_cos_sq (π / (2*t) * y)
    nlinarith
  rw [e]
  have b1 : Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y) ≠ 0 := by linarith [h.1]
  have b2 : Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y) ≠ 0 := by linarith [h.2]
  have b3 : π ≠ 0 := Real.pi_ne_zero
  generalize Real.cosh (π / (2*t) * x) = A at *
  generalize Real.sin (π / (2*t) * y) = B at *
  generalize Real.cos (π / (2*t) * y) = C at *
  field_simp
  ring

theorem continuous_KiL (ht : 0 < t) (hy : |y| < t) : Continuous (KiL t y) := by
  have h := fun x => abs_lt.1 (abs_sin_lt ht hy x)
  have hc : Continuous fun x : ℝ => Real.cosh (π / (2*t) * x) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have h1 : ∀ x, 0 < Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y) := fun x => by
    linarith [(h x).1]
  have h2 : ∀ x, 0 < Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y) := fun x => by
    linarith [(h x).2]
  exact (((hc.add continuous_const).log fun x => (h1 x).ne').sub
    ((hc.sub continuous_const).log fun x => (h2 x).ne')).div_const _

/-- K_y lies between two multiples of s. -/
theorem KiL_bounds (ht : 0 < t) (h0 : 0 ≤ y) (hy : y < t) (x : ℝ) :
    4 * t / π * Real.sin (π / (2*t) * y) * sLine t x ≤ KiL t y x ∧
      KiL t y x ≤ 4 * t / π * Real.sin (π / (2*t) * y) / Real.cos (π / (2*t) * y) ^ 2 * sLine t x := by
  have hy' : |y| < t := by rwa [abs_of_nonneg h0]
  have hc := cos_pos_of_lt ht hy'
  have hch : 0 < Real.cosh (π / (2*t) * x) := Real.cosh_pos _
  have hs0 : 0 ≤ Real.sin (π / (2*t) * y) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    calc π / (2*t) * y ≤ π / (2*t) * t := by gcongr
      _ = π / 2 := by field_simp
      _ ≤ π := by linarith [Real.pi_pos]
  have h1 := abs_sin_lt ht hy' x
  rw [abs_of_nonneg hs0] at h1
  set v := Real.sin (π / (2*t) * y) / Real.cosh (π / (2*t) * x) with hv
  have v0 : 0 ≤ v := by positivity
  have v1 : v < 1 := (div_lt_one hch).2 h1
  have hK : KiL t y x = (Real.log (1 + v) - Real.log (1 - v)) / (2 * π) := by
    unfold KiL
    have e1 : Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y) =
        Real.cosh (π / (2*t) * x) * (1 + v) := by rw [hv]; field_simp
    have e2 : Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y) =
        Real.cosh (π / (2*t) * x) * (1 - v) := by rw [hv]; field_simp
    rw [e1, e2, Real.log_mul hch.ne' (by linarith), Real.log_mul hch.ne' (by linarith)]
    ring
  have hsv : 4 * t / π * Real.sin (π / (2*t) * y) * sLine t x = 2 * v / (2 * π) := by
    unfold sLine; rw [hv]; field_simp
  obtain ⟨b1, b2⟩ := log_ratio_bounds v0 v1
  constructor
  · rw [hsv, hK]; gcongr
  · have hcv : Real.cos (π / (2*t) * y) ^ 2 ≤ 1 - v^2 := by
      have a1 : v ≤ Real.sin (π / (2*t) * y) := div_le_self hs0 (Real.one_le_cosh _)
      have a2 := Real.sin_sq_add_cos_sq (π / (2*t) * y)
      nlinarith
    rw [show 4 * t / π * Real.sin (π / (2*t) * y) / Real.cos (π / (2*t) * y) ^ 2 * sLine t x =
      (4 * t / π * Real.sin (π / (2*t) * y) * sLine t x) / Real.cos (π / (2*t) * y) ^ 2 by ring,
      hsv, hK]
    calc _ ≤ (2 * v / (1 - v^2)) / (2 * π) := by gcongr
      _ ≤ (2 * v / Real.cos (π / (2*t) * y) ^ 2) / (2 * π) := by gcongr
      _ = _ := by ring

theorem KiL_abs_le (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    |KiL t y x| ≤ 4 * t / π / Real.cos (π / (2*t) * y) ^ 2 * sLine t x := by
  have key : ∀ {y : ℝ}, 0 ≤ y → y < t →
      |KiL t y x| ≤ 4 * t / π / Real.cos (π / (2*t) * y) ^ 2 * sLine t x := by
    intro y h0 hy
    have hs0 : 0 ≤ Real.sin (π / (2*t) * y) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      calc π / (2*t) * y ≤ π / (2*t) * t := by gcongr
        _ = π / 2 := by field_simp
        _ ≤ π := by linarith [Real.pi_pos]
    have hs := sLine_pos ht x
    obtain ⟨h1, h2⟩ := KiL_bounds ht h0 hy x
    rw [abs_of_nonneg (le_trans (by positivity) h1)]
    refine h2.trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
  rcases le_total 0 y with h | h
  · exact key h (by rwa [abs_of_nonneg h] at hy)
  · have h1 := key (y := -y) (by linarith) (by rwa [abs_of_nonpos h] at hy)
    rwa [KiL_odd, abs_neg, mul_neg, Real.cos_neg] at h1

/-! ### The circle -/

/-- The integral of κ over [0, y] on the circle. -/
def KiC (t y : ℝ) : Circ → ℝ := periodize (KiL t y)

theorem continuous_KiC (ht : 0 < t) (hy : |y| < t) : Continuous (KiC t y) :=
  continuous_periodize ht (continuous_KiL ht hy) (KiL_abs_le ht hy)

theorem KiC_even (t y : ℝ) (u : Circ) : KiC t y (-u) = KiC t y u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change periodize (KiL t y) ((-x : ℝ) : Circ) = periodize (KiL t y) (x : Circ)
    rw [periodize_coe, periodize_coe, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← KiL_even]
    congr 1
    simp only [Equiv.neg_apply, Int.cast_neg]
    ring

theorem KiC_zero (t : ℝ) (u : Circ) : KiC t 0 u = 0 := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change periodize (KiL t 0) (x : Circ) = 0
    rw [periodize_coe]
    simp only [KiL_zero, tsum_zero]

theorem KiC_ge (ht : 0 < t) (h0 : 0 ≤ y) (hy : y < t) (u : Circ) :
    4 * t / π * Real.sin (π / (2*t) * y) * sCirc t u ≤ KiC t y u := by
  have hy' : |y| < t := by rwa [abs_of_nonneg h0]
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change _ * sCirc t (x : Circ) ≤ periodize (KiL t y) (x : Circ)
    rw [periodize_coe, sCirc_coe, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n => (KiL_bounds ht h0 hy _).1)
      ((summable_sLine ht x).mul_left _) (summable_periodize ht (KiL_abs_le ht hy') x)

theorem KiC_abs_le (ht : 0 < t) (hy : |y| < t) (u : Circ) :
    |KiC t y u| ≤ 4 * t / π / Real.cos (π / (2*t) * y) ^ 2 * sCirc t u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change |periodize (KiL t y) (x : Circ)| ≤ _ * sCirc t (x : Circ)
    rw [periodize_coe, sCirc_coe, ← tsum_mul_left]
    exact tsum_of_norm_bounded (f := fun n : ℤ => KiL t y (x + n * (2 * π)))
      ((summable_sLine ht x).mul_left _).hasSum fun n => KiL_abs_le ht hy _

theorem cos_anti (ht : 0 < t) {y₀ : ℝ} (h : |y| ≤ y₀) (h0 : y₀ < t) :
    Real.cos (π / (2*t) * y₀) ≤ Real.cos (π / (2*t) * y) := by
  have h2 : 0 ≤ y₀ := (abs_nonneg y).trans h
  rw [← Real.cos_abs (π / (2*t) * y), abs_mul, abs_of_pos (show 0 < π / (2*t) by positivity)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
  calc π / (2*t) * y₀ ≤ π / (2*t) * t := by gcongr
    _ = π / 2 := by field_simp
    _ ≤ π := by linarith [Real.pi_pos]

/-- A bound for κ that is uniform on compact sets of heights. -/
theorem kL_le_unif (ht : 0 < t) {y₀ : ℝ} (h0 : y₀ < t) (h : |y| ≤ y₀) (x : ℝ) :
    kL t y x ≤ 2 / Real.cos (π / (2*t) * y₀) * sLine t x := by
  have h2 : 0 ≤ y₀ := (abs_nonneg y).trans h
  have hc := cos_pos_of_lt (y := y₀) ht (by rwa [abs_of_nonneg h2])
  refine (kL_le ht (h.trans_lt h0) x).trans ?_
  have := cos_anti ht h h0
  have hs := sLine_pos ht x
  gcongr

theorem kC_le_unif (ht : 0 < t) {y₀ : ℝ} (h0 : y₀ < t) (h : |y| ≤ y₀) (u : Circ) :
    kC t y u ≤ 2 / Real.cos (π / (2*t) * y₀) * sCirc t u := by
  have h2 : 0 ≤ y₀ := (abs_nonneg y).trans h
  have hc := cos_pos_of_lt (y := y₀) ht (by rwa [abs_of_nonneg h2])
  refine (kC_le ht (h.trans_lt h0) u).trans ?_
  have := cos_anti ht h h0
  have hs := sCirc_pos ht u
  gcongr

theorem KiC_coe (t y x : ℝ) : KiC t y (x : Circ) = ∑' n : ℤ, KiL t y (x + n * (2 * π)) := rfl
theorem kC_coe (t y x : ℝ) : kC t y (x : Circ) = ∑' n : ℤ, kL t y (x + n * (2 * π)) := rfl

theorem hasDerivAt_periodize (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    HasDerivAt (fun y => ∑' n : ℤ, KiL t y (x + n * (2 * π)))
      (∑' n : ℤ, kL t y (x + n * (2 * π))) y := by
  obtain ⟨y₀, h1, h2⟩ := exists_between hy
  have h0 : 0 < y₀ := (abs_nonneg y).trans_lt h1
  have hb : ∀ z ∈ ball (0:ℝ) y₀, |z| < y₀ := fun z hz => by
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hz
  refine hasDerivAt_tsum_of_isPreconnected (t := ball (0:ℝ) y₀) (y₀ := 0)
    (g := fun (n : ℤ) (y : ℝ) => KiL t y (x + n * (2 * π)))
    (g' := fun (n : ℤ) (y : ℝ) => kL t y (x + n * (2 * π)))
    (u := fun n : ℤ => 2 / Real.cos (π / (2*t) * y₀) * sLine t (x + n * (2 * π)))
    ((summable_sLine ht x).mul_left _) isOpen_ball (convex_ball _ _).isPreconnected
    (fun n z hz => hasDerivAt_KiL ht ((hb z hz).trans h2) _) (fun n z hz => ?_)
    (mem_ball_self h0) ?_ ?_
  · rw [Real.norm_of_nonneg (kL_pos ht ((hb z hz).trans h2) _).le]
    exact kL_le_unif ht h2 (hb z hz).le _
  · simp only [KiL_zero]; exact summable_zero
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact h1

theorem hasDerivAt_KiC (ht : 0 < t) (hy : |y| < t) (u : Circ) :
    HasDerivAt (fun y => KiC t y u) (kC t y u) y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  have h := hasDerivAt_periodize ht hy x
  have e : (fun y => ∑' n : ℤ, KiL t y (x + n * (2 * π))) = fun y => KiC t y (x : Circ) :=
    funext fun y => (KiC_coe t y x).symm
  rw [e, ← kC_coe] at h
  exact h

#print axioms KiL_bounds
#print axioms hasDerivAt_KiC
end XXZ.AnnalsGibbs.TBA
end
