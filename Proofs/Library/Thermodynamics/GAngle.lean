import Mathlib

/-!
Steps 69–70. Subtractive Euclidean algorithm for the function of the angle.
Here H is defined by its derivative and the value at zero (step69_angles.md §1).
The Fourier identity for the Clausen function is separate from these definitions.
-/
noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology NNReal
namespace XXZ.Step70.Angles

/-- Continuous extension of -2πx cot(πx) at zero. -/
def dH (x : ℝ) : ℝ := -2 * cos (π * x) / sinc (π * x)

def H (x : ℝ) : ℝ := ∫ t in 0..x, dH t

def D (a b : ℝ) : ℝ := H a - H b - H (a-b)

def w (u v : ℕ) : ℝ :=
  (1 / (u : ℝ) - 1 / ((u : ℝ) + v)) ^ 2 - max (1 / (u : ℝ) - 1 / v) 0 ^ 2

/-- At a tie we subtract once, after which one remainder vanishes.
Both the summand at the tie and every subsequent summand are zero. -/
def term : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, u, v, a, b =>
    if b ≤ a then w u v * D a b else w v u * D b a
  | n + 1, u, v, a, b =>
    if b ≤ a then term n (u+v) v (a-b) b else term n (v+u) u (b-a) a

def summand (n : ℕ) (x : ℝ) : ℝ := term n 1 1 (1-x) x

def G (x : ℝ) : ℝ := ∑' n, summand n x

@[simp] theorem dH_zero : dH 0 = -2 := by simp [dH]
@[simp] theorem H_zero : H 0 = 0 := by simp [H]
@[simp] theorem D_self (x : ℝ) : D x x = 0 := by simp [D]
@[simp] theorem D_zero (x : ℝ) : D x 0 = 0 := by simp [D]

theorem dH_eq {x : ℝ} (hx : 0 < x) :
    dH x = -2 * π * x * cot (π * x) := by
  rw [dH, sinc_of_ne_zero (by positivity), cot_eq_cos_div_sin, div_div_eq_mul_div]
  ring

theorem analyticAt_dH {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : AnalyticAt ℝ dH x := by
  have h : 0 < sinc (π * x) := sinc_pos (by
    rw [abs_of_nonneg (mul_nonneg pi_pos.le hx.1)]
    exact mul_lt_of_lt_one_right pi_pos hx.2)
  unfold dH
  apply AnalyticAt.div (f := fun t : ℝ => -2 * cos (π * t)) (g := fun t => sinc (π * t)) _ _ h.ne'
  · fun_prop
  · rw [sinc_eq_dslope]
    fun_prop

theorem hasDerivAt_H {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : HasDerivAt H (dH x) x := by
  have hc : ContinuousOn dH (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    exact fun t ht => (analyticAt_dH ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  have hm : Measurable dH := by unfold dH; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable)
    (hm.stronglyMeasurable.stronglyMeasurableAtFilter) (analyticAt_dH hx).continuousAt

theorem dH_lipschitz {R : ℝ} (hR : R < 1) :
    ∃ M : ℝ≥0, LipschitzOnWith M dH (Icc 0 R) := by
  have hc : ContDiffOn ℝ 1 dH (Icc 0 R) := fun _ hx =>
    (analyticAt_dH ⟨hx.1, hx.2.trans_lt hR⟩).contDiffAt.contDiffWithinAt
  exact hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

theorem term_zero (n u v : ℕ) {a : ℝ} (ha : 0 ≤ a) : term n u v a 0 = 0 := by
  induction n generalizing u v with
  | zero => simp [term, ha]
  | succ n ih => simp [term, ha, ih]

theorem term_zero_left (n u v : ℕ) {a : ℝ} (ha : 0 ≤ a) : term n u v 0 a = 0 := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, term_zero n u v le_rfl]
  cases n with
  | zero => simp [term, not_le.mpr h]
  | succ n => simp [term, not_le.mpr h, term_zero n _ _ ha]

theorem term_tie (n u v : ℕ) {a : ℝ} (ha : 0 ≤ a) : term n u v a a = 0 := by
  cases n with
  | zero => simp [term]
  | succ n => simp [term, term_zero_left n _ _ ha]

theorem term_swap (n u v : ℕ) {a b : ℝ} (ha : 0 ≤ a) :
    term n u v a b = term n v u b a := by
  rcases lt_trichotomy b a with h | h | h
  · cases n <;> simp [term, h.le, not_le.mpr h]
  · rw [h, term_tie n u v ha, term_tie n v u ha]
  · cases n <;> simp [term, h.le, not_le.mpr h]

theorem G_half : G (1 / 2) = 0 := by
  have h (n : ℕ) : summand n (1 / 2) = 0 := by
    unfold summand
    rw [show (1:ℝ)-1/2=1/2 by norm_num, term_tie _ _ _ (by norm_num)]
  simp only [G, h, tsum_zero]

theorem G_reflect {x : ℝ} (hx : x ≤ 1) : G (1-x) = G x := by
  unfold G summand
  refine tsum_congr fun n => ?_
  rw [sub_sub_cancel, term_swap n 1 1 (sub_nonneg.mpr hx)]

/-- Pairing the two possible orderings cancels the positive-part correction. -/
theorem w_pair {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    w u v + w v u = 2 / ((u : ℝ) + v)^2 := by
  have h (x : ℝ) : max x 0 ^ 2 + max (-x) 0 ^ 2 = x ^ 2 := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  unfold w
  have e := h (1/(u:ℝ)-1/v)
  rw [neg_sub] at e
  have f : (1/(u:ℝ)-1/((u:ℝ)+v))^2 + (1/(v:ℝ)-1/((v:ℝ)+u))^2 -
      (1/(u:ℝ)-1/v)^2 = 2/((u:ℝ)+v)^2 := by
    rw [add_comm (v : ℝ) _]
    field_simp
    ring
  linarith only [e, f]

theorem w_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : 0 < w u v := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have h : max (1/(u:ℝ)-1/v) 0 < 1/(u:ℝ)-1/((u:ℝ)+v) :=
    max_lt (sub_lt_sub_left (one_div_lt_one_div_of_lt hv' (by linarith)) _)
      (sub_pos.mpr (one_div_lt_one_div_of_lt hu' (by linarith)))
  exact sub_pos.mpr (pow_lt_pow_left₀ h (le_max_right _ _) (by decide : (2:ℕ) ≠ 0))

theorem w_bound {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    w u v ≤ 2 / ((u : ℝ) + v)^2 := by
  rw [← w_pair hu hv]
  exact le_add_of_nonneg_right (w_pos hv hu).le

end XXZ.Step70.Angles
