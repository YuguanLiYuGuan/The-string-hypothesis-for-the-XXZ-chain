import AnnalsGibbs.ClaudeTBAGrow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Section 5.2, the comparison of heights (10_axisroots.tex:49-67).

The first equality of (5.7) with the exact kernels a_{n-1} at the heights (n-1)t ± y, the two costs of replacing C_y by C_y/C in
π C_y a_n, which are O(e^{-nt}) on the circle and O(n⁻³) on the line, and the values of ∂_u 𝓗 for large u, which are
1/2 + O(e^{-u}) and 1/u + O(u⁻³).  The costs are proved by second differences of a_n, not by 1 - 1/C = O(k²).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

namespace Heights
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

/-- **The first equality of (5.7)** (10_axisroots.tex:49-54), with n+2 in place of n: ∂_y (I_{n+1} + G_n) =
2π C_y a_{n-1} - π (C_y/C)(a_{n-2} - H_{n-2}), where 2 C_y a_{n-1} = a((n-1)t + y) + a((n-1)t - y) and a_0 = H_0.  Premises:
H_n is bounded and measurable for n ≥ 1, and the functions I satisfy (4.14) (`Momentum`). -/
theorem hasDerivAt_I_add_G_left {H : ℕ → X → ℝ} (hH : ∀ n, BM (H (n+1))) {I : ℕ → X → ℝ → ℝ} (hI : h.Momentum H I) (n : ℕ) (x : X)
    {y : ℝ} (hy : |y| < h.t) : HasDerivAt (fun y => I (n+3) x y + h.G I (n+2) x y)
      (π * (h.A (((n+1 : ℕ) : ℝ) * h.t + y) x + h.A (((n+1 : ℕ) : ℝ) * h.t - y) x) -
        π * (if n = 0 then 0 else conv μ (h.κ y) (fun u => M.a n u - H n u) x)) y := by
  refine (h.hasDerivAt_I_add_G hH hI n x hy).congr_deriv ?_
  rw [← h.kernel_identity n hy x]
  rcases n with _ | m
  · simp only [ite_true]; ring
  · simp only [Nat.succ_ne_zero, ite_false]
    rw [conv_sub (h.κ_reg hy) (row_reg M m).bm (hH m)]; ring

/-- π C_y a_n is the derivative of half the difference of 𝓗 at the heights nt ± y (10_axisroots.tex:62-63). -/
theorem hasDerivAt_half {n : ℕ} (hn : 1 ≤ n) (x : X) {y : ℝ} (hy : |y| < h.t) :
    HasDerivAt (fun y => (h.U x (n * h.t + y) - h.U x (n * h.t - y)) / 2)
      (π * ((h.A (n * h.t + y) x + h.A (n * h.t - y) x) / 2)) y := by
  have ht := h.t_pos
  have hy' := abs_lt.1 hy
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p1 : 0 < (n:ℝ) * h.t + y := by nlinarith
  have p2 : 0 < (n:ℝ) * h.t - y := by nlinarith
  have d1 := (h.U_deriv x p1).comp_const_add ((n:ℝ) * h.t) y
  have d2 := (h.U_deriv x p2).comp_const_sub ((n:ℝ) * h.t) y
  refine ((d1.sub d2).div_const 2).congr_deriv ?_
  ring

theorem conv_abs_le {f : X → ℝ} (hf : BM f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {y : ℝ} (hy : |y| < h.t) (x : X) :
    |conv μ (h.κ y) f x| ≤ B := by
  have h1 : conv μ (h.κ y) (fun _ => B) x = B := by rw [conv_const, h.mass_κ hy, mul_one]
  have h2 : ‖∫ u, h.κ y u * f (x - u) ∂μ‖ ≤ ∫ u, h.κ y u * B ∂μ := by
    refine norm_integral_le_of_norm_le (conv_int (h.κ_reg hy) (BM.const B) x) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.κ_pos hy u)]
    exact mul_le_mul_of_nonneg_left (hB _) (h.κ_pos hy u).le
  rw [← h1]
  exact h2

/-- The cost of replacing C_y by C_y/C in C_y a_n is at most half the supremum of |a_{n+1} + a_{n-1} - 2 a_n|, because
2 C_y a_n = (C_y/C)(a_{n+1} + a_{n-1}) and the kernel of C_y/C is positive with mass one. -/
theorem replace_le (m : ℕ) {B : ℝ} (hB : ∀ x, |M.a (m+3) x + M.a (m+1) x - 2 * M.a (m+2) x| ≤ B) {y : ℝ} (hy : |y| < h.t)
    (x : X) : |(h.A (((m+2 : ℕ) : ℝ) * h.t + y) x + h.A (((m+2 : ℕ) : ℝ) * h.t - y) x) / 2 -
      conv μ (h.κ y) (M.a (m+2)) x| ≤ B / 2 := by
  have h1 := h.kernel_identity (m+1) hy x
  simp only [Nat.succ_ne_zero, ite_false] at h1
  have b1 := (row_reg M (m+2)).bm
  have b2 := (row_reg M m).bm
  have b3 := (row_reg M (m+1)).bm
  have b5 : BM fun u => 2 * M.a (m+2) u := (BM.const (2:ℝ)).mul b3
  have b4 : BM fun u => 2 * M.a (m+2) u - M.a (m+1) u := b5.sub b2
  have h2 := h.conv_abs_le (b1.sub b4) (B := B) (fun x => by
    rw [show M.a (m+2+1) x - (2 * M.a (m+2) x - M.a (m+1) x) = M.a (m+3) x + M.a (m+1) x - 2 * M.a (m+2) x by ring]
    exact hB x) hy x
  have e : conv μ (h.κ y) (fun u => 2 * M.a (m+2) u) x = 2 * conv μ (h.κ y) (M.a (m+2)) x := conv_smul _ _ 2 x
  rw [conv_sub (h.κ_reg hy) b1 b4, conv_sub (h.κ_reg hy) b5 b2, e] at h2
  rw [show ((m+2 : ℕ) : ℝ) = ((m+1+1 : ℕ) : ℝ) from rfl, ← h1]
  have e2 : (conv μ (h.κ y) (M.a (m+1+2)) x + conv μ (h.κ y) (M.a (m+1)) x) / 2 - conv μ (h.κ y) (M.a (m+2)) x =
      (conv μ (h.κ y) (M.a (m+2+1)) x - (2 * conv μ (h.κ y) (M.a (m+2)) x - conv μ (h.κ y) (M.a (m+1)) x)) / 2 := by ring
  rw [e2, abs_div, abs_two]
  exact div_le_div_of_nonneg_right h2 two_pos.le
end Heights

/-! ### Δ = 1 -/

/-- a_Y(v) = Re (1/(Y + iv))/π. -/
theorem aLine_re {Y : ℝ} (hY : 0 < Y) (v : ℝ) : aLine Y v = ((Y + v * Complex.I : ℂ)⁻¹).re / π := by
  have h1 : Complex.normSq (Y + v * Complex.I) = v^2 + Y^2 := by rw [Complex.normSq_add_mul_I]; ring
  have h2 : 0 < v^2 + Y^2 := by positivity
  rw [Complex.inv_re, h1]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero]
  unfold aLine
  field_simp

/-- |a_{n+1} + a_{n-1} - 2 a_n| ≤ 2/(π n (n²-1)), uniformly in the rapidity: the left side is Re(2/(ζ(ζ²-1)))/π, ζ = n + iv. -/
theorem aLine_second_abs {n : ℝ} (hn : 1 < n) (v : ℝ) :
    |aLine (n+1) v + aLine (n-1) v - 2 * aLine n v| ≤ 2 / (π * (n * (n^2 - 1))) := by
  have hπ := Real.pi_pos
  set ζ : ℂ := n + v * Complex.I with hζ
  have hr : ζ.re = n := by simp [hζ]
  have n0 : n ≤ ‖ζ‖ := by have := Complex.abs_re_le_norm ζ; rw [hr, abs_of_pos (by linarith)] at this; exact this
  have n1 : n - 1 ≤ ‖ζ - 1‖ := by
    have := Complex.abs_re_le_norm (ζ - 1)
    rw [Complex.sub_re, hr, Complex.one_re, abs_of_pos (by linarith)] at this; exact this
  have n2 : n + 1 ≤ ‖ζ + 1‖ := by
    have := Complex.abs_re_le_norm (ζ + 1)
    rw [Complex.add_re, hr, Complex.one_re, abs_of_pos (by linarith)] at this; exact this
  have z0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have z1 : ζ - 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have z2 : ζ + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : aLine (n+1) v + aLine (n-1) v - 2 * aLine n v = (2 / (ζ * ((ζ - 1) * (ζ + 1)))).re / π := by
    rw [aLine_re (by linarith), aLine_re (by linarith), aLine_re (by linarith)]
    have e1 : ((n+1 : ℝ) + v * Complex.I : ℂ) = ζ + 1 := by rw [hζ]; push_cast; ring
    have e2 : ((n-1 : ℝ) + v * Complex.I : ℂ) = ζ - 1 := by rw [hζ]; push_cast; ring
    have e3 : (2 / (ζ * ((ζ - 1) * (ζ + 1)))) = (ζ + 1)⁻¹ + (ζ - 1)⁻¹ - (ζ⁻¹ + ζ⁻¹) := by field_simp; ring
    rw [e1, e2, e3]
    simp only [Complex.sub_re, Complex.add_re]
    ring
  rw [e, abs_div, abs_of_pos hπ]
  have h1 : |(2 / (ζ * ((ζ - 1) * (ζ + 1)))).re| ≤ 2 / (n * (n^2 - 1)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2 : 0 < n * (n^2 - 1) := by nlinarith
    refine div_le_div_of_nonneg_left two_pos.le h2 ?_
    have h3 : n * (n^2 - 1) = n * ((n - 1) * (n + 1)) := by ring
    rw [h3]
    gcongr
  calc _ ≤ 2 / (n * (n^2 - 1)) / π := div_le_div_of_nonneg_right h1 hπ.le
    _ = _ := by rw [div_div]; ring_nf

/-- **The cost on the line is O(n⁻³)** (10_axisroots.tex:63-65): |π C_y a_n - π (C_y/C) a_n| ≤ 1/(n(n²-1)) for n ≥ 2, |y| < 1
and all real x. -/
theorem line_replace {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : |y| < 1) (x : ℝ) :
    |π * ((aLine (n+y) x + aLine (n-y) x) / 2) - π * conv volume (kL 1 y) (aLine n) x| ≤ 1 / (n * ((n:ℝ)^2 - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn' : (1:ℝ) < ((m+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
  have hπ := Real.pi_pos
  have r1 : lineModel.a (m+3) = aLine (((m+2 : ℕ) : ℝ) + 1) := by
    rw [lineHeights.A_row (m+2)]; change aLine _ = _; congr 1; change _ * (1:ℝ) = _; push_cast; ring
  have r2 : lineModel.a (m+1) = aLine (((m+2 : ℕ) : ℝ) - 1) := by
    rw [lineHeights.A_row m]; change aLine _ = _; congr 1; change _ * (1:ℝ) = _; push_cast; ring
  have r3 : lineModel.a (m+2) = aLine ((m+2 : ℕ) : ℝ) := by
    rw [lineHeights.A_row (m+1)]; change aLine _ = _; congr 1; change _ * (1:ℝ) = _; push_cast; ring
  have h1 := lineHeights.replace_le m (B := 2 / (π * (((m+2 : ℕ) : ℝ) * (((m+2 : ℕ) : ℝ)^2 - 1))))
    (fun x => by rw [r1, r2, r3]; exact aLine_second_abs hn' x) (y := y) hy x
  rw [r3] at h1
  change |(aLine (((m+2 : ℕ) : ℝ) * 1 + y) x + aLine (((m+2 : ℕ) : ℝ) * 1 - y) x) / 2 - conv volume (kL 1 y) _ x| ≤ _ at h1
  rw [mul_one] at h1
  have h2 : 0 < ((m+2 : ℕ) : ℝ) * (((m+2 : ℕ) : ℝ)^2 - 1) := by nlinarith
  rw [← mul_sub, abs_mul, abs_of_pos hπ]
  calc _ ≤ π * (2 / (π * (((m+2 : ℕ) : ℝ) * (((m+2 : ℕ) : ℝ)^2 - 1))) / 2) := mul_le_mul_of_nonneg_left h1 hπ.le
    _ = _ := by field_simp

/-- ∂_u 𝓗(x,u) = 1/u + O(u⁻³) on the line (10_axisroots.tex:66-67). -/
theorem line_slope {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (ULine x) (π * aLine u x) u ∧ |π * aLine u x - 1 / u| ≤ x^2 / u^3 := by
  refine ⟨ULine_deriv x hu, ?_⟩
  have h1 : 0 < x^2 + u^2 := by positivity
  have hπ := Real.pi_pos
  have e : π * aLine u x - 1 / u = -(x^2 / (u * (x^2 + u^2))) := by unfold aLine; field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) ?_
  nlinarith [mul_nonneg hu.le (sq_nonneg x)]

/-! ### Δ > 1 -/

/-- **The cost on the circle is O(e^{-nt})** (10_axisroots.tex:63-65): |π C_y a_n - π (C_y/C) a_n| ≤ 2e^t/(1-e^{-t}) e^{-nt} for
n ≥ 2, |y| < t and all x on the circle. -/
theorem circ_replace {Δ : ℝ} (hΔ : 1 < Δ) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : |y| < Real.arcosh Δ) (x : Circ) :
    |π * ((aCirc (n * Real.arcosh Δ + y) x + aCirc (n * Real.arcosh Δ - y) x) / 2) -
      π * conv volume (kC (Real.arcosh Δ) y) (aCirc (n * Real.arcosh Δ)) x| ≤
      2 * Real.exp (Real.arcosh Δ) / (1 - Real.exp (-Real.arcosh Δ)) * Real.exp (-(n * Real.arcosh Δ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
  set t := Real.arcosh Δ with htd
  have hπ := Real.pi_pos
  have hq : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)]
  have hq1 : Real.exp (-t) ≤ 1 := by linarith
  have hq0 := Real.exp_pos (-t)
  have a1 := fun u => aCirc_asymp ht (show 1 ≤ m + 3 by omega) u
  have a2 := fun u => aCirc_asymp ht (show 1 ≤ m + 1 by omega) u
  have a3 := fun u => aCirc_asymp ht (show 1 ≤ m + 2 by omega) u
  have p1 : Real.exp (-t) ^ (m+3) ≤ Real.exp (-t) ^ (m+1) := pow_le_pow_of_le_one hq0.le hq1 (by omega)
  have p2 : Real.exp (-t) ^ (m+2) ≤ Real.exp (-t) ^ (m+1) := pow_le_pow_of_le_one hq0.le hq1 (by omega)
  set D := π * (1 - Real.exp (-t)) with hD
  have hD0 : 0 < D := mul_pos hπ hq
  have hB : ∀ u, |(circleModel Δ hΔ).a (m+3) u + (circleModel Δ hΔ).a (m+1) u - 2 * (circleModel Δ hΔ).a (m+2) u| ≤
      4 * (Real.exp (-t) ^ (m+1) / D) := fun u => by
    change |aCirc (((m+3 : ℕ) : ℝ) * t) u + aCirc (((m+1 : ℕ) : ℝ) * t) u - 2 * aCirc (((m+2 : ℕ) : ℝ) * t) u| ≤ _
    have b1 := (a1 u).trans (div_le_div_of_nonneg_right p1 hD0.le)
    have b2 := a2 u
    have b3 := (a3 u).trans (div_le_div_of_nonneg_right p2 hD0.le)
    rw [abs_le] at b1 b2 b3 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have h1 := (circHeights Δ hΔ).replace_le m hB (y := y) hy x
  change |(aCirc (((m+2 : ℕ) : ℝ) * t + y) x + aCirc (((m+2 : ℕ) : ℝ) * t - y) x) / 2 -
    conv volume (kC t y) (aCirc (((m+2 : ℕ) : ℝ) * t)) x| ≤ _ at h1
  rw [← mul_sub, abs_mul, abs_of_pos hπ]
  refine (mul_le_mul_of_nonneg_left h1 hπ.le).trans (le_of_eq ?_)
  have e1 : Real.exp (-t) ^ (m+1) = Real.exp t * Real.exp (-(((m+2 : ℕ) : ℝ) * t)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e1, hD]
  field_simp
  ring

/-- ∂_u 𝓗(x,u) = 1/2 + O(e^{-u}) on the circle, uniformly in x (10_axisroots.tex:66-67). -/
theorem circ_slope {u : ℝ} (hu : 0 < u) (x : Circ) :
    HasDerivAt (UCirc x) (π * aCirc u x) u ∧
      |π * aCirc u x - 1 / 2| ≤ (1 + Real.exp (-u)) / (1 - Real.exp (-u))^2 * Real.exp (-u) := by
  refine ⟨UCirc_deriv x hu, ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change |π * aCirc u (x : Circ) - 1 / 2| ≤ _
  rw [aCirc_coe]
  have h1 := den_pos hu x
  have hπ := Real.pi_pos
  have hq0 := Real.exp_pos (-u)
  have hq : 0 < 1 - Real.exp (-u) := by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu)]
  have e : π * (Real.sinh u / (2 * π * (Real.cosh u - Real.cos x))) - 1 / 2 =
      (Real.cos x - Real.exp (-u)) / (2 * (Real.cosh u - Real.cos x)) := by
    rw [← Real.cosh_sub_sinh u]; field_simp; ring
  have h2 : (1 - Real.exp (-u))^2 ≤ 2 * (Real.cosh u - Real.cos x) * Real.exp (-u) := by
    have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq]
    nlinarith [Real.cos_le_one x]
  have h3 : |Real.cos x - Real.exp (-u)| ≤ 1 + Real.exp (-u) := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x]
  rw [e, abs_div, abs_of_pos (show 0 < 2 * (Real.cosh u - Real.cos x) by linarith), div_le_iff₀ (by linarith)]
  calc _ ≤ (1 + Real.exp (-u)) * 1 := by rw [mul_one]; exact h3
    _ ≤ (1 + Real.exp (-u)) * (2 * (Real.cosh u - Real.cos x) * Real.exp (-u) / (1 - Real.exp (-u))^2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rwa [le_div_iff₀ (by positivity), one_mul]
    _ = _ := by ring

/-- The same with a constant for u ≥ 1. -/
theorem circ_slope_one {u : ℝ} (hu : 1 ≤ u) (x : Circ) : |π * aCirc u x - 1 / 2| ≤ 4 * Real.exp (-u) := by
  refine (circ_slope (by linarith) x).2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h1 : Real.exp (-u) ≤ 0.368 := by
    refine (Real.exp_le_exp.2 (neg_le_neg hu)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have h0 := Real.exp_pos (-u)
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

#print axioms Heights.hasDerivAt_I_add_G_left
#print axioms line_replace
#print axioms circ_replace
#print axioms line_slope
#print axioms circ_slope_one
end XXZ.AnnalsGibbs.TBA.Axis
end
