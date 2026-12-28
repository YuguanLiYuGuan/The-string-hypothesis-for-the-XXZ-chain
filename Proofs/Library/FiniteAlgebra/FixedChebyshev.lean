import XXZ.PhaseThreeFixed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! Chebyshev estimate (7), step61_fixed.md §4. All spectral parameters
in this file have already been divided by 0.498 n. The input from (3)
is the equality of scalar moments through degree m. -/

noncomputable section
open Real Finset Polynomial Polynomial.Chebyshev
namespace XXZ.Step61.Fixed

def m (n : ℕ) : ℕ := ⌊η ^ 2 * (n : ℝ) ^ 2⌋₊
def cheb (n : ℕ) (x : ℝ) : ℝ := (T ℝ (m n : ℤ)).eval x

private theorem abs_cheb (n : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |cheb n x| = cosh (m n * arcosh |x|) := by
  have he : |cheb n x| = |cheb n (|x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      simp [cheb, T_eval_neg, abs_mul]
  rw [he, show cheb n |x| = cosh (m n * arcosh |x|) by
    unfold cheb
    conv_lhs => rw [← cosh_arcosh hx, T_real_cosh, Int.cast_natCast]]
  exact abs_of_pos (cosh_pos _)

private theorem arcosh_le {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 7) : arcosh x ≤ 13 := by
  have h : √(x ^ 2 - 1) ≤ 7 := by rw [sqrt_le_iff]; constructor <;> nlinarith
  unfold Real.arcosh
  exact (log_le_sub_one_of_pos (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])).trans (by linarith)

theorem cheb_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 3 / 0.498) :
    |cheb n x| ≤ exp ((n : ℝ) ^ 2) := by
  rcases le_total |x| 1 with h | h
  · exact (abs_eval_T_real_le_one _ h).trans (one_le_exp_iff.mpr (sq_nonneg _))
  rw [abs_cheb n h, Real.cosh_eq]
  have h₁ : 0 ≤ (m n : ℝ) * arcosh |x| := mul_nonneg (Nat.cast_nonneg _) (arcosh_nonneg h)
  have h₂ : (m n : ℝ) * arcosh |x| ≤ (n : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (arcosh_le h (by linarith)) (Nat.cast_nonneg _)).trans ?_
    have hf : (m n : ℝ) ≤ η ^ 2 * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
    unfold η at hf
    linarith [sq_nonneg (n : ℝ)]
  linarith [Real.exp_le_exp.mpr h₂,
    Real.exp_le_exp.mpr (show -((m n : ℝ) * arcosh |x|) ≤ (n : ℝ) ^ 2 by linarith)]

theorem cheb_ge (n : ℕ) {x : ℝ} (hx : 499 / 498 ≤ |x|) :
    exp (γ * n ^ 2 - 2) ≤ |cheb n x| := by
  have hx' : 1 ≤ |x| := by linarith
  have ha : arcosh (499 / 498) ≤ 1 := by
    have hs : √(((499 : ℝ) / 498) ^ 2 - 1) ≤ 1 / 2 := by rw [sqrt_le_iff]; norm_num
    unfold Real.arcosh
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h₁ : γ * n ^ 2 - 1 ≤ m n * arcosh |x| := by
    have hf : η ^ 2 * (n : ℝ) ^ 2 - 1 ≤ (m n : ℝ) := (Nat.sub_one_lt_floor _).le
    have hl := mul_le_mul_of_nonneg_right hf (arcosh_nonneg (by norm_num : (1 : ℝ) ≤ 499 / 498))
    have hu := mul_le_mul_of_nonneg_left
      ((Real.arcosh_le_arcosh (by norm_num) (by linarith)).mpr hx) (Nat.cast_nonneg (α := ℝ) (m n))
    unfold γ
    linarith
  have h₂ := mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (exp_pos (γ * n ^ 2 - 2)).le
  rw [← Real.exp_add] at h₂
  rw [abs_cheb n hx', Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show 1 + (γ * n ^ 2 - 2) ≤ m n * arcosh |x| by linarith),
    exp_pos (-((m n : ℝ) * arcosh |x|))]

variable {ι : Type} [Fintype ι]

theorem cheb_moments (n : ℕ) (x c : ℝ) (y a p : ι → ℝ)
    (h : ∀ j : ℕ, j ≤ m n → x ^ j * c = ∑ i, y i ^ j * a i * p i) :
    cheb n x * c = ∑ i, cheb n (y i) * a i * p i := by
  simp only [cheb, eval_eq_sum_range, natDegree_T, Int.natAbs_natCast, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc, h j (mem_range_succ_iff.mp hj), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Squared norm of the vector after applying the polynomial. The two
bounds on the coefficients come from (6), with d_b and r each at most 4^n. -/
theorem cheb_sum_le (n : ℕ) (y a : ι → ℝ) (hy : ∀ i, |y i| ≤ 3 / 0.498)
    (ha : ∑ i, a i ^ 2 ≤ 4 ^ n)
    (hbad : ∑ i ∈ univ.filter (fun i => 1 < |y i|), a i ^ 2 ≤ 4 ^ n * exp (-((n : ℝ) ^ 2)) ^ 2) :
    ∑ i, (cheb n (y i) * a i) ^ 2 ≤ 2 * 4 ^ n := by
  let e := exp ((n : ℝ) ^ 2)
  have h : ∀ i, (cheb n (y i) * a i) ^ 2 ≤
      a i ^ 2 + e ^ 2 * (if 1 < |y i| then a i ^ 2 else 0) := by
    intro i
    rw [mul_pow]
    by_cases hi : 1 < |y i|
    · rw [ite_eq_left hi]
      refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))
      exact sq_le_sq' (abs_le.mp (cheb_le n (hy i))).1 (abs_le.mp (cheb_le n (hy i))).2
    · rw [ite_eq_right hi, mul_zero, add_zero]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      have hi' : |cheb n (y i)| ≤ 1 := abs_eval_T_real_le_one _ (le_of_not_gt hi)
      simpa using pow_le_pow_left₀ (abs_nonneg _) hi' 2
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hbad (sq_nonneg e))).trans ?_
  have he : e * exp (-((n : ℝ) ^ 2)) = 1 := by unfold e; rw [← Real.exp_add]; simp
  rw [show e ^ 2 * (4 ^ n * exp (-((n : ℝ) ^ 2)) ^ 2) =
    4 ^ n * (e * exp (-((n : ℝ) ^ 2))) ^ 2 by ring, he]
  exact le_of_eq (by ring)

private theorem norm_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * 4 ^ n ≤ exp (2 * n) ^ 2 := by
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by positivity),
    log_mul (by norm_num) (by positivity), log_pow, log_four_eq, Nat.cast_ofNat]
  have hl : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n),
    show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-- Equation (7) with an explicit linear error. Here `x` and `y` are the
scaled full and compressed eigenvalues. The scalar `c` is the overlap of
the full eigenvector with the input. The coordinates of that input and of
the restricted eigenvector in the compressed eigenbasis are `a` and `p`. -/
theorem overlap_le {n : ℕ} (hn : 1 ≤ n) (x c : ℝ) (y a p : ι → ℝ)
    (hx : 499 / 498 ≤ |x|) (hy : ∀ i, |y i| ≤ 3 / 0.498)
    (ha : ∑ i, a i ^ 2 ≤ 4 ^ n)
    (hbad : ∑ i ∈ univ.filter (fun i => 1 < |y i|), a i ^ 2 ≤ 4 ^ n * exp (-((n : ℝ) ^ 2)) ^ 2)
    (hp : ∑ i, p i ^ 2 ≤ 1)
    (hmom : ∀ j : ℕ, j ≤ m n → x ^ j * c = ∑ i, y i ^ j * a i * p i) :
    |c| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  have ht : |cheb n x * c| ≤ exp (2 * n) := by
    rw [cheb_moments n x c y a p hmom]
    refine abs_le_of_sq_le_sq ?_ (exp_pos _).le
    refine (sum_mul_sq_le_sq_mul_sq univ (fun i => cheb n (y i) * a i) p).trans ?_
    exact (mul_le_of_le_one_right (by positivity) hp).trans
      ((cheb_sum_le n y a hy ha hbad).trans (norm_sq_le hn))
  rw [abs_mul] at ht
  apply le_of_mul_le_mul_left _ (exp_pos (γ * n ^ 2 - 2))
  refine ((mul_le_mul_of_nonneg_right (cheb_ge n hx) (abs_nonneg c)).trans ht).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

end XXZ.Step61.Fixed
