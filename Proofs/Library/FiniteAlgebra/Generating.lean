import XXZ.PhaseThreeLimitAverage
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Step 61, count §7 (16) and arithmetic §2. Both sides of (16)
are entire functions of θ. The real identity gives the complex one,
including the substitution θ = i w used in the generating function. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.PhaseThreeCount

variable {n s : ℕ} {t : ℕ → ℕ}

theorem Rows.average_complex (hs : 0 < s) (h : Rows n s t) (θ : ℂ) :
    (s : ℂ) * (∑ k ∈ range (n/s+1), (t k : ℂ) * (2 + 2*Complex.cos θ)^k) =
      ∑ j ∈ range s, (2 + 2*Complex.cos ((θ + j * (2*π:ℂ)) / s))^n := by
  let f (z : ℂ) := (s : ℂ) * (∑ k ∈ range (n/s+1), (t k : ℂ) * (2 + 2*Complex.cos z)^k)
  let g (z : ℂ) := ∑ j ∈ range s, (2 + 2*Complex.cos ((z + j * (2*π:ℂ)) / s))^n
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro z _
    unfold f
    fun_prop
  have hg : AnalyticOnNhd ℂ g Set.univ := by
    intro z _
    unfold g
    simp only [div_eq_mul_inv]
    fun_prop
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    exact eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx)
  apply congrFun (AnalyticOnNhd.eq_of_frequently_eq hf hg (ht.frequently ?_)) θ
  refine (Eventually.of_forall fun x : ℝ => ?_).frequently
  have e := congrArg Complex.ofReal (h.average hs x)
  unfold f g
  simpa [angle] using e

def generating (n s : ℕ) (t : ℕ → ℕ) (u : ℝ) :=
  ∑ k ∈ range (n/s+1), (t k : ℝ) * u^k

def wave (s j : ℕ) (w : ℝ) : ℂ :=
  2 + 2*Complex.cos ((angle s 0 j : ℂ) + (↑(w/s) : ℂ)*Complex.I)

theorem Rows.hyperbolic (hs : 0 < s) (h : Rows n s t) (w : ℝ) :
    (↑(s * generating n s t (2 + 2*cosh w)) : ℂ) =
      ∑ j ∈ range s, wave s j w ^ n := by
  have e (j : ℕ) : (↑w * Complex.I + j * (2*π:ℂ)) / s =
      (angle s 0 j : ℂ) + (↑(w/s) : ℂ)*Complex.I := by
    unfold angle
    push_cast
    ring
  have a := h.average_complex hs (w * Complex.I)
  simp_rw [e, Complex.cos_mul_I] at a
  simpa [generating,wave] using a

theorem norm_wave (s j : ℕ) (w : ℝ) :
    ‖wave s j w‖ = 2*cos (angle s 0 j) + 2*cosh (w/s) := by
  have h : 0 ≤ 2*cos (angle s 0 j) + 2*cosh (w/s) := by
    linarith [neg_one_le_cos (angle s 0 j), Real.one_le_cosh (w/s)]
  rw [← sq_eq_sq₀ (norm_nonneg _) h, ← Complex.normSq_eq_norm_sq]
  simp only [wave, Complex.cos_add_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination 4 * (Real.sinh (w/s))^2 * Real.sin_sq_add_cos_sq (angle s 0 j) +
    (4 * Real.cos (angle s 0 j)^2 - 4) * Real.cosh_sq_sub_sinh_sq (w/s)

theorem Rows.hyperbolic_le (hs : 0 < s) (h : Rows n s t) (w : ℝ) :
    generating n s t (2 + 2*cosh w) ≤ (2 + 2*cosh (w/s))^n := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s by positivity)
  calc
    _ ≤ ‖(↑(s * generating n s t (2 + 2*cosh w)) : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖∑ j ∈ range s, wave s j w ^ n‖ := by rw [h.hyperbolic hs]
    _ ≤ ∑ _j ∈ range s, (2 + 2*cosh (w/s))^n := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_wave]; linarith [cos_le_one (angle s 0 j)]) _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem Rows.circular_le (hs : 0 < s) (h : Rows n s t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    generating n s t (2 + 2*cos θ) ≤ (2 + 2*cos (θ/s))^n := by
  have hs' : (0:ℝ) < s := by positivity
  apply le_of_mul_le_mul_left _ hs'
  rw [generating, h.average hs]
  conv_rhs => rw [← nsmul_eq_mul, ← card_range s, ← sum_const]
  refine sum_le_sum fun j hj => pow_le_pow_left₀ (by linarith [neg_one_le_cos (angle s θ j)]) ?_ _
  have ha : θ/s ≤ angle s θ j := by
    unfold angle
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs'.le
  have hb : θ/s ≤ 2*π-angle s θ j := by
    have hj' : (j:ℝ)+1 ≤ s := by exact_mod_cast mem_range.mp hj
    rw [le_sub_iff_add_le,angle,← add_div,div_le_iff₀ hs']
    linarith [mul_le_mul_of_nonneg_right hj' Real.pi_pos.le]
  have hc : cos (angle s θ j) ≤ cos (θ/s) := by
    by_cases hp : angle s θ j ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hp ha
    rw [← cos_two_pi_sub (angle s θ j)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hb
  rw [card_range]
  linarith

end XXZ.PhaseThreeCount
