import ProofRootDistance

/-!
## Distance to the half-integers

Appendix A, `appendices/fus_roots.tex`, lines 97–104. The square of the
normalized modulus separates the real and imaginary coordinates. The
estimates below use `Real.sin_sq_le_sq` and `Real.add_one_le_exp` from
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
(Apache-2.0).
-/

set_option autoImplicit false
noncomputable section
namespace XXZ.PhaseDistance
open Real Metric
open Paper117B.PhaseZero Step70.Angles.Phase

variable {σ n : ℝ}

/-- The two terms in the square of the normalized modulus are bounded
by the squares of the vertical and horizontal distances times `(2πn)²`. -/
private theorem phase_distance_upper (hs : σ = 1 ∨ σ = -1) (hn : 0 < n) (z : ℂ) :
    ‖1 + exponential σ n id z‖ / max 1 ‖exponential σ n id z‖ ≤
      2 * π * (n * infDist z (Complex.ofReal '' levels n)) := by
  have hρ : radial n z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hy : 1 - radial n z ≤ 2 * π * n * |z.im| := by
    unfold radial
    linarith only [Real.add_one_le_exp (-(2 * π * n * |z.im|))]
  have hys := pow_le_pow_left₀ (sub_nonneg.mpr hρ) hy 2
  rw [mul_pow, sq_abs] at hys
  have hxs : 4 * radial n z * Real.sin (π * n * infDist z.re (levels n)) ^ 2 ≤
      4 * (π * n * infDist z.re (levels n)) ^ 2 :=
    mul_le_mul (mul_le_of_le_one_right (by norm_num) hρ) Real.sin_sq_le_sq
      (sq_nonneg _) (by norm_num)
  have hd : 0 ≤ infDist z (Complex.ofReal '' levels n) := infDist_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [phase_square hs hn, ← mul_assoc, mul_pow (2 * π * n), level_coordinates hn]
  exact (add_le_add hys hxs).trans_eq (by ring)

/-- For either sign and every positive scale `n`, the normalized modulus
is comparable to the distance to `(ℤ + 1/2)/n` multiplied by `n` and
truncated at one. Both estimates hold also on the zero set. -/
theorem phase_distance_bounds (hs : σ = 1 ∨ σ = -1) (hn : 0 < n) (z : ℂ) :
    1 / 2 * min 1 (n * infDist z (Complex.ofReal '' levels n)) ≤
      ‖1 + exponential σ n id z‖ / max 1 ‖exponential σ n id z‖ ∧
    ‖1 + exponential σ n id z‖ / max 1 ‖exponential σ n id z‖ ≤
      2 * π * min 1 (n * infDist z (Complex.ofReal '' levels n)) := by
  have hden : 0 < max 1 ‖exponential σ n id z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · rcases le_total (radial n z) (1 / 2) with hρ | hρ
    · have hr : 1 / 2 ≤ 1 - radial n z := by linarith
      refine le_trans (mul_le_of_le_one_right (by norm_num) (min_le_left _ _)) (hr.trans ?_)
      apply le_of_sq_le_sq _ (div_nonneg (norm_nonneg _) hden.le)
      rw [phase_square hs hn]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _))
    · have hd := mul_nonneg hn.le (infDist_nonneg (x := z) (s := Complex.ofReal '' levels n))
      refine le_trans ?_ (phase_linear (p := id) (w := z) hs hn hρ)
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 1/2)).trans
        (mul_le_of_le_one_left hd (by norm_num))
  · rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * π), mul_one]
    refine le_min ?_ (phase_distance_upper hs hn z)
    refine le_trans ?_ (show (2 : ℝ) ≤ 2 * π by linarith [Real.pi_gt_three])
    rw [div_le_iff₀ hden, two_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- Uniform two-sided bounds for the quotient in Appendix A, with the
distance in the complex plane to the real half-integers. -/
theorem half_integer_distance_bounds (z : ℂ) :
    1 / 2 * min 1 (infDist z (Set.range fun k : ℤ => (k : ℂ) + 1 / 2)) ≤
      ‖1 + Complex.exp (2 * π * Complex.I * z)‖ / max 1 ‖Complex.exp (2 * π * Complex.I * z)‖ ∧
    ‖1 + Complex.exp (2 * π * Complex.I * z)‖ / max 1 ‖Complex.exp (2 * π * Complex.I * z)‖ ≤
      2 * π * min 1 (infDist z (Set.range fun k : ℤ => (k : ℂ) + 1 / 2)) := by
  have hlevels : Complex.ofReal '' levels 1 = Set.range (fun k : ℤ => (k : ℂ) + 1 / 2) := by
    ext w
    constructor
    · rintro ⟨x, ⟨k, hk⟩, rfl⟩
      change 1 * x = (k : ℝ) + 1 / 2 at hk
      rw [one_mul] at hk
      exact ⟨k, by rw [hk]; push_cast; rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℝ) + 1 / 2, ⟨k, one_mul _⟩, by push_cast; rfl⟩
  simpa only [hlevels, exponential, Complex.ofReal_one, one_mul, id_eq,
    mul_comm z (2 * π * Complex.I)] using
      phase_distance_bounds (σ := 1) (n := 1) (Or.inl rfl) zero_lt_one z

#print axioms phase_distance_bounds
#print axioms half_integer_distance_bounds

end XXZ.PhaseDistance
