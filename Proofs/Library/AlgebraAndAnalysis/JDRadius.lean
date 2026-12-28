import XXZ.Paper93BJDiff

/-!
# Choice of radii in the last contraction of Appendix A

Put L = n log(2n). For k ≤ n, the derivative bound costs at most
exp(10L). The additional factors 4 and 16 cost exp(2L) and exp(4L).
Thus the input radius exp(-(a+b+12)L) works with a common output
radius exp(-(a+2b+16)L).
-/

noncomputable section
open Real
namespace XXZ.Paper93B.Centre

private theorem radius_factors {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (L : ℝ) (hL : (2:ℝ) * n ≤ exp L) :
    (2 * ((k:ℝ) + 1)) ^ 5 ≤ exp (10 * L) ∧
      4 ≤ exp (2 * L) ∧ 16 ≤ exp (4 * L) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h₂ : 2 ≤ exp L := by linarith
  have h₄ : 4 ≤ exp (2 * L) := by
    rw [two_mul, exp_add]
    exact (show (4:ℝ) = 2 * 2 by norm_num).trans_le
      (mul_le_mul h₂ h₂ (by norm_num) (exp_pos _).le)
  refine ⟨?_, h₄, ?_⟩
  · have he : 2 * ((k:ℝ) + 1) ≤ exp (2 * L) := by
      rw [two_mul L, exp_add]
      exact (show 2 * ((k:ℝ) + 1) ≤ 2 * (2 * n) by linarith).trans
        (mul_le_mul h₂ hL (by positivity) (exp_pos _).le)
    apply (pow_le_pow_left₀ (by positivity) he 5).trans_eq
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [show 4 * L = 2 * L + 2 * L by ring, exp_add]
    exact (show (16:ℝ) = 4 * 4 by norm_num).trans_le
      (mul_le_mul h₄ h₄ (by norm_num) (exp_pos _).le)

/-- A single exponent works simultaneously for all n ≥ 1 and 0 ≤ k ≤ n. -/
theorem auxiliary_radius {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → k ≤ n → ∃ r : ℝ,
      0 < r ∧ r / 4 ≤ exp (-a * n * log (2 * n)) ∧
      (2 * ((k:ℝ) + 1)) ^ 5 * r ≤ 1 / (4 * exp (b * n * log (2 * n))) ∧
      exp (-C * n * log (2 * n)) ≤ r / (16 * exp (b * n * log (2 * n))) := by
  refine ⟨a + 2 * b + 16, by positivity, ?_⟩
  intro n k hn hk
  let L := (n:ℝ) * log (2 * n)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ log (2 * n) := log_nonneg (by linarith)
  have hL : 0 ≤ L := mul_nonneg (by positivity) hlog
  have ht : (2:ℝ) * n ≤ exp L := by
    apply (log_le_iff_le_exp (by positivity)).mp
    exact le_mul_of_one_le_left hlog hn'
  obtain ⟨hk', h₄, h₁₆⟩ := radius_factors hn hk L ht
  refine ⟨exp (-(a + b + 12) * L), exp_pos _, ?_, ?_, ?_⟩
  · apply (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 4)).trans
    rw [exp_le_exp, mul_assoc (-a)]
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  · apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul
      (mul_le_mul_of_nonneg_right hk' (exp_pos _).le)
      (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le)
      (by positivity) (by positivity)).trans
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_one_iff, mul_assoc b]
    change 10 * L + -(a + b + 12) * L + (2 * L + b * L) ≤ 0
    linarith only [mul_nonneg ha hL]
  · apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₁₆ (exp_pos _).le) (exp_pos _).le).trans_eq
    rw [← exp_add, ← exp_add]
    congr 1
    unfold L
    ring

end XXZ.Paper93B.Centre
end
