import XXZ.PhaseThreeWedgeRows

/-! Step 61, fixed angle, §5. The number of small factors in each
permutation is at least the number of high-energy eigenvectors minus the
number of ordinary rows. We use Step 37's Leibniz estimate with exponents
0 and 1. -/

noncomputable section
open Matrix Finset Real
namespace XXZ.Step61.Fixed
open Step37

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem dim_le_exp (hd : Fintype.card ι ≤ 4 ^ n) :
    (Fintype.card ι : ℝ) ≤ exp (2 * n) := by
  refine (show (Fintype.card ι : ℝ) ≤ 4 ^ n by exact_mod_cast hd).trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity), log_pow, log_four_eq, mul_comm (2 : ℝ) (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (Nat.cast_nonneg _)

private theorem factorial_le_exp (hd : Fintype.card ι ≤ 4 ^ n) :
    ((Fintype.card ι).factorial : ℝ) ≤ exp (Fintype.card ι * (2 * n : ℝ)) := by
  rw [exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (dim_le_exp hd) (Fintype.card ι))
  exact_mod_cast Nat.factorial_le_pow (Fintype.card ι)

variable [DecidableEq ι]

/-- A rectangular set of small entries, with G the good rows and H the
high-energy columns. -/
theorem determinant_le (N : Matrix ι ι ℝ) (G H : Finset ι)
    (hd : Fintype.card ι ≤ 4 ^ n) (h₀ : ∀ i j, |N i j| ≤ exp (4 * n))
    (h₁ : ∀ i ∈ G, ∀ j ∈ H, |N i j| ≤ exp (-γ * n ^ 2 + 4 * n)) :
    |N.det| ≤ exp (6 * n * (Fintype.card ι : ℝ) -
      γ * n ^ 2 * ((H.card : ℝ) - (Gᶜ.card : ℝ))) := by
  let δ := exp (-γ * n ^ 2)
  let a (i : ι) : ℕ := if i ∈ Gᶜ then 1 else 0
  let e (j : ι) : ℕ := if j ∈ H then 1 else 0
  have hδ : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr γ_pos.le) (sq_nonneg _))
  have hN (i j : ι) : |N i j| ≤ δ ^ (e j - a i) * exp (4 * n) := by
    by_cases hi : i ∈ G
    · by_cases hj : j ∈ H
      · simpa [a, e, hi, hj, δ, exp_add] using h₁ i hi j hj
      · simpa [a, e, hi, hj] using h₀ i j
    · by_cases hj : j ∈ H <;> simpa [a, e, hi, hj] using h₀ i j
  have hcount (S : Finset ι) : (∑ i, if i ∈ S then 1 else 0) = S.card := by simp
  have he : ∑ j, e j = H.card := hcount H
  have ha : ∑ i, a i = Gᶜ.card := hcount Gᶜ
  have h := deg_abs_det_le N δ (exp_pos _).le hδ e a (fun _ => exp (4 * n))
    (fun _ => (exp_pos _).le) hN
  rw [he, ha, prod_const, card_univ] at h
  refine h.trans ?_
  unfold δ
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factorial_le_exp hd) (by positivity)) (by positivity)) ?_
  rw [← exp_nat_mul (4 * n), ← exp_nat_mul (-γ * n ^ 2), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hc : (H.card : ℝ) - Gᶜ.card ≤ (↑(H.card - Gᶜ.card) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show H.card ≤ (H.card - Gᶜ.card) + Gᶜ.card by omega)
  linarith [mul_le_mul_of_nonneg_left hc (mul_nonneg γ_pos.le (sq_nonneg (n : ℝ)))]

/-- At fixed size, the trace Gram identity and integer minors turn the
determinant estimate into a lower bound on the value of P at 1. -/
theorem log_lower {A : ι → Matrix ι ι ℝ} (ha : IntegralMinors A)
    (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (β : ι → ι → ℝ)
    (hA : ∀ j, A j = U * diagonal (β j) * Uᵀ)
    {P c : ℝ} (hP : 0 < P) (hc : 0 < c) (hg : traceGram A = c * P)
    (G H : Finset ι) (hd : Fintype.card ι ≤ 4 ^ n)
    (z : ι → ι → ℤ) (hz : ∀ i, (Uᵀ *ᵥ realVector (z i)) i ≠ 0)
    (hz₀ : ∀ i s, |realVector (z i) s| ≤ 1)
    (hz₁ : ∀ i ∈ G, ∀ j ∈ H,
      |(Uᵀ *ᵥ realVector (z i)) j| ≤ exp (-γ * n ^ 2 + 4 * n)) :
    2 * γ * n ^ 2 * ((H.card : ℝ) - Gᶜ.card) - 12 * n * (Fintype.card ι : ℝ) - log c ≤ log P := by
  have hentry (s j : ι) : |U s j| ≤ 1 := by
    have h : ∑ t, (U t j) ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
        congrArg (fun M : Matrix ι ι ℝ => M j j) hU
    apply abs_le_of_sq_le_sq _ zero_le_one
    rw [one_pow, ← h]
    exact single_le_sum (f := fun t => (U t j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s)
  obtain ⟨f, hf⟩ := exists_word_rows U hU z hz
  let N := observation U f z
  have hN (i j : ι) : |N i j| ≤ |(Uᵀ *ᵥ realVector (z i)) j| := by
    rw [show N i j = U (f i) j * (Uᵀ *ᵥ realVector (z i)) j by rfl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hentry _ _)
  have h₀ (i j : ι) : |N i j| ≤ exp (4 * n) := by
    refine (hN i j).trans ?_
    calc
      _ ≤ ∑ t, |U t j * realVector (z i) t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (1 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hentry _ _)).trans (hz₀ _ _)
      _ ≤ exp (4 * n) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact (dim_le_exp hd).trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  let b := 6 * n * (Fintype.card ι : ℝ) - γ * n ^ 2 * ((H.card : ℝ) - Gᶜ.card)
  have hdet : |N.det| ≤ exp b := determinant_le N G H hd h₀
    (fun i hi j hj => (hN i j).trans (hz₁ i hi j hj))
  have hg' : 0 < traceGram A := hg.symm ▸ mul_pos hc hP
  have lower := integer_lower ha U hU β hA f z hf hg'
  have hint : 1 ≤ exp b ^ 2 * (c * P) := by
    rw [← hg]
    exact lower.trans (mul_le_mul_of_nonneg_right
      (sq_le_sq' (abs_le.mp hdet).1 (abs_le.mp hdet).2) hg'.le)
  have hlog := Real.log_le_log zero_lt_one hint
  rw [log_one, log_mul (by positivity) (by positivity), log_pow, log_exp,
    log_mul hc.ne' hP.ne', Nat.cast_ofNat] at hlog
  unfold b at hlog
  linarith

end XXZ.Step61.Fixed
