import XXZ.PhaseThreeIntegerLoss
import XXZ.PhaseThreeFixedChebyshev
import Mathlib.Data.Matrix.Mul

/-! Step 61, fixed angle, §§3–4. The columns of U are the chosen words
written in a real orthonormal eigenbasis of the compressed Hamiltonian.
The same integer inputs work for all full eigenvectors satisfying (3).
Here x and y denote energies divided by 0.498 n. -/

noncomputable section
open Real Filter Finset Matrix
namespace XXZ.Step61.Fixed

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι]

def badRows (U : Matrix ρ ι ℝ) (y : ρ → ℝ) (j : {j // 1 < |y j|}) (i : ι) : ℝ :=
  U j.val i

theorem coefficient_sq (U : Matrix ρ ι ℝ) (hU : Uᵀ * U = 1) (v : ι → ℝ) :
    ∑ j, (coefficient U v j) ^ 2 = ∑ i, v i ^ 2 := by
  simp only [sq]
  change (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

omit [Fintype ι] in
theorem badRows_le (U : Matrix ρ ι ℝ) (hU : Uᵀ * U = 1) (y : ρ → ℝ)
    (j : {j // 1 < |y j|}) (i : ι) : |badRows U y j i| ≤ 1 := by
  have h : ∑ l, (U l i) ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      congrArg (fun M : Matrix ι ι ℝ => M i i) hU
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← h]
  exact single_le_sum (f := fun l => (U l i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j.val)

/-- The hypotheses on moments are the scalar consequences of (3). The
squared norm of the bad projection comes from the selected family. -/
theorem SmallFamily.overlap {n k : ℕ} {U : Matrix ρ ι ℝ} {y : ρ → ℝ} {e : Fin k → ι → ℤ}
    (h : SmallFamily n (badRows U y) e) (hn : 1 ≤ n)
    (hd : Fintype.card ι ≤ 4 ^ n) (hr : Fintype.card {j // 1 < |y j|} ≤ 4 ^ n)
    (hU : Uᵀ * U = 1) (hy : ∀ j, |y j| ≤ 3 / 0.498)
    (i : Fin k) (x c : ℝ) (p : ρ → ℝ) (hx : 499 / 498 ≤ |x|) (hp : ∑ j, p j ^ 2 ≤ 1)
    (hm : ∀ l : ℕ, l ≤ m n →
      x ^ l * c = ∑ j, y j ^ l * coefficient U (realVector (e i)) j * p j) :
    |c| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  refine overlap_le hn x c y (coefficient U (realVector (e i))) p hx hy ?_ ?_ hp hm
  · rw [coefficient_sq U hU]
    exact (h.norm_sq i).trans (by exact_mod_cast hd)
  · rw [Finset.sum_subtype (p := fun j => 1 < |y j|) _ (by simp)]
    exact (h.projection_sq i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (sq_nonneg _))

/-- From the block estimates after (5) to a single family with (6) and
(7), uniformly over the whole central window. The full eigenvector only
enters through the scalar moments and the norm of its restriction. -/
theorem eventually_overlap_of_blocks :
    ∀ᶠ n : ℕ in atTop, ∀ {b : ℕ} {ι ρ τ : Type} [Fintype ι] [Fintype ρ] [Fintype τ]
      [DecidableEq ι] (U : Matrix ρ ι ℝ) (y : ρ → ℝ) (R : τ → ℝ) (q : τ → ℕ),
      |(b : ℝ) - n / 4| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) →
      Fintype.card ι = b.centralBinom →
      (Fintype.card τ : ℝ) ≤ outside n ^ 2 →
      (∀ i, (q i : ℝ) ≤ B n + η * n) →
      (∀ i, R i ≤ blockBound n (q i)) →
      (Fintype.card {j // 1 < |y j|} : ℝ) ≤ ∑ i, R i →
      Uᵀ * U = 1 → (∀ j, |y j| ≤ 3 / 0.498) →
      ∃ (k : ℕ) (e : Fin k → ι → ℤ),
        (1 - relativeLoss n) * b.centralBinom ≤ (k : ℝ) ∧ SmallFamily n (badRows U y) e ∧
        ∀ (i : Fin k) (x c : ℝ) (p : ρ → ℝ), 499 / 498 ≤ |x| → ∑ j, p j ^ 2 ≤ 1 →
          (∀ l : ℕ, l ≤ m n →
            x ^ l * c = ∑ j, y j ^ l * coefficient U (realVector (e i)) j * p j) →
          |c| ≤ exp (-γ * n ^ 2 + 4 * n) := by
  filter_upwards [eventually_ge_atTop 1, eventually_B_le, eventually_rank_le,
    eventually_smallFamily_of_blocks] with n hn hB hrank hfamily
  intro b ι ρ τ _ _ _ _ U y R q hb hd ht hq hR hr hU hy
  obtain ⟨k, e, hk, he⟩ :=
    hfamily (badRows U y) R q hb hd ht hq hR hr (badRows_le U hU y)
  have hb' : b ≤ n := by
    have hc : (n : ℝ) / 4 + (n : ℝ) ^ ((2 : ℝ) / 3) ≤ B n := Nat.le_ceil _
    exact Nat.cast_le.mp (show (b : ℝ) ≤ n by
      linarith [(abs_le.mp hb).2, Nat.cast_nonneg (α := ℝ) n])
  have hd' : Fintype.card ι ≤ 4 ^ n := by
    rw [hd]
    exact (Nat.centralBinom_le_four_pow b).trans (Nat.pow_le_pow_right (by decide) hb')
  have hr' : Fintype.card {j // 1 < |y j|} ≤ 4 ^ n := by
    have h : exp ((log 2 / 2 - 0.001) * n) ≤ (4 : ℝ) ^ n := by
      rw [← Real.le_log_iff_exp_le (by positivity), log_pow, log_four_eq, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (Nat.cast_nonneg _)
    exact_mod_cast (hrank _ R q ht hq hR hr).trans h
  exact ⟨k, e, hk, he, he.overlap hn hd' hr' hU hy⟩

end XXZ.Step61.Fixed
