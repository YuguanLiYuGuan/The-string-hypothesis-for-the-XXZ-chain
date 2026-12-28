import XXZ.PhaseFourMinorTruncate
import XXZ.PhaseFourMinorCorrect

/-! Explicit uniform estimate on the number and size of correction columns.
In the application p bounds the inverse of the triangular part. -/
noncomputable section
open Real Matrix
namespace XXZ.Step70.Volume
open Series

lemma trunc_error {n K P p : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (hk : 16*K ≤ n)
    (hp : 0 < p) (hP : p ≤ exp (P*log n)) :
    K*(1/2)^terms (P+3) n ≤ 1/(16*n^2*p) := by
  refine (mul_le_mul_of_nonneg_left (terms_error (P+3)) hK).trans ?_
  rw [exp_neg,add_mul,exp_add,show exp (3*log n)=n^3 by
    rw [show (3:ℝ)=((3:ℕ):ℝ) from by norm_num,exp_nat_mul,exp_log hn]]
  have hx := exp_pos (P*log n)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk hp.le,mul_le_mul_of_nonneg_left hP hn.le]

variable {m : Type} [Fintype m] [DecidableEq m] {S A G F : Matrix m m ℂ}

theorem truncate {n p P q δ C K : ℝ} {r : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hP : p ≤ exp (P*log n)) (hp₀ : 0 ≤ P)
    (hm : (Fintype.card m:ℝ) ≤ 2*n)
    (hl : F*S=1) (hf : Entry F p) (he : Entry (S+G-A) δ) (hd : δ ≤ 1/(16*n^2*p))
    (hC : 1 ≤ C) (h₁ : 1 ≤ log n) (hlog : (r:ℝ)*((P+3) / log 2 + 1) ≤ log n)
    (hk : 16*K ≤ n) (hK : 0 ≤ K)
    (hg : ∀ k, Decomp G (r*k) 1 q (K*(1/2)^k)) :
    ∃ (s : ℕ) (W : Matrix m (Fin s) ℂ) (Z : Matrix (Fin s) m ℂ) (R : Matrix m m ℂ),
      (s:ℝ) ≤ C * (log n)^2 ∧ (A-W*Z)*R=1 ∧ Entry W 1 ∧ Entry Z q ∧ Entry R (2*p) := by
  obtain ⟨W,Z,R,h⟩ := correct hl hf he (hg (terms (P+3) n))
    (small_error hn hm hp hd (trunc_error hn hK hk hp hP))
  exact ⟨_,W,Z,R,terms_rank (by positivity) hC hlog h₁,h⟩

end XXZ.Step70.Volume
end
