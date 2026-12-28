import AnnalsGibbs.TerminalCharge
import AnnalsGibbs.EndpointPeriodic

/-! Remove the diagonal factor in each of the two free-end norms
separately. On the row use conservation of the number of down spins.
On its adjoint the factor is already on the left.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset Product
open Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 850000

variable {M n : ℕ} {S : State} {B H : ℝ}

theorem freeNorm_diagonal (S : State) (d : Bits n → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (A : Physical n) :
    freeNorm S (Matrix.diagonal d * A) = freeNorm S A := by
  simp only [freeNorm,weighted,Matrix.mul_assoc,square,Matrix.diagonal_mul,norm_mul,hd,one_mul]

theorem freeNorm_row (S : State) (q : ℕ) (η v : ℂ) (σ : Equiv.Perm (Fin n))
    (i j : Fin (M+1)) (c : ℂ) :
    freeNorm S ((c • row M η v σ i j) * diagonal q σ) =
      freeNorm S (c • row M η v σ i j) := by
  rw [row_phase]
  exact freeNorm_diagonal S _ (fun x => by rw [norm_mul,ratio_norm,phase_norm,one_mul]) _

theorem freeNorm_adjoint (S : State) (q : ℕ) (σ : Equiv.Perm (Fin n)) (A : Physical n) :
    freeNorm S (A * diagonal q σ)ᴴ = freeNorm S Aᴴ := by
  have he : (diagonal q σ)ᴴ = Matrix.diagonal fun x => star (phase q (words σ x)) := by
    ext x y
    by_cases h : x=y
    · subst y
      simp [diagonal]
    simp [diagonal,h,Ne.symm h]
  rw [conjTranspose_mul,he]
  exact freeNorm_diagonal S _ (fun x => by rw [norm_star,phase_norm]) _

theorem freeNorm_smul (S : State) (c : ℂ) (A : Physical n) :
    freeNorm S (c • A) = ‖c‖ * freeNorm S A := by
  simp only [freeNorm,weighted,smul_mul_assoc,square,Matrix.smul_apply,smul_eq_mul,
    norm_mul,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem freeNorm_terms {I : Type} [Fintype I] (A : I → Physical n) (c : I → ℂ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hc : ∀ i, ‖c i‖ ≤ H)
    (h : ∀ i, freeNorm S (A i) + freeNorm S (A i)ᴴ ≤ B) :
    freeNorm S (∑ i, c i • A i) + freeNorm S (∑ i, c i • A i)ᴴ ≤
      2 * (Fintype.card I * (H * B)) := by
  rw [conjTranspose_sum,two_mul]
  refine add_le_add (ScalarQuotient.freeNorm_sum _ (mul_nonneg hH hB) ?_)
    (ScalarQuotient.freeNorm_sum _ (mul_nonneg hH hB) ?_)
  · intro i
    rw [freeNorm_smul]
    exact mul_le_mul (hc i) ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (h i))
      (Real.sqrt_nonneg _) hH
  intro i
  rw [conjTranspose_smul,freeNorm_smul,norm_star]
  exact mul_le_mul (hc i) ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (h i))
    (Real.sqrt_nonneg _) hH

#print axioms freeNorm_diagonal
#print axioms freeNorm_row
#print axioms freeNorm_adjoint
#print axioms freeNorm_smul
#print axioms freeNorm_terms
end XXZ.AnnalsGibbs.Terminal
end
