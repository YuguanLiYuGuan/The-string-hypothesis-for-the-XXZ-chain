import XXZ.PhaseFourMinorSchur
import Mathlib.Analysis.Normed.Field.Basic

/-! The two weights may depend on the row and column separately.
Only products are needed, including when either side is empty. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {m b r : Type} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r] {𝕜 : Type} [NormedField 𝕜]

theorem weighted_bound (A : Matrix m m 𝕜) (u v : m → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ u i * v j) :
    ‖A.det‖ ≤ ((Fintype.card m).factorial:ℝ) * ((∏ i, u i)*(∏ j, v j)) := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hp (σ : Equiv.Perm m) :
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, u i)*(∏ j, v j) := by
    have he : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hz|hz <;> simp [hz, Units.smul_def]
    rw [he,norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [prod_mul_distrib,Equiv.prod_comp σ]
  apply (sum_le_sum (s:=univ) (fun σ _ => hp σ)).trans
  simp [Fintype.card_perm]

theorem two_weights (A : Matrix m m 𝕜) (B : Matrix m b 𝕜) (C : Matrix b m 𝕜)
    (D : Matrix b b 𝕜) (u v : m → ℝ) (s t : ℝ)
    (h₁ : ∀ i j, ‖A i j‖ ≤ u i*v j) (h₂ : ∀ i j, ‖B i j‖ ≤ u i*t)
    (h₃ : ∀ i j, ‖C i j‖ ≤ s*v j) (h₄ : ∀ i j, ‖D i j‖ ≤ s*t) :
    ‖(fromBlocks A B C D).det‖ ≤ ((Fintype.card m + Fintype.card b).factorial:ℝ) *
      ((∏ i, u i)*s^Fintype.card b * ((∏ j, v j)*t^Fintype.card b)) := by
  have he := weighted_bound (fromBlocks A B C D)
    (Sum.elim u (fun _ => s)) (Sum.elim v (fun _ => t)) (by
      rintro (i|i) (j|j)
      · exact h₁ i j
      · exact h₂ i j
      · exact h₃ i j
      · exact h₄ i j)
  simpa [Fintype.prod_sum_type] using he
end XXZ.Step70.Volume
end

