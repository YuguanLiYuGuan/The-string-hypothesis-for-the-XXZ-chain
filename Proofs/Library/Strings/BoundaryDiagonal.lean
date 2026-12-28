import StringsIX.BoundaryLimit
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-! Interpolation only requires the diagonal seminorm in the final
orthonormal basis. This avoids differentiating a change of basis. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Matrix Finset
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
variable {p : I → ℝ} {x : I → H → ℂ}

def diagonal (hp : ∀ i, 0 ≤ p i) (x : I → H → ℂ) : Seminorm ℂ (Matrix H H ℂ) :=
  Seminorm.of (fun A => ∑ i, p i * ‖star (x i) ⬝ᵥ (A *ᵥ x i)‖)
    (by
      intro A B
      simp only [add_mulVec,dotProduct_add,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hp i))
    (by
      intro a A
      simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,norm_mul,Finset.mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem diagonal_eq (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1)
    {A : Matrix H H ℂ} {d : I → ℂ} (hd : ∀ i, A *ᵥ x i = d i • x i) :
    diagonal hp x A = ∑ i, p i * ‖d i‖ := by
  change (∑ i, p i * ‖star (x i) ⬝ᵥ (A *ᵥ x i)‖) = _
  simp only [hd,dotProduct_smul,hx,smul_eq_mul,mul_one]

theorem diagonal_bound (hp : ∀ i, 0 ≤ p i)
    {A : Matrix H H ℂ} {y : J → H → ℂ} {e : J → ℂ} {q : J → ℝ} {C : ℝ}
    (hy : ∀ i, (∑ j, (star (y j) ⬝ᵥ x i) • y j) = x i)
    (he : ∀ j, A *ᵥ y j = e j • y j)
    (hc : ∀ j, ∑ i, p i * ‖star (y j) ⬝ᵥ x i‖^2 ≤ C*q j) :
    diagonal hp x A ≤ C * ∑ j, q j * ‖e j‖ := by
  have hn (i : I) (j : J) : ‖star (x i) ⬝ᵥ y j‖ = ‖star (y j) ⬝ᵥ x i‖ := by
    rw [← norm_star (star (x i) ⬝ᵥ y j),star_dotProduct,star_star]
  have h (i : I) : ‖star (x i) ⬝ᵥ (A *ᵥ x i)‖ ≤
      ∑ j, ‖star (y j) ⬝ᵥ x i‖^2 * ‖e j‖ := by
    conv_lhs => rhs; rhs; rhs; rw [← hy i]
    simp only [mulVec_sum,mulVec_smul,he,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul,norm_mul,hn,sq]
    exact le_of_eq (by ring)
  change (∑ i, p i * ‖star (x i) ⬝ᵥ (A *ᵥ x i)‖) ≤ _
  refine (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)).trans ?_
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)

#print axioms diagonal_eq
#print axioms diagonal_bound
end XXZ.StringsIX.Boundary
end
