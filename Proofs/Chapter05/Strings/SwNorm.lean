import StringsIX.FourthCS

/-! Absolute diagonal estimates for one and two passes. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
variable {I : Type} [Fintype I] {L : ℕ} {p : I → ℝ} {x : I → State L}
    {S A B : Product.Physical L} {q C : ℝ}
set_option maxHeartbeats 900000

theorem single_trace (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hq : 0 ≤ q)
    (h : ((C:ℂ) • (S*Sᴴ) - (q:ℂ) • density p x).PosSemidef) :
    q * (∑ i, p i * ‖op A (x i)‖)^2 ≤ C * Product.weighted S A := by
  exact le_trans (mul_le_mul_of_nonneg_left (Real.pow_arith_mean_le_arith_mean_pow
    univ p (fun i => ‖op A (x i)‖) (fun i _ => hp i) ht (fun i _ => norm_nonneg _) 2)
    hq) (compare_trace h A)

theorem paired_trace (hp : ∀ i, 0 ≤ p i) (hq : 0 ≤ q)
    (h : ((C:ℂ) • (S*Sᴴ) - (q:ℂ) • density p x).PosSemidef) :
    q * (∑ i, p i * ‖⟪x i,op (A*B) (x i)⟫_ℂ‖) ≤
      C * (Product.weighted S Aᴴ + Product.weighted S B) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (compare_trace h Aᴴ) (compare_trace h B))
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hq
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  have eq : op Aᴴ = ContinuousLinearMap.adjoint (op A) := by
    unfold op
    rw [← star_eq_conjTranspose,map_star]
    rfl
  have ha : op (A*B) (x i) = op A (op B (x i)) := by
    unfold op
    rw [map_mul]
    rfl
  rw [ha,eq,← ContinuousLinearMap.adjoint_inner_left]
  exact (norm_inner_le_norm _ _).trans (by
    nlinarith [sq_nonneg (‖(ContinuousLinearMap.adjoint (op A)) (x i)‖ - ‖op B (x i)‖)])

#print axioms single_trace
#print axioms paired_trace
end XXZ.AnnalsGibbs.Inversion.Reorder
end
