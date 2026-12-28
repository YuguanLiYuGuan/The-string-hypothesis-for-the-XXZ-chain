import AnnalsGibbs.ReorderPairSector
import Mathlib.Analysis.MeanInequalitiesPow

/-! §5.5. A fourth moment absorbs the linear conditioning loss, in
particular for averages of local observables. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
variable {I : Type} [Fintype I] {L : ℕ} {p : I → ℝ} {x : I → State L}
    {S A : Product.Physical L} {q C : ℝ}
set_option maxHeartbeats 900000

theorem norm_fourth (A : Product.Physical L) (v : State L) (hv : ‖v‖ = 1) :
    ‖op A v‖^4 ≤ ‖op (Aᴴ * A) v‖^2 := by
  have hs : ‖op A v‖^2 ≤ ‖op (Aᴴ * A) v‖ := by
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (op A) v
    have hi := norm_inner_le_norm (𝕜:=ℂ) (op (Aᴴ * A) v) v
    rw [hv,mul_one] at hi
    rw [h]
    refine le_trans ?_ hi
    have he : op (Aᴴ * A) = (ContinuousLinearMap.adjoint (op A)) ∘L op A := by
      unfold op
      rw [map_mul,← star_eq_conjTranspose,map_star]
      rfl
    rw [he]
    exact Complex.re_le_norm _
  exact (pow_mul ‖op A v‖ 2 2).le.trans (pow_le_pow_left₀ (sq_nonneg _) hs 2)

theorem fourth_trace (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hx : ∀ i, ‖x i‖ = 1) (hq : 0 ≤ q)
    (h : ((C:ℂ) • (S*Sᴴ) - (q:ℂ) • density p x).PosSemidef) :
    q * (∑ i, p i * ‖op A (x i)‖)^4 ≤ C * Product.weighted S (Aᴴ*A) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hq) (compare_trace h (Aᴴ*A))
  refine (Real.pow_arith_mean_le_arith_mean_pow univ p (fun i => ‖op A (x i)‖) (fun i _ => hp i) ht
    (fun i _ => norm_nonneg _) 4).trans ?_
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_fourth A _ (hx i)) (hp i)

#print axioms norm_fourth
#print axioms fourth_trace
end XXZ.AnnalsGibbs.Inversion.Reorder
end
