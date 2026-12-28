import AnnalsGibbs.BondModel
import AnnalsGibbs.CovNumber
import AnnalsGibbs.GibbsSector

/-! Recover the common field shift without assuming a separate
support condition on the sector eigenvectors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

open WithLp
variable {I : Type} [Fintype I] {x : I → Inversion.Reorder.State n} {m : ℕ}

/-- Outside the sector, a diagonal entry is a sum of nonnegative
squares and vanishes, so each amplitude vanishes. -/
theorem sector_support (hp : sector n m = ∑ i, ket (x i)) (i : I)
    {w : Bits n} (h : Bethe.numberDown w ≠ m) : ofLp (x i) w = 0 := by
  have hd := congrArg (fun A : Physical n => (A w w).re) hp
  simp only [sector,diagonal_apply_eq,h,ite_false,Complex.zero_re,Matrix.sum_apply,
    Complex.re_sum,ket,vecMulVec_apply,Pi.star_apply,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hd
  have hi : ‖ofLp (x i) w‖ ^ 2 ≤ ∑ j, ‖ofLp (x j) w‖ ^ 2 :=
    single_le_sum (f:=fun j => ‖ofLp (x j) w‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (ofLp (x i) w)]

theorem centered_action (hp : sector n m = ∑ i, ket (x i)) (i : I) :
    centeredNumber n *ᵥ ofLp (x i) =
      (((m:ℝ)-n/2:ℝ):ℂ) • ofLp (x i) := by
  rw [centeredNumber,← totalSz_eq,totalSz,neg_mulVec]
  funext w
  rw [Pi.neg_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,spinSum_count]
  by_cases hw : Bethe.numberDown w = m
  · rw [hw,← neg_mul,← Complex.ofReal_neg,neg_sub]
  · rw [sector_support hp i hw,mul_zero,mul_zero,neg_zero]

theorem add_field (b z Δ gL gR φ : ℝ) (periodic : Bool) (n : ℕ) :
    exponent b z Δ gL gR φ periodic n =
      exponent b 0 Δ gL gR φ periodic n + z • centeredNumber n := by
  rw [exponent,exponent,free_sum,free_sum,field_sum,field_sum,zero_smul,zero_add]
  abel

theorem field_shift {b z Δ gL gR φ : ℝ} {periodic : Bool} {e : ℝ}
    (hp : sector n m = ∑ i, ket (x i)) {i : I}
    (he : exponent b 0 Δ gL gR φ periodic n *ᵥ ofLp (x i) = (e:ℂ) • ofLp (x i)) :
    exponent b z Δ gL gR φ periodic n *ᵥ ofLp (x i) =
      ((e+z*((m:ℝ)-n/2):ℝ):ℂ) • ofLp (x i) := by
  rw [add_field,add_mulVec,he,smul_mulVec,centered_action hp i,
    Complex.ofReal_add,Complex.ofReal_mul,add_smul,← smul_eq_mul,smul_assoc]
  rfl

#print axioms sector_support
#print axioms centered_action
#print axioms field_shift
end XXZ.AnnalsGibbs.Gibbs.Bond
end
