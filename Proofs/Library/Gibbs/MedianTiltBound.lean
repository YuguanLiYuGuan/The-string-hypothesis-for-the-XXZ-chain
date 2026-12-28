import AnnalsGibbs.MedianField
import AnnalsGibbs.BondContinuous

/-! Compare one tail against a single spin configuration. The field
difference pays for the two zero-field bounds and for all 2^n words.
Normalization multiplies both sides by the same positive scalar. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bethe
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
variable {n : ℕ}

theorem exp_word_count (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h n
  rwa [← Real.exp_nat_mul,mul_one] at he

theorem state_diagonal_re (K : Physical n) (x : Bits n) :
    (state K x x).re = (partition K)⁻¹ * (NormedSpace.exp K x x).re := by
  rw [state,normalized,Matrix.smul_apply,smul_eq_mul,← Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem tilt_single {K : Physical n} (hk : IsSelfAdjoint K) {z A : ℝ}
    (h : ∀ x : Bits n,
      Real.exp (-A*n + z*((numberDown x:ℝ)-n/2)) ≤ (NormedSpace.exp K x x).re ∧
        (NormedSpace.exp K x x).re ≤ Real.exp (A*n + z*((numberDown x:ℝ)-n/2)))
    (x u : Bits n) (hg : (2*A+1)*n ≤ z*((numberDown u:ℝ)-numberDown x)) :
    (2:ℝ)^n * (state K x x).re ≤ (state K u u).re := by
  rw [state_diagonal_re,state_diagonal_re,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (partition_pos hk).le)
  refine le_trans ?_ (h u).1
  refine (mul_le_mul (exp_word_count n) (h x).2
    ((Real.exp_pos _).le.trans (h x).1) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hg]

theorem tilt_tail {K : Physical n} (hk : IsSelfAdjoint K) {z A : ℝ}
    (h : ∀ x : Bits n,
      Real.exp (-A*n + z*((numberDown x:ℝ)-n/2)) ≤ (NormedSpace.exp K x x).re ∧
        (NormedSpace.exp K x x).re ≤ Real.exp (A*n + z*((numberDown x:ℝ)-n/2)))
    (P Q : Bits n → Prop) [DecidablePred P] [DecidablePred Q]
    (u : Bits n) (hu : Q u)
    (hg : ∀ x, P x → (2*A+1)*n ≤ z*((numberDown u:ℝ)-numberDown x)) :
    (∑ x : Bits n, if P x then (state K x x).re else 0) ≤
      ∑ x : Bits n, if Q x then (state K x x).re else 0 := by
  have hp (x : Bits n) : 0 ≤ (state K x x).re :=
    (Complex.nonneg_iff.mp ((state_pos hk).posSemidef.diag_nonneg (i:=x))).1
  have hs : (state K u u).re ≤ ∑ x : Bits n, if Q x then (state K x x).re else 0 := by
    have hm := single_le_sum (f:=fun x : Bits n => if Q x then (state K x x).re else 0)
      (fun x _ => by split; exact hp x; exact le_rfl) (mem_univ u)
    rwa [ite_eq_left hu] at hm
  refine le_trans ?_ hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  rw [Finset.mul_sum]
  have hc : Fintype.card (Bits n) = 2^n := by simp [Bits]
  calc
    _ ≤ ∑ _ : Bits n, (state K u u).re := by
      refine sum_le_sum (fun x _ => ?_)
      split
      next hx => exact tilt_single hk h x u (hg x hx)
      next => rw [mul_zero]; exact hp u
    _ = _ := by rw [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms exp_word_count
#print axioms state_diagonal_re
#print axioms tilt_single
#print axioms tilt_tail
end XXZ.AnnalsGibbs.Gibbs.Bond
end
