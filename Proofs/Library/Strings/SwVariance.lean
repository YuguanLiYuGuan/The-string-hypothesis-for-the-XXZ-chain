import AnnalsGibbs.MedianBound

/-! §5.5. Swapping prefixes reverses the left difference and preserves
the right one. The parallelogram law then yields a strict gain at
each bisection, uniformly in the surrounding spins. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Bethe Finset Step61.Site.Fusion.Spin.Pass
variable {n m a k j : ℕ} {x y : Bits n} {p : Bits n → ℝ} {C : ℝ}
set_option maxHeartbeats 1150000

def pairSum (p : Bits n → ℝ) (A : Bits n × Bits n → ℝ) :=
  ∑ v, p v.1 * p v.2 * A v ^ 2

theorem pairSum_nonneg (hp : ∀ x, 0 ≤ p x) (A) : 0 ≤ pairSum p A :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hp _) (hp _)) (sq_nonneg _)

theorem pairSum_parallelogram (p : Bits n → ℝ) (A B : Bits n × Bits n → ℝ) :
    pairSum p (A+B) + pairSum p (-A+B) = 2*(pairSum p A + pairSum p B) := by
  unfold pairSum
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun v _ => by simp only [Pi.add_apply,Pi.neg_apply]; ring

theorem pairSum_bound
    (hsw : ∀ x y, p x * p y ≤ C * (p (splice k x y) * p (splice k y x)))
    {A B : Bits n × Bits n → ℝ} (ha : ∀ v, A (switchPair k v) = - A v)
    (hb : ∀ v, B (switchPair k v) = B v) :
    pairSum p (A+B) ≤ C * pairSum p (-A+B) := by
  unfold pairSum
  rw [← Equiv.sum_comp (switchPair k) (fun v => p v.1 * p v.2 * (-A+B) v ^ 2), mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [Pi.add_apply,Pi.neg_apply,ha,hb,neg_neg]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsw v.1 v.2) (sq_nonneg _)

theorem pairSum_step (hc : 0 ≤ C)
    (hsw : ∀ x y, p x * p y ≤ C * (p (splice k x y) * p (splice k y x)))
    {A B : Bits n × Bits n → ℝ} (ha : ∀ v, A (switchPair k v) = - A v)
    (hb : ∀ v, B (switchPair k v) = B v) {U : ℝ}
    (h₁ : pairSum p A ≤ U) (h₂ : pairSum p B ≤ U) :
    pairSum p (A+B) ≤ 4*C/(C+1)*U := by
  have h := pairSum_bound hsw ha hb
  have he := congrArg (fun x : ℝ => C*x) (pairSum_parallelogram p A B)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,he,mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hc]

#print axioms pairSum_step
end XXZ.AnnalsGibbs.Gibbs.Bond
end
