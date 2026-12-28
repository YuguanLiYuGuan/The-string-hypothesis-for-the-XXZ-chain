import AnnalsGibbs.MedianSum
import AnnalsGibbs.MedianCompare
import AnnalsGibbs.GibbsProbability

/-! The median event has probability bounded below by a constant
times (n+1)⁻¹. The transfer across an end perturbation costs only
another factor independent of n. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

open Bethe

theorem sector_diagonal (K : Physical n) (m : ℕ) :
    mass m K = ∑ x, atCount (diagProb K) m x := by
  rw [mass,sector_star,trace_mul_comm,← Matrix.mul_assoc,sector_sq]
  simp only [sector,Matrix.trace,diag_apply,diagonal_mul,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold atCount diagProb
  split <;> simp

theorem median_bound (b z Δ : ℝ) {C : ℝ} (hc : 16*size b z Δ ≤ C) (m : ℕ)
    (hm : let p := diagProb (freeExponent b z Δ n)
          (∑ x, below p m x) = ∑ x, above p m x) :
    1 / (4 * cutPrice C ^ 4) ≤ mass m (freeExponent b z Δ n) * ((n:ℝ)+1) := by
  let K := freeExponent b z Δ n
  let p := diagProb K
  have hp : ∀ x, 0 ≤ p x := diag_nonneg (free_self _ _ _ _)
  have hs : ∑ x, p x = 1 := diag_sum (free_self _ _ _ _)
  have h := crossed_mass hp hs (by positivity : 0 ≤ cutPrice C ^ 4) (splice_compare b z Δ hc) m
  have h₁ : 1 ≤ (∑ x, below p m x) + ∑ x, above p m x := by
    rw [← hs,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold below above
    split_ifs <;> linarith [hp x]
  have hc' : 0 < cutPrice C := by unfold cutPrice; positivity
  rw [div_le_iff₀ (by positivity), sector_diagonal]
  change (∑ x, below p m x) = ∑ x, above p m x at hm
  rw [hm] at h h₁
  change 1 ≤ (∑ x, atCount p m x) * ((n:ℝ)+1) * (4 * cutPrice C ^ 4)
  nlinarith only [h,h₁]

theorem poly_lower_mass {m : ℕ → ℕ} {K : Product.State} {C : ℝ}
    (hp : ∃ a : ℝ, 0 < a ∧ ∀ᶠ L in atTop, a ≤ mass (m L) (H L) * ((L:ℝ)+1))
    (hC : 0 < C) (hb : ∀ᶠ L in atTop, state (H L) ≤ (C:ℂ) • state (K L)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in atTop,
      0 < mass (m L) (K L) ∧ δ ≤ mass (m L) (K L) * ((L:ℝ)+1) := by
  obtain ⟨a,ha,he⟩ := hp
  refine ⟨a/C, by positivity, ?_⟩
  filter_upwards [hb,he] with L hL ht
  have hu : a ≤ C * (mass (m L) (K L) * ((L:ℝ)+1)) := by
    rw [← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right (compare_mass (m L) hL) (by positivity))
  rw [div_le_iff₀ hC, mul_comm _ C]
  exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_right (ha.trans_le hu) hC.le) (by positivity), hu⟩

#print axioms sector_diagonal
#print axioms median_bound
#print axioms poly_lower_mass

end XXZ.AnnalsGibbs.Gibbs.Bond
end
