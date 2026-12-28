import StringsIX.SwColumn
import StringsIX.SwDyadic
import StringsIX.SwDecay
import StringsIX.AtomIXMedian

/-! Sublinear conditioning cost. Pair exchange needs neither a CLT
nor bounds for characteristic functions or complex tilts. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Bethe Finset Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 1250000

def gain (C : ℝ) := Real.sqrt (C/(C+1))

theorem gain_range {C : ℝ} (hc : 0 < C) : 0 ≤ gain C ∧ gain C < 1 := by
  unfold gain
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    (by rw [one_pow,div_lt_iff₀ (by positivity)]; linarith)⟩

theorem strong_mass {n : ℕ} {p : Bits n → ℝ} {C : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hc : 0 < C) (hsw : ∀ k ≤ n, ∀ x y, p x * p y ≤
        C * (p (splice k x y) * p (splice k y x))) (m : ℕ)
    (hm : (∑ x, below p m x) = ∑ x, above p m x) :
    1 ≤ 100*C * price (gain C) n * ∑ x, atCount p m x := by
  have he (v : Bits n × Bits n) :
      spinDiff 0 n v = (numberDown v.1 : ℝ) - numberDown v.2 := by
    simp only [spinDiff, Nat.zero_le, Fin.isLt, and_self, ↓reduceIte, sum_sub_distrib,
      numberDown,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,spinBit]
  have hr := spinDiff_bound hp hs hc.le hsw (Nat.clog 2 n) (Nat.zero_le n) le_rfl
    (by simpa using Nat.le_pow_clog (by decide : 1<2) n)
  unfold pairSum at hr
  simp only [Fintype.sum_prod_type,he] at hr
  have ht : (2*gain C)^2 = 4*C/(C+1) := by
    rw [gain,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  unfold price
  apply atom_pair_variance hp hs hc hm (column_mass hp hs hc.le hsw m)
    (pow_nonneg (mul_nonneg (by norm_num) (gain_range hc).1) _)
  rw [← pow_mul,mul_comm _ 2,pow_mul,ht]
  exact hr

#print axioms strong_mass
end XXZ.AnnalsGibbs.Gibbs.Bond
end
