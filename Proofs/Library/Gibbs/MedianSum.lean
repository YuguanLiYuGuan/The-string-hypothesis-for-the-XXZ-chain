import AnnalsGibbs.MedianPair

/-! Swap prefixes in the diagonal distribution. Each ordered output
pair is charged at most once at each cut. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

open Bethe
def below (p : Bits n → ℝ) (m : ℕ) (x : Bits n) := if numberDown x ≤ m then p x else 0
def above (p : Bits n → ℝ) (m : ℕ) (x : Bits n) := if m ≤ numberDown x then p x else 0
def atCount (p : Bits n → ℝ) (m : ℕ) (x : Bits n) := if numberDown x = m then p x else 0

theorem crossed_mass {p : Bits n → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {C : ℝ} (hc : 0 ≤ C) (hsw : ∀ k ≤ n, ∀ x y, p x * p y ≤
        C * (p (splice k x y) * p (splice k y x))) (m : ℕ) :
    (∑ x, below p m x) * (∑ x, above p m x) ≤
      C * ((n:ℝ)+1) * ∑ x, atCount p m x := by
  let f := fun v : Bits n × Bits n => atCount p m v.1 * p v.2
  have hf (v) : 0 ≤ f v := by
    unfold f atCount
    split <;> simp [mul_nonneg,hp]
  have hv (v : Bits n × Bits n) :
      below p m v.1 * above p m v.2 ≤ ∑ k ∈ range (n+1), C * f (switchPair k v) := by
    have hn (k) (_ : k ∈ range (n+1)) := mul_nonneg hc (hf (switchPair k v))
    unfold below above
    split_ifs with ha hb
    · obtain ⟨k,hk,he⟩ := splice_hit v.1 v.2 m ha hb
      refine le_trans ?_ (single_le_sum hn hk)
      change p _ * p _ ≤ C * (atCount p m (splice k v.1 v.2) * p (splice k v.2 v.1))
      simp only [atCount,he,↓reduceIte]
      exact hsw k (by simpa using hk) _ _
    all_goals simpa only [zero_mul,mul_zero] using sum_nonneg hn
  have he := sum_le_sum (s:=univ) (fun v _ => hv v)
  rw [sum_comm (s:=univ) (t:=range (n+1))] at he
  simp_rw [← Finset.mul_sum, Equiv.sum_comp] at he
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,f,
    Fintype.sum_prod_type,← Finset.mul_sum,hs,mul_one,← Finset.sum_mul] at he
  linarith only [he]

#print axioms crossed_mass

end XXZ.AnnalsGibbs.Gibbs.Bond
end
