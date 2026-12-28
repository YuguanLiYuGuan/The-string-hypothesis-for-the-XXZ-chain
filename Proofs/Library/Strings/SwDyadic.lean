import StringsIX.SwVariance

/-! §5.5. Swapping prefixes reverses the left difference and preserves
the right one. The parallelogram law then yields a strict gain at
each bisection, uniformly in the surrounding spins. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Bethe Finset Step61.Site.Fusion.Spin.Pass
variable {n m a k j : ℕ} {x y : Bits n} {p : Bits n → ℝ} {C : ℝ}
set_option maxHeartbeats 1150000

def spinBit (b : Bool) : ℝ := if b then 1 else 0

def spinDiff (a k : ℕ) (v : Bits n × Bits n) : ℝ :=
  ∑ i : Fin n, if a ≤ i.val ∧ i.val < k then spinBit (v.1 i) - spinBit (v.2 i) else 0

theorem spinDiff_neg (a k : ℕ) (v : Bits n × Bits n) :
    spinDiff a k (switchPair k v) = -spinDiff a k v := by
  unfold spinDiff
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [show switchPair k v = (splice k v.1 v.2,splice k v.2 v.1) from rfl]
  by_cases h : i.val < k <;> by_cases hh : a ≤ i.val <;> simp [splice,h,hh]

theorem spinDiff_pos (k b : ℕ) (v : Bits n × Bits n) :
    spinDiff k b (switchPair k v) = spinDiff k b v := by
  unfold spinDiff
  refine sum_congr rfl fun i _ => ?_
  simp only [show switchPair k v = (splice k v.1 v.2,splice k v.2 v.1) from rfl]
  by_cases h : i.val < k
  · simp [not_le.mpr h]
  simp [splice,h]

theorem spinDiff_add {b : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    (spinDiff a b : Bits n × Bits n → ℝ) = spinDiff a k + spinDiff k b := by
  funext v
  simp only [Pi.add_apply,spinDiff,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | ring1 | omega

theorem spinDiff_one {b : ℕ} (h : b ≤ a+1) (hb : b ≤ n) (v : Bits n × Bits n) :
    spinDiff a b v ^ 2 ≤ 1 := by
  unfold spinDiff
  by_cases h₀ : a < b
  · let i : Fin n := ⟨a,h₀.trans_le hb⟩
    rw [sum_eq_single i]
    · by_cases h₁ : v.1 i <;> by_cases h₂ : v.2 i <;>
        norm_num [spinBit,h₁,h₂,show i.val = a from rfl,h₀]
    · intro j _ hji
      rw [ite_eq_right]
      exact fun h' => hji (Fin.ext (show j.val = a by omega))
    · simp
  · rw [sum_eq_zero (fun i _ => ite_eq_right (by omega))]
    norm_num

theorem spinDiff_bound (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hc : 0 ≤ C) (hsw : ∀ k ≤ n, ∀ x y, p x * p y ≤
        C * (p (splice k x y) * p (splice k y x)))
    (r : ℕ) {b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (hl : b ≤ a + 2^r) :
    pairSum p (spinDiff a b) ≤ (4*C/(C+1))^r := by
  induction r generalizing a b with
  | zero =>
    rw [pow_zero] at hl ⊢
    have h : (∑ v : Bits n × Bits n, p v.1 * p v.2) = 1 := by
      simp only [Fintype.sum_prod_type,← mul_sum,hs,mul_one]
    exact le_trans (sum_le_sum (s:=univ) (fun v _ => mul_le_of_le_one_right
      (mul_nonneg (hp v.1) (hp v.2)) (spinDiff_one hl hb v))) h.le
  | succ r ih =>
    let k := min (a + 2^r) b
    have hak : a ≤ k := by unfold k; omega
    have hkb : k ≤ b := min_le_right _ _
    rw [pow_succ] at hl
    rw [spinDiff_add hak hkb,pow_succ']
    exact pairSum_step hc (hsw k (hkb.trans hb)) (spinDiff_neg a k)
        (spinDiff_pos k b) (ih hak (hkb.trans hb) (min_le_left _ _))
        (ih hkb hb (by unfold k; omega))

#print axioms spinDiff_bound
end XXZ.AnnalsGibbs.Gibbs.Bond
end
