import StringsIX.SwFirst

/-! Prefix exchange at the first hit. Fixing the incoming count
makes the map injective even with no cut index in the output. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Bethe Finset Step61.Site.Fusion.Spin.Pass
variable {n m a k j : ℕ} {x y : Bits n} {p : Bits n → ℝ} {C : ℝ}
set_option maxHeartbeats 1150000

theorem column_mass (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hc : 0 ≤ C) (hsw : ∀ k ≤ n, ∀ x y, p x * p y ≤
        C * (p (splice k x y) * p (splice k y x))) (m : ℕ) (a : ℕ) (ha : a ≤ m) :
    (∑ x, atCount p a x) * (∑ y, above p m y) ≤ C * ∑ x, atCount p m x := by
  classical
  let T : Finset (Bits n × Bits n) := univ.filter fun v =>
    numberDown v.1 = a ∧ m ≤ numberDown v.2
  choose k hk using first_choice (n:=n) a m ha
  let f := fun v => switchPair (k v) v
  have ht (v) (h : v ∈ T) := (mem_filter.mp h).2
  have hf : Set.InjOn f T := by
    intro v hv w hw he
    obtain ⟨hx,hx'⟩ := ht v hv
    obtain ⟨hy,hy'⟩ := ht w hw
    have h₁ := (hk v hx hx').2
    have h₂ := (hk w hy hy').2
    have he' : switchPair (k v) v = switchPair (k w) w := he
    have e : k v = k w := le_antisymm
      (recover_cut w v hy hx h₁.1 h₁.2 he'.symm) (recover_cut v w hx hy h₂.1 h₂.2 he')
    rw [e] at he'
    exact (switchPair _).injective he'
  let F := fun v : Bits n × Bits n => atCount p m v.1 * p v.2
  have hF (v) : 0 ≤ F v := by
    unfold F atCount
    split <;> simp [mul_nonneg,hp]
  calc
    _ = ∑ v ∈ T, p v.1 * p v.2 := by
      unfold T
      rw [sum_filter,Fintype.sum_prod_type]
      rw [sum_mul]
      simp_rw [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      unfold atCount above
      by_cases hx : numberDown x = a <;> by_cases hy : m ≤ numberDown y <;> simp [hx,hy]
    _ ≤ ∑ v ∈ T, C * F (f v) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hx,hy⟩ := ht v hv
      obtain ⟨hle,he,_⟩ := hk v hx hy
      change p _ * p _ ≤ C * (atCount p m (splice (k v) v.1 v.2) * p (splice (k v) v.2 v.1))
      rw [atCount,if_pos he]
      exact hsw _ hle _ _
    _ = C * ∑ v ∈ T.image f, F v := by rw [sum_image hf,mul_sum]
    _ ≤ C * ∑ v, F v := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hF v) hc
    _ = _ := by simp only [F,Fintype.sum_prod_type,← mul_sum,hs,mul_one]

#print axioms column_mass
end XXZ.AnnalsGibbs.Gibbs.Bond
end
