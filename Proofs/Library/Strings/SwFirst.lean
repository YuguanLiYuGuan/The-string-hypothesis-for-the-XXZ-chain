import AnnalsGibbs.MedianBound

/-! Prefix exchange at the first hit. Fixing the incoming count
makes the map injective even with no cut index in the output. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Bethe Finset Step61.Site.Fusion.Spin.Pass
variable {n m a k j : ℕ} {x y : Bits n} {p : Bits n → ℝ} {C : ℝ}
set_option maxHeartbeats 1150000

theorem splice_twice (hj : j ≤ k) (x y : Bits n) :
    numberDown (splice j (splice k x y) (splice k y x)) + numberDown (splice j x y) =
    numberDown x + numberDown (splice k x y) := by
  unfold numberDown
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val < j
  · simp [splice,h,h.trans_le hj]
  · simp [splice,h,add_comm]

theorem first_choice (a m : ℕ) (ha : a ≤ m) (v : Bits n × Bits n) :
    ∃ k : ℕ, numberDown v.1 = a → m ≤ numberDown v.2 →
      k ≤ n ∧ numberDown (splice k v.1 v.2) = m ∧
         ∀ j < k, numberDown (splice j v.1 v.2) ≠ m := by
  by_cases h : numberDown v.1 = a ∧ m ≤ numberDown v.2
  · have e := splice_hit v.1 v.2 m (h.1.le.trans ha) h.2
    refine ⟨Nat.find e, fun _ _ => ⟨?_,(Nat.find_spec e).2,?_⟩⟩
    · simpa using (Nat.find_spec e).1
    · intro j hj he
      exact Nat.find_min e hj ⟨mem_range.mpr (hj.trans (mem_range.mp (Nat.find_spec e).1)), he⟩
  exact ⟨0,fun ha hb => (h ⟨ha,hb⟩).elim⟩

theorem recover_cut (v w : Bits n × Bits n)
    (hx : numberDown v.1 = a) (hy : numberDown w.1 = a)
    (hw : numberDown (splice k w.1 w.2) = m)
    (hf : ∀ i < k, numberDown (splice i w.1 w.2) ≠ m)
    (he : switchPair j v = switchPair k w) : k ≤ j := by
  by_contra! hj
  have hv : splice j (splice k w.1 w.2) (splice k w.2 w.1) = v.1 := by
    change (switchPair j (switchPair k w)).1 = _
    rw [← he]
    change splice j (splice j v.1 v.2) (splice j v.2 v.1) = v.1
    funext i
    by_cases h : i.val < j <;> simp [splice,h]
  have hc := splice_twice hj.le w.1 w.2
  rw [hv,hx,hy,hw] at hc
  exact hf j hj (Nat.add_left_cancel hc)

#print axioms recover_cut
end XXZ.AnnalsGibbs.Gibbs.Bond
end
