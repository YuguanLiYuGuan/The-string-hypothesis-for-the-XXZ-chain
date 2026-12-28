import AnnalsGibbs.ShiftDecay

/-! The first word of a pair changes at most one bit per cut.
No sector log-concavity is used. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

open Bethe
def splice (k : ℕ) (x y : Bits n) : Bits n :=
  fun i => if i.val < k then y i else x i

def switchPair (k : ℕ) : Equiv.Perm (Bits n × Bits n) :=
  Function.Involutive.toPerm (fun v : Bits n × Bits n =>
    (splice k v.1 v.2, splice k v.2 v.1)) (by
      intro p
      ext i <;> by_cases hi : i.val < k <;> simp [splice,hi])

theorem splice_step (k : ℕ) (x y : Bits n) :
    numberDown (splice (k+1) x y) ≤ numberDown (splice k x y) + 1 := by
  by_cases h : k < n
  · let i : Fin n := ⟨k,h⟩
    let u := fun k j => if splice k x y j then (1:ℕ) else 0
    change ∑ j, u (k+1) j ≤ (∑ j, u k j) + 1
    rw [← add_sum_erase _ (u (k+1)) (mem_univ i), ← add_sum_erase _ (u k) (mem_univ i)]
    have he : ∑ j ∈ univ.erase i, u (k+1) j = ∑ j ∈ univ.erase i, u k j := by
      refine sum_congr rfl fun j hj => ?_
      have hn : j.val ≠ k := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      have hi : splice (k+1) x y j = splice k x y j := by
        simp only [splice, show j.val < k+1 ↔ j.val < k by omega]
      unfold u; rw [hi]
    have hu : u (k+1) i ≤ 1 := by unfold u; split <;> omega
    omega
  · have eq : ∀ w, n ≤ w → splice w x y = y := fun w hw => by
      funext j; simp [splice,show j.val < w by omega]
    rw [eq k (by omega),eq (k+1) (by omega)]
    omega

theorem splice_hit (x y : Bits n) (m : ℕ) (hx : numberDown x ≤ m) (hy : m ≤ numberDown y) :
    ∃ k ∈ range (n+1), numberDown (splice k x y) = m := by
  have h0 : splice 0 x y = x := by funext i; simp [splice]
  have hn : splice n x y = y := by funext i; simp [splice]
  by_contra h
  push Not at h
  have hk (k : ℕ) (hle : k ≤ n) : numberDown (splice k x y) < m := by
    induction k with
    | zero =>
      have he := h 0 (by simp)
      rw [h0] at he ⊢
      omega
    | succ k ih =>
      have he := h (k+1) (mem_range.mpr (by omega))
      specialize ih (by omega)
      have := splice_step k x y
      omega
  specialize hk n le_rfl
  rw [hn] at hk
  omega

#print axioms splice_step
#print axioms splice_hit

end XXZ.AnnalsGibbs.Gibbs.Bond
end
