import XXZ.Paper93BMSlots

/-! The sign of the columns R λ^j followed by the chosen monomials of H. -/
noncomputable section
open Polynomial Matrix Equiv Finset
namespace XXZ.Paper93B.String
open Step60.Fusion Step61 Step61.Chart
variable {s n p k a b r N : ℕ} {R : ℂ[X]}
set_option maxHeartbeats 650000

theorem basisH_injective (hs : 0 < s) (hR : R.Monic) (ha : R.natDegree = n-k*s)
    (p : ℕ) : Function.Injective (fun j => (basisH n s k p R j).natDegree) := by
  have hne (i : Fin (2*k)) (j : Fin (countH n s k)) :
      n-k*s+s*i.val ≠ slotPow n s k j := fun e =>
    (slot_info j).2 (mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,e⟩)
  intro i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [basisH_first hs hR ha, Nat.add_left_cancel_iff]
      intro h
      exact congrArg (Fin.castAdd _) (Fin.ext (Nat.eq_of_mul_eq_mul_left hs h))
    | right j =>
      simp only [basisH_first hs hR ha,basisH_last]
      exact fun h => (hne i j h).elim
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [basisH_first hs hR ha,basisH_last]
      exact fun h => (hne j i h.symm).elim
    | right j =>
      simp only [basisH_last]
      intro h
      exact congrArg (Fin.natAdd _) (slot_strict.injective h)

theorem basisH_det (hs : 0 < s) (hk : k*s ≤ n) (hR : R.Monic)
    (ha : R.natDegree = n-k*s) (p : ℕ) :
    (ladder (basisH n s k p R)).det = (-1 : ℂ)^((s-1)*k) := by
  refine block_columns (a:=n-k*s) _ (basisH_monic hs hR p) ?_
    (basisH_injective hs hR ha p) ?_ ?_
  · intro i
    induction i using Fin.addCases with
    | left j =>
      rw [basisH_first hs hR ha,countH_dim hs hk]
      have h := Nat.mul_lt_mul_of_pos_left j.isLt hs
      rw [show s * (2*k) = 2*(k*s) by ring] at h
      unfold high
      omega
    | right j =>
      rw [basisH_last,countH_dim hs hk]
      exact (slot_info j).1
  · intro i
    rw [basisH_first hs hR ha,Nat.sub_add_cancel hs]
  · intro i j hij
    simp only [basisH_last]
    exact slot_strict hij

end XXZ.Paper93B.String
