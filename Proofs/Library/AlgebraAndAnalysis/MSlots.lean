import XXZ.Paper93BMColumns
import XXZ.PhaseThreeChartSlots

/-! The printed order in 93B, §3, lines 302–307.
The complementary monomials have the same indices as Limit.hVar. -/
noncomputable section
open Polynomial Matrix Equiv Finset
namespace XXZ.Paper93B.String
open Step60.Fusion Step61 Step61.Chart
variable {s n p k a b r N : ℕ} {R : ℂ[X]}
set_option maxHeartbeats 650000
abbrev countH (n s k : ℕ) := (Limit.slots n s k).card

def slotPow (n s k : ℕ) (i : Fin (countH n s k)) : ℕ :=
  ((Limit.slots n s k).orderIsoOfFin rfl i).val

def basisH (n s k p : ℕ) (R : ℂ[X]) :
    Fin (2*k+countH n s k) → ℂ[X] :=
  Fin.addCases (fun j : Fin (2*k) => R*(orbitLambda s p)^j.val)
    (fun i => X^(slotPow n s k i))

theorem slot_strict : StrictMono (slotPow n s k) := by
  intro i j hij
  exact ((Limit.slots n s k).orderIsoOfFin rfl).strictMono hij

theorem slot_info (i : Fin (countH n s k)) :
    slotPow n s k i < high n s k ∧ slotPow n s k i ∉ Limit.gaps (n-k*s) s k := by
  have h : slotPow n s k i ∈ Limit.slots n s k :=
    ((Limit.slots n s k).orderIsoOfFin rfl i).property
  exact ⟨mem_range.mp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

theorem basisH_first (hs : 0 < s) (hR : R.Monic) (ha : R.natDegree = n-k*s)
    (p : ℕ) (i : Fin (2*k)) :
    (basisH n s k p R (Fin.castAdd (countH n s k) i)).natDegree = n-k*s+s*i.val := by
  simp only [basisH,Fin.addCases_left]
  rw [natDegree_mul hR.ne_zero ((lambda_monic hs p).pow i.val).ne_zero,ha,
      natDegree_pow,lambda_deg,Nat.mul_comm i.val s]

theorem basisH_last (p : ℕ) (R : ℂ[X]) (j : Fin (countH n s k)) :
    (basisH n s k p R (Fin.natAdd (2*k) j)).natDegree = slotPow n s k j := by
  simp only [basisH,Fin.addCases_right,natDegree_X_pow]

theorem basisH_monic (hs : 0 < s) (hR : R.Monic) (p : ℕ)
    (i : Fin (2*k+countH n s k)) : (basisH n s k p R i).Monic := by
  induction i using Fin.addCases with
  | left i =>
    rw [basisH,Fin.addCases_left]
    exact hR.mul ((lambda_monic hs p).pow i.val)
  | right i =>
    rw [basisH,Fin.addCases_right]
    exact monic_X_pow _

theorem countH_dim (hs : 0 < s) (hk : k*s ≤ n) :
    2*k+countH n s k = high n s k := by
  have h := Limit.slots_card hs hk
  unfold high countH
  omega

end XXZ.Paper93B.String
