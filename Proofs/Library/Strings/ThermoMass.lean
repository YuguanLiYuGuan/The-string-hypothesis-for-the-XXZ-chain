import StringsIX.ThermoSector
import StringsIX.ThermoLaw
import AnnalsGibbs.GibbsProbability

/-! The actual finite-volume law of the number of down spins. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Bethe Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 850000
variable {n : ℕ} {K : Physical n}

theorem range_number (x : Bits n) : numberDown x ∈ range (n+1) := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  unfold numberDown
  calc
    _ ≤ ∑ _ : Fin n, 1 := sum_le_sum (by intros; split <;> simp)
    _ = n := by simp

theorem mass_nonneg (hk : IsSelfAdjoint K) (m : ℕ) : 0 ≤ mass m K := by
  rw [sector_diagonal]
  apply sum_nonneg
  intro x _
  unfold atCount
  split
  · exact diag_nonneg hk x
  · exact le_rfl

theorem mass_total (hk : IsSelfAdjoint K) :
    ∑ m ∈ range (n+1), mass m K = 1 := by
  simp_rw [sector_diagonal]
  rw [sum_comm, ← diag_sum hk]
  refine sum_congr rfl (fun x _ => ?_)
  simp [atCount,range_number x]

theorem mass_ends (b z Δ gL gR φ : ℝ) (periodic : Bool) (n m : ℕ) :
    mass m (exponent b z Δ gL gR φ periodic n) ≤
      cutPrice (bound b z Δ gL gR) * mass m (freeExponent b z Δ n) := by
  have h₀ := exponent_self b z Δ gL gR φ periodic n
  have h₁ := free_self b z Δ n
  have h := relative_bound (half_sq h₀) (half_sq h₁) (partition_pos h₀) (partition_pos h₁)
    (relative_single (boundary_local b z Δ gL gR φ periodic n le_rfl))
  exact compare_mass m h.1

theorem mass_change (b Δ z u : ℝ) (n m : ℕ) :
    mass m (freeExponent b z Δ n) =
    mass m (freeExponent b u Δ n) *
      Real.exp ((z-u)*((m:ℝ)-n/2) + freeLog b u Δ n - freeLog b z Δ n) := by
  rw [sector_shift,sector_shift,mul_assoc,←Real.exp_add]
  congr 2
  ring

#print axioms mass_total
#print axioms mass_ends
#print axioms mass_change
end XXZ.AnnalsGibbs.Gibbs.Bond
end
