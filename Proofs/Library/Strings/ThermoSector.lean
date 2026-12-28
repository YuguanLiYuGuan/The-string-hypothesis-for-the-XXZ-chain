import AnnalsGibbs.MedianFieldBound
import StringsIX.ThermoCut

/-! The canonical trace at finite L and its relation to the tilted mass.
The sector projection is on the original spin Hilbert space. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bethe
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {n : ℕ} {C : ℝ} {K H : Physical n}

def sectorZ (m : ℕ) (K : Physical n) :=
  (sector n m * NormedSpace.exp K * (sector n m)ᴴ).trace.re

theorem sector_order (m : ℕ) (hK : IsSelfAdjoint K) (hH : IsSelfAdjoint H)
    (h : LocalCut K H C) :
    sectorZ m H ≤ Real.exp (uniformCost C) * sectorZ m K ∧
    sectorZ m K ≤ Real.exp (uniformCost C) * sectorZ m H := by
  obtain ⟨F,G,hf,hg,hf',hg'⟩ := relative_single h
  have p := factor_bound hf hf'
  have q := factor_bound hg hg'
  rw [half_sq hK,half_sq hH,← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(uniformCost C/2) = uniformCost C by push_cast; ring] at p q
  exact ⟨compare_mass m p,compare_mass m q⟩

theorem sector_diag (m : ℕ) (K : Physical n) :
    sectorZ m K = ∑ x : Bits n, if numberDown x = m then (NormedSpace.exp K x x).re else 0 := by
  rw [sectorZ,sector_star,trace_mul_comm,← Matrix.mul_assoc,sector_sq]
  simp only [sector,Matrix.trace,diag_apply,diagonal_mul,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem sector_shift (m : ℕ) (b Δ z : ℝ) (n : ℕ) :
    mass m (freeExponent b z Δ n) =
      sectorZ m (freeExponent b 0 Δ n) *
      Real.exp (z*((m:ℝ)-n/2)-freeLog b z Δ n) := by
  rw [sector_diagonal,sector_diag,sum_mul,freeLog,Real.exp_sub,
      Real.exp_log (partition_pos (free_self _ _ _ _))]
  refine sum_congr rfl fun x _ => ?_
  unfold atCount diagProb
  split
  · rename_i h
    rw [state_diagonal_re,free_shift_diagonal,h]
    ring
  · simp

theorem mass_upper (m : ℕ) (h : IsSelfAdjoint K) : mass m K ≤ 1 := by
  rw [sector_diagonal,← diag_sum h]
  refine sum_le_sum fun x _ => ?_
  unfold atCount
  split
  · exact le_rfl
  · exact diag_nonneg h x

theorem tilt_expectation (b Δ z : ℝ) (L : ℕ) :
    ∑ x : Bits L, (NormedSpace.exp (freeExponent b 0 Δ L) x x).re *
      Real.exp (z*((numberDown x:ℝ)-L/2)-freeLog b z Δ L) = 1 := by
  rw [← diag_sum (free_self b z Δ L)]
  refine sum_congr rfl fun x _ => ?_
  rw [diagProb,state_diagonal_re,free_shift_diagonal b z Δ x,freeLog,Real.exp_sub,
      Real.exp_log (partition_pos (free_self _ _ _ _))]
  ring

#print axioms sector_order
#print axioms sector_shift
#print axioms tilt_expectation
end XXZ.AnnalsGibbs.Gibbs.Bond
end
