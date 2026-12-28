import StringsIX.ThermoWords
import StringsIX.ThermoSector

/-! Real Gibbs weights of spin words in the untwisted chain with free ends.
Both bounds at each cut follow from the existing half-exponential estimates
as in AnnalsGibbs.MedianCompare.splice_compare. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bethe XXZ.StringsIX.Thermo
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000
variable (b Δ z : ℝ) {i j n : ℕ} {C : ℝ}

def spinLaw (b Δ z : ℝ) : Law := fun n => diagProb (freeExponent b z Δ n)
def moment (x : Word n) := (numberDown x:ℝ) - n/2

theorem law_cost (hc : 16*size b z Δ ≤ C) (x : Word i) (y : Word j) :
    spinLaw b Δ z i x * spinLaw b Δ z j y ≤ cutPrice C * spinLaw b Δ z (i+j) (Fin.append x y) ∧
    spinLaw b Δ z (i+j) (Fin.append x y) ≤ cutPrice C * (spinLaw b Δ z i x * spinLaw b Δ z j y) := by
  let K := freeExponent b z Δ
  let Y := join false (state (K i)) (state (K j))
  let v := Fin.append x y
  have h₀ := free_self b z Δ (i+j)
  have h₁ := split_self b z Δ false i j
  have h := relative_bound (half_sq h₀) (half_sq h₁) (partition_pos h₀) (partition_pos h₁)
    (relative_single (free_cut b z Δ false i j hc))
  rw [exp_split,join_normalized _ _ _ (free_self b z Δ i).exp_nonneg] at h
  have hq : (Y v v).re = spinLaw b Δ z i x * spinLaw b Δ z j y := by
    have hi := (Complex.nonneg_iff.mp ((state_pos (free_self b z Δ i)).posSemidef.diag_nonneg
      (i:=x))).2
    have h₁' : first false i j v = x := by funext a; exact Fin.append_left x y a
    have h₂' : last false i j v = y := by funext a; exact Fin.append_right x y a
    simp [Y,join,spinLaw,diagProb,Complex.mul_re,h₁',h₂',K,hi.symm]
  rw [← hq]
  exact ⟨diagonal_bound h.2 v,diagonal_bound h.1 v⟩

theorem law_control (hc : 16*size b z Δ ≤ C) :
    Control (spinLaw b Δ z) (cutPrice C) where
  pos := by unfold cutPrice; positivity
  nonneg n := diag_nonneg (free_self _ _ _ _)
  total n := diag_sum (free_self _ _ _ _)
  lo x y := (law_cost b Δ z hc x y).1
  hi x y := (law_cost b Δ z hc x y).2

theorem prob_formula (x : Word n) :
    spinLaw b Δ z n x = (NormedSpace.exp (freeExponent b 0 Δ n) x x).re *
      Real.exp (z*moment x-freeLog b z Δ n) := by
  rw [spinLaw,diagProb,state_diagonal_re,free_shift_diagonal b z Δ x,freeLog,
    Real.exp_sub,Real.exp_log (partition_pos (free_self _ _ _ _)),moment]
  ring

theorem prob_pos (n : ℕ) (x : Word n) : 0 < spinLaw b Δ z n x := by
  obtain ⟨A,_,h⟩ := free_diagonal b Δ
  rw [prob_formula]
  exact mul_pos ((Real.exp_pos _).trans_le (h n x 0).1) (Real.exp_pos _)

theorem prob_change (z' : ℝ) (x : Word n) :
    spinLaw b Δ z' n x = spinLaw b Δ z n x *
      Real.exp ((z'-z)*moment x-freeLog b z' Δ n+freeLog b z Δ n) := by
  rw [prob_formula,prob_formula,mul_assoc,← Real.exp_add]
  congr 2
  ring

#print axioms law_control
#print axioms prob_pos
#print axioms prob_change
end XXZ.AnnalsGibbs.Gibbs.Bond
end
