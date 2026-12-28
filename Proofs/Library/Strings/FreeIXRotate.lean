import StringsIX.FreeIXTrace
import StringsIX.FreeIXRow

/-! Rotating the cut network yields a product of open thermal rows. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Charge Charge.Grid
def rowsOpen (z : ℝ) (L : ℕ) (p : Param n) :=
  Matrix.trace (Matrix.diagonal (ordinaryWeights L (spinWeight z)) *
    c.highestPass 1 p.1 * direct (fun i => Cut.row (weights c) L (p.2 i)))

theorem opened_equation (z : ℝ) (L : ℕ) (p : Param n) :
    opened c z L p = rowsOpen c z L p := by
  have h := Extra.cut_exchange (Cut.cap (weights c)) L (spinWeight z) (letterM c p.1) (spins (weights c) p.2)
    c.topHeight
  rw [rotated_column,rename_pow,←OpenEnd.move c n,Matrix.submatrix_mul_equiv,rename_trace,rotated_pass] at h
  exact h


#print axioms opened_equation
end XXZ.StringsIX.Highest
end
