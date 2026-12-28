import Chrono
import WordWeight

/-! As in `hopTerm`, the initial configuration is the column y and the
final configuration is the row x. Each hop contributes |b| here. The
sign of b is restored at fixed order before taking the trace. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {L k : ℕ}

def openCharge (b Δ z : ℝ) (x y : Bits L) (a : Fin k → Fin L × Bool)
    (t : Fin k → ℝ) : ℝ≥0∞ :=
  if HopChain x y (Batch.word a t) then
    ENNReal.ofReal (|b| ^ k * Real.exp (∫ u in Icc (0:ℝ) 1,
      diagonalEnergy b z Δ (track y (Batch.word a t) u)))
  else 0

def openGrade (b z Δ : ℝ) (k : ℕ) (x y : Bits L) : ℝ≥0∞ :=
  ∑ a : Fin k → Fin L × Bool,
    ∫⁻ t in EventTimes.ordered (· < ·), openCharge b Δ z x y a t

end XXZ.AnnalsGibbs.Original
