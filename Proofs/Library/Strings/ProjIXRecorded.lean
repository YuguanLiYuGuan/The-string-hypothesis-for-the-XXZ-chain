import StringsIX.ProjIXRotate
import StringsIX.ProjIXDirection
import StringsIX.ProjIXSeam
import StringsIX.CumulIXTrace

/-! Differentiate the exact trace equality in the highest weight.
The remaining temperature shifts have the coefficients of the ordinary
periodic exponential with one return operator. -/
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
variable {c} {z : ℝ} {L : ℕ}


def tilt (L : ℕ) (z : ℝ) := Matrix.diagonal (ordinaryWeights L (spinWeight z))

theorem start (c : Resonance.Model) (z : ℝ) (L : ℕ) (b : Variables n) :
    inserted c z L (0,b) = basicPartition L (weights c) z b := by
  rw [trace_equation,rowsInserted]
  simp only [highestPass_start,mul_one]
  rfl

theorem slope (c : Resonance.Model) (z : ℝ) (L : ℕ) (b : Variables n) :
    HasDerivAt (fun y => inserted c z L (y,b))
      (Extra.recorded (tilt L z * c.returnOp false 1) (basicRow L (weights c)) b) 0 := by
  simp only [trace_equation,rowsInserted,Extra.recorded]
  let P := direct (fun i => basicRow L (weights c) (b i))
  have tr (T : Square (Spins L) ℂ) : Matrix.trace (tilt L z * T * P) =
      Matrix.trace (P * tilt L z * T) := by rw [trace_mul_comm,Matrix.mul_assoc]
  change HasDerivAt (fun y => Matrix.trace (tilt L z * c.highestPass 1 y * P))
    (Matrix.trace (tilt L z * c.returnOp false 1 * P)) 0
  simp only [tr]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun y _ =>
      (c.highestPass_deriv 1 y x).const_mul ((P * tilt L z) x y)))

theorem in_slit (c : Resonance.Model) (z : ℝ) (hL : n < L) :
    basicPartition L (weights c) z (0 : Variables n) ∈ slitPlane := by
  have hh := Cumulant.value (Cumulant.spin_same (shift_physical c) (shift_nonzero c) z hL)
  rw [Cumulant.leading_zero,← Complex.ofReal_pow] at hh
  rw [hh]
  exact Cumulant.positive_slit (pow_pos (Cumulant.spinSum_pos z) _)

theorem first (c : Resonance.Model) (z : ℝ) (hL : n < L) :
    Projected.leading (fun p : Param n => log (inserted c z L p)) =ᶠ[𝓝 0]
      fun b => Extra.recorded (tilt L z * c.returnOp false 1) (basicRow L (weights c)) b /
        basicPartition L (weights c) z b := by
  have h := (Cumulant.spin_same (shift_physical c) (shift_nonzero c) z hL).left
  filter_upwards [h.continuousAt.eventually (isOpen_slitPlane.eventually_mem
    (in_slit c z hL))] with b hb
  have h' : inserted c z L (0,b) ∈ slitPlane := by rw [start]; exact hb
  simpa only [Projected.leading,start] using ((slope c z L b).clog h').deriv

#print axioms start
#print axioms slope
#print axioms in_slit
#print axioms first
end XXZ.StringsIX.Highest
end
