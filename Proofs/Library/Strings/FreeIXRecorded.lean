import StringsIX.FreeIXRotate
import StringsIX.FreeIXPhysical

/-! Compute the cut-network derivative before the temperature expansion. -/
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
namespace OpenEnd
variable {c} {z : ℝ} {L : ℕ}


def record (c : Resonance.Model) (z : ℝ) (L : ℕ) (b : Variables n) :=
  Extra.recorded (tilt L z) (Cut.row (weights c) L) b

theorem step (c : Resonance.Model) (hL : 0 < L) :
    FirstOrder (Cut.row (weights c) L) (Cut.gen (Real.cos c.t) L) := by
  apply Cut.first (shift_physical c) (shift_nonzero c) _ hL
  change cosh (I * c.t) = (Real.cos c.t : ℂ)
  rw [mul_comm,cosh_mul_I,ofReal_cos]

theorem start (c : Resonance.Model) (z : ℝ) (L : ℕ) (b : Variables n) :
    opened c z L (0,b) = record c z L b := by
  rw [opened_equation,rowsOpen]
  simp only [highestPass_start,mul_one]
  rfl

theorem slope (c : Resonance.Model) (z : ℝ) (L : ℕ) (b : Variables n) :
    HasDerivAt (fun y => opened c z L (y,b))
      (Extra.recorded (tilt L z * c.returnOp false 1) (Cut.row (weights c) L) b) 0 := by
  simp only [opened_equation,rowsOpen,Extra.recorded]
  let P := direct (fun i => Cut.row (weights c) L (b i))
  have tr (T : Square (Spins L) ℂ) : Matrix.trace (tilt L z * T * P) =
      Matrix.trace (P * tilt L z * T) := by rw [trace_mul_comm,Matrix.mul_assoc]
  change HasDerivAt (fun y => Matrix.trace (tilt L z * c.highestPass 1 y * P))
    (Matrix.trace (tilt L z * c.returnOp false 1 * P)) 0
  simp only [tr]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun y _ =>
      (c.highestPass_deriv 1 y x).const_mul ((P * tilt L z) x y)))

theorem in_slit (c : Resonance.Model) (z : ℝ) (hL : n < L) :
    record c z L (0 : Variables n) ∈ slitPlane := by
  have he : record c z L (0 : Variables n) =
      basicPartition L (weights c) z (0 : Variables n) := by
    simp only [record,Extra.recorded,basicPartition,rows,weighted,Pi.zero_apply,
      (step c (Nat.lt_of_le_of_lt (Nat.zero_le n) hL)).zero,
      (ordinary_first (shift_physical c) (shift_nonzero c) (Nat.lt_of_le_of_lt (Nat.zero_le n) hL)).zero]
    rfl
  rw [he]
  exact Highest.in_slit c z hL

theorem first (c : Resonance.Model) (z : ℝ) (hL : n < L) :
    Projected.leading (fun p : Param n => log (opened c z L p)) =ᶠ[𝓝 0]
      fun b => Extra.recorded (tilt L z * c.returnOp false 1) (Cut.row (weights c) L) b /
        record c z L b := by
  have h := (Extra.same (step c (Nat.lt_of_le_of_lt (Nat.zero_le n) hL)) (tilt L z) n).left
  filter_upwards [h.continuousAt.eventually (isOpen_slitPlane.eventually_mem
    (in_slit c z hL))] with b hb
  have h' : opened c z L (0,b) ∈ slitPlane := by rw [start]; exact hb
  simpa only [Projected.leading,start] using ((slope c z L b).clog h').deriv

#print axioms step
#print axioms start
#print axioms slope
#print axioms in_slit
#print axioms first
end OpenEnd
end XXZ.StringsIX.Highest
end
