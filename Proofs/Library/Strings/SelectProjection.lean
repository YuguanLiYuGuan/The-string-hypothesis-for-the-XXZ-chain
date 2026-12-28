import StringsIX.SelectPairs
import StringsIX.SelectRotation

/-! Finite roots are projected to their exponential coordinates.
In ℂ ⊕ Unit the copy of ℂ stores the coordinate and the extra point
stores infinity. On a cylinder, zero is the other end. In the plane,
zero is an ordinary finite point. These are measurable coordinates.
We do not use the disjoint union topology as a sphere topology. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

abbrev Point := ℂ ⊕ Unit
def infinity : Point := Sum.inr ()
def origin : Point := Sum.inl 0
def project (p : ℂ → ℂ) (u : ℂ) : Point := Sum.inl (exp (p u))

def projectedKernel (p : ℂ → ℂ) (w : ℂ) : Point → ℝ
  | Sum.inl z => if z = 0 then (p w).re / 2 else kernel (p w) (log z)
  | Sum.inr _ => -((p w).re / 2)

def planeKernel (w : ℂ) : Point → ℝ
  | Sum.inl z => rootKernel plane planeSource w z
  | Sum.inr _ => 0

theorem kernel_periodic {u v : ℂ} (he : exp u = exp v) (w : ℂ) :
    kernel w u = kernel w v := by
  have hr : u.re = v.re := by
    have hh := congrArg norm he
    rwa [norm_exp,norm_exp,Real.exp_eq_exp] at hh
  have hh : ‖exp w - exp u‖ = ‖exp w - exp v‖ := by rw [he]
  rw [difference,difference w v,norm_mul,norm_mul,norm_mul,norm_mul,
      norm_exp,norm_exp,div_ofNat_re,div_ofNat_re,add_re,add_re,hr] at hh
  have hn : ‖(2:ℂ)‖ * Real.exp ((w.re + v.re) / 2) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr two_ne_zero) (Real.exp_pos _).ne'
  have hs := mul_left_cancel₀ hn hh
  rw [kernel,kernel,hs,source,source,hr]

theorem project_eval (p : ℂ → ℂ) (w u : ℂ) :
    projectedKernel p w (project p u) = kernel (p w) (p u) := by
  rw [project,projectedKernel,ite_eq_right (exp_ne_zero _)]
  exact kernel_periodic (exp_log (exp_ne_zero _)) _

theorem project_sine (w u : ℂ) :
    projectedKernel unwind w (project unwind u) = sineKernel w u := by
  rw [project_eval,rotated_kernel,mul_unwind]

theorem project_zero (p : ℂ → ℂ) (w : ℂ) :
    projectedKernel p w origin = (p w).re / 2 := by simp [origin,projectedKernel]

theorem project_infinity (p : ℂ → ℂ) (w : ℂ) :
    projectedKernel p w infinity = -((p w).re / 2) := rfl

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.kernel_periodic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.project_eval
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.project_sine
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.project_zero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.project_infinity
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
