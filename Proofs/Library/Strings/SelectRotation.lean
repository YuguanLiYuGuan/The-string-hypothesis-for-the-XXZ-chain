import StringsIX.SelectPowers
import StringsIX.SelectLog

/-! The coordinate on the sine cylinder is exp(-i w). The real
part of -i w is Im w, and the principal logarithms become points
with real part in [-π,π). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

variable {M : ℕ}

def unwind (w : ℂ) := -(w * I)
def rotateCoeff (q : Fin (M+1) → ℂ) (j : Fin (M+1)) := I ^ j.val * q j
def trigonometric (q : Fin (M+1) → ℂ) (w : ℂ) :=
  ∑ j, sin (w/2) ^ j.val * cos (w/2) ^ (M-j.val) * q j

theorem unwind_mul (u : ℂ) : unwind (u*I) = u := by
  rw [unwind,mul_assoc,I_mul_I,mul_neg_one,neg_neg]

theorem mul_unwind (w : ℂ) : unwind w * I = w := by
  rw [unwind,neg_mul,mul_assoc,I_mul_I,mul_neg_one,neg_neg]

theorem rotated_eval (q : Fin (M+1) → ℂ) (u : ℂ) :
    trigonometric q (u*I) = homogeneous (rotateCoeff q) u := by
  unfold trigonometric homogeneous
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show u*I/2 = u/2*I by ring,sin_mul_I,cos_mul_I,mul_pow,rotateCoeff]
  ring

theorem sine_eval (q : Fin (M+1) → ℂ) (w : ℂ) :
    trigonometric q w = homogeneous (rotateCoeff q) (unwind w) := by
  rw [← rotated_eval,mul_unwind]

theorem rotated_ne {q : Fin (M+1) → ℂ} (h : trigonometric q ≠ 0) :
    homogeneous (rotateCoeff q) ≠ 0 := by
  intro he
  apply h
  funext w
  rw [sine_eval,he]
  rfl

def sineSource (u : ℂ) := |u.im| / 2 - Real.log 2

def sineKernel (w u : ℂ) := Real.log ‖sin ((w-u)/2)‖ - sineSource u

theorem rotated_kernel (w u : ℂ) : kernel (unwind w) u = sineKernel w (u*I) := by
  have he : (w-u*I)/2 = ((unwind w-u)/2)*I := by
    rw [div_mul_eq_mul_div,sub_mul,mul_unwind]
  rw [sineKernel,he,sin_mul_I,norm_mul,norm_I,mul_one,kernel,sineSource,source]
  simp

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rotated_eval
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_eval
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rotated_ne
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rotated_kernel
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
