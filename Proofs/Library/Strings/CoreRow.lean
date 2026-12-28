import StringsIX.CoreShift
import AnnalsGibbs.ShiftResult

/-! Identification of the normalized submatrix on all interior
auxiliary indices, including the zero-spin matrix at s = 2. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

namespace Gauge

theorem row_run (m : ℕ) (η v : ℂ) (w : List Letter) :
    run (normalized m η v) w =
      (sinh v)⁻¹ ^ w.length • run (fun x => block m η (v+η) x.1 x.2) w := by
  induction w with
  | nil => simp [run_nil]
  | cons x w ih =>
    rw [run_cons,ih,run_cons,List.length_cons,pow_succ',normalized,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem last_letters (η v : ℂ) (π : Equiv.Perm (Fin n))
    (i j : Fin (m+1)) (x y : Bits n) :
    Reorder.lastPass m η v π i j x y =
      run (normalized m η v) (letters π x y) i j := by
  rw [Reorder.lastPass,Matrix.smul_apply,row_entry,row_run,letters_length,
    Matrix.smul_apply,inv_pow,run,letters,List.map_reverse,List.map_ofFn]
  rfl

theorem last_plus (η v : ℂ) (π : Equiv.Perm (Fin n)) (q : ℕ)
    (i j : Fin (m+1)) :
    Reorder.lastPass m η (v+q*(Real.pi:ℂ)*I) π i j =
      (sign q^i.val / sign q^j.val) • Reorder.lastPass m η v π i j := by
  ext x y
  rw [Matrix.smul_apply,smul_eq_mul,last_letters,last_letters]
  have h := congrArg (fun A => A i j)
    (conjugate_run (m:=m) η v q (letters π x y))
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  have hn : sign q^j.val ≠ 0 := by simp [sign]
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  exact h
end Gauge

def coreRow (c : Model) (π : Equiv.Perm (Fin n)) (i j : c.Core) : Physical n :=
  Matrix.of fun x y => run c.midBlock (letters π x y) i j

theorem core_to_row (hp : c.p.Coprime c.s)
    (π : Equiv.Perm (Fin n)) (i j : c.Core) :
    c.coreRow π i j = (c.midWeight i / c.midWeight j) •
      Reorder.lastPass (c.s-2) (c.eta 0) (c.w/2) π i j := by
  ext x y
  rw [coreRow,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Gauge.last_letters,
    div_mul_eq_mul_div,c.interior_similarity hp]
  rfl

#print axioms Gauge.last_letters
#print axioms Gauge.last_plus
#print axioms core_to_row
end XXZ.StringsIX.Resonance.Model
end
