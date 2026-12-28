import StringsIX.CorePoint
import StringsIX.ReturnIXIdentify

/-! Normalize each site of the lower fused term by the same moving
square root as the upper term. At zero displacement this gives the
last pass from CoreRow. Its relation to the interior row involves
only the ratio of two nonzero diagonal entries, for any length and
any permutation. The formulas include the one-dimensional case. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n : ℕ}

def lowerArg (κ : ℂ) := (c.w-κ)/2 + c.eta κ

def lowerBlock (xy : Letter) (κ : ℂ) : EndSpace (c.s-2) :=
  (c.scale κ)⁻¹ • block (c.s-2) (c.eta κ) (c.lowerArg κ) xy.1 xy.2

def lowerPass (π : Equiv.Perm (Fin n)) (i j : c.Core) (κ : ℂ) : Product.Physical n :=
  (c.scale κ ^ n)⁻¹ • Pass.row (c.s-2) (c.eta κ) (c.lowerArg κ) π i j

theorem lowerArg_arc (r : ℝ) :
    c.lowerArg (c.arc r) = (c.ends r).u (c.x (-c.arc r)) 1 := by
  rw [lowerArg,c.eta_arc,Ends.u,x,Nat.cast_one,one_mul,sub_eq_add_neg]
  rfl

theorem lowerArg_zero : c.lowerArg 0 = c.w/2 + c.eta 0 := by
  rw [lowerArg,sub_zero]

theorem lowerBlock_zero (xy : Letter) :
    c.lowerBlock xy 0 = Gauge.normalized (c.s-2) (c.eta 0) (c.w/2) xy := by
  rw [lowerBlock,scale_zero,lowerArg_zero]
  rfl

theorem lower_scale (κ : ℂ) (w : List Letter) :
    run (fun xy => c.lowerBlock xy κ) w = (c.scale κ)⁻¹ ^ w.length •
      run (fun xy => block (c.s-2) (c.eta κ) (c.lowerArg κ) xy.1 xy.2) w := by
  induction w with
  | nil => simp [run_nil]
  | cons x w ih =>
    rw [run_cons,ih,run_cons,List.length_cons,pow_succ',lowerBlock,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem lower_entry (π : Equiv.Perm (Fin n)) (i j : c.Core) (κ : ℂ) (x y : Bits n) :
    c.lowerPass π i j κ x y =
      run (fun xy => c.lowerBlock xy κ) (letters π x y) i j := by
  rw [lowerPass,Matrix.smul_apply,c.lower_scale,letters_length,inv_pow,Matrix.smul_apply,
    Pass.row_entry,run,letters,List.map_reverse,List.map_ofFn]
  rfl

theorem a_lowerBlock (xy : Letter) (i j : c.Core) :
    AnalyticAt ℂ (fun κ => c.lowerBlock xy κ i j) 0 := by
  have h : AnalyticAt ℂ (fun κ =>
      block (c.s-2) (c.eta κ) (c.lowerArg κ) xy.1 xy.2 i j) 0 := by
    simp only [block,Spin.L,Matrix.of_apply,Spin.S,Spin.p,lowerArg,eta]
    fun_prop
  exact (c.a_scale.inv (by rw [scale_zero]; exact c.bulk_ne)).mul h

theorem diff_lowerBlock (xy : Letter) (i j : c.Core) :
    DifferentiableAt ℂ (fun κ => c.lowerBlock xy κ i j) 0 :=
  (c.a_lowerBlock xy i j).differentiableAt

theorem a_lowerRun (w : List Letter) (i j : c.Core) :
    AnalyticAt ℂ (fun κ => run (fun xy => c.lowerBlock xy κ) w i j) 0 := by
  induction w generalizing i j with
  | nil => exact analyticAt_const
  | cons x w ih =>
    simp only [run_cons,Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (c.a_lowerBlock x i k).mul (ih k j)

theorem a_lowerPass (π : Equiv.Perm (Fin n)) (i j : c.Core) (x y : Bits n) :
    AnalyticAt ℂ (fun κ => c.lowerPass π i j κ x y) 0 := by
  simp only [c.lower_entry]
  exact c.a_lowerRun _ i j

theorem diff_lower (π : Equiv.Perm (Fin n)) (i j : c.Core) (x y : Bits n) :
    DifferentiableAt ℂ (fun κ => c.lowerPass π i j κ x y) 0 :=
  (c.a_lowerPass π i j x y).differentiableAt

theorem lower_last (π : Equiv.Perm (Fin n)) (i j : c.Core) :
    c.lowerPass π i j 0 =
      Inversion.Reorder.lastPass (c.s-2) (c.eta 0) (c.w/2) π i j := by
  rw [lowerPass,scale_zero,lowerArg_zero]
  rfl

theorem lower_zero (hp : c.p.Coprime c.s) (π : Equiv.Perm (Fin n)) (i j : c.Core) :
    c.lowerPass π i j 0 = (c.midWeight j / c.midWeight i) • c.coreRow π i j := by
  have hi := c.midWeight_ne hp i
  have hj := c.midWeight_ne hp j
  rw [c.lower_last,core_to_row hp,smul_smul,
    show (c.midWeight j / c.midWeight i)*(c.midWeight i / c.midWeight j) = 1 by field_simp,
    one_smul]

theorem lower_diagonal (hp : c.p.Coprime c.s) (π : Equiv.Perm (Fin n)) (i : c.Core) :
    c.lowerPass π i i 0 = c.coreRow π i i := by
  rw [c.lower_zero hp,div_self (c.midWeight_ne hp i),one_smul]

theorem lower_product (hp : c.p.Coprime c.s) (π σ : Equiv.Perm (Fin n)) (i j : c.Core) :
    c.lowerPass π i j 0 * c.lowerPass σ j i 0 = c.coreRow π i j * c.coreRow σ j i := by
  have hi := c.midWeight_ne hp i
  have hj := c.midWeight_ne hp j
  rw [c.lower_zero hp,c.lower_zero hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show (c.midWeight j / c.midWeight i)*(c.midWeight i / c.midWeight j) = 1 by field_simp,
    one_smul]

#print axioms XXZ.StringsIX.Resonance.Model.lower_entry
#print axioms XXZ.StringsIX.Resonance.Model.a_lowerBlock
#print axioms XXZ.StringsIX.Resonance.Model.a_lowerRun
#print axioms XXZ.StringsIX.Resonance.Model.diff_lower
#print axioms XXZ.StringsIX.Resonance.Model.lower_zero
#print axioms XXZ.StringsIX.Resonance.Model.lower_product
end XXZ.StringsIX.Resonance.Model
end
