import StringsIX.ReturnIXTrace

/-! The periodic coefficient is constant. In the open trace the
derivative may be on either pass or on the boundary factor.
Only that last derivative contributes an identity matrix here. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)

theorem sectorPart_add (X Y : c.Full) :
    c.sectorPart (X+Y) = c.sectorPart X + c.sectorPart Y := rfl

theorem sectorPart_one : c.sectorPart 1 = 1 :=
  Matrix.submatrix_one c.wordAt fun _ _ h =>
    (Q.Generic.sectorEquiv c.L c.N).injective (Subtype.ext h)

theorem sectorPart_sum {ι : Type} (s : Finset ι) (T : ι → c.Full) :
    c.sectorPart (∑ i ∈ s, T i) = ∑ i ∈ s, c.sectorPart (T i) := by
  ext x y
  simp only [sectorPart_apply,Matrix.sum_apply]

theorem sector_deriv_sum {ι : Type} [Fintype ι] (A : ι → ℂ → c.Full)
    (h : ∀ i x y, AnalyticAt ℂ (fun z => A i z x y) 0) :
    c.sectorPart (derivM (fun z => ∑ i, A i z)) =
      ∑ i, c.sectorPart (derivM (A i)) := by
  rw [← c.sectorPart_sum]
  congr 1
  ext x y
  simp only [derivM,Matrix.sum_apply]
  exact (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (h i x y).differentiableAt.hasDerivAt)).deriv

theorem perTerm_deriv (i : c.Height) :
    derivM (c.perTerm i) = c.twistCoeff i • derivM (c.forward i i) := by
  ext x y
  exact ((c.diff_pass 1 i i x y).hasDerivAt.const_mul (c.twistCoeff i)).deriv

theorem opTerm_deriv (i j : c.Height) :
    derivM (c.opTerm (i,j)) =
      deriv (c.mobile i j) 0 • (c.backward i j 0 * c.forward j i 0) +
      c.mobile i j 0 • (derivM (c.backward i j) * c.forward j i 0 +
        c.backward i j 0 * derivM (c.forward j i)) := by
  ext x y
  exact ((c.a_mobile i j).differentiableAt.hasDerivAt.mul
    (Returns.mul_deriv (A:=c.backward i j) (B:=c.forward j i)
      (c.diff_pass Fin.revPerm i j) (c.diff_pass 1 j i) x y)).deriv

def reflectedSum (a : Bool) : c.Mat :=
  c.sectorPart (c.returnOp a (Fin.revPerm (n:=c.L)))
def directSum (a : Bool) : c.Mat :=
  c.sectorPart (c.returnOp a (1 : Equiv.Perm (Fin c.L)))
def endSlope (a : Bool) := deriv (c.mobile (c.terminal a) (c.terminal a)) 0

theorem perTerm_end (hp : c.per) (a : Bool) :
    c.sectorPart (derivM (c.perTerm (c.terminal a))) =
      c.endWeight a • c.directSum a := by
  rw [perTerm_deriv,sectorPart_smul,directSum,← c.pass_returns,c.D_right,
    ← c.twist_weight hp,smul_smul,mul_assoc,c.endSign_sq,mul_one]
  rfl

theorem opTerm_end (hp : c.per = false) (a : Bool) :
    c.sectorPart (derivM (c.opTerm (c.terminal a,c.terminal a))) =
      c.endSlope a • (1:c.Mat) + c.endWeight a • (c.reflectedSum a + c.directSum a) := by
  rw [opTerm_deriv,c.mobile_end hp,forward,backward,c.endpoint_pass,c.endpoint_pass,
    c.diagonalD_sq,c.sectorPart_add,c.sectorPart_smul,c.sectorPart_one,c.sectorPart_smul,
    c.sectorPart_add,c.pass_returns,c.D_left,directSum,← c.pass_returns a 1,c.D_right]
  rfl

theorem pass_mixed (π : Equiv.Perm (Fin c.L)) (a : Bool) :
    c.normPass π (c.terminal a) (c.terminal (!a)) 0 = 0 := by
  rw [c.pass_start,Matrix.one_apply_ne (c.terminal_ne a).symm,zero_smul]

theorem opTerm_mixed (a : Bool) :
    derivM (c.opTerm (c.terminal a,c.terminal (!a))) = 0 := by
  have hf := c.pass_mixed 1 (!a)
  rw [Bool.not_not] at hf
  rw [opTerm_deriv,backward,forward,hf,c.pass_mixed,mul_zero,mul_zero,zero_mul,
    add_zero,smul_zero,smul_zero,add_zero]

#print axioms XXZ.StringsIX.Resonance.Model.sector_deriv_sum
#print axioms XXZ.StringsIX.Resonance.Model.perTerm_deriv
#print axioms XXZ.StringsIX.Resonance.Model.opTerm_deriv
#print axioms XXZ.StringsIX.Resonance.Model.perTerm_end
#print axioms XXZ.StringsIX.Resonance.Model.opTerm_end
#print axioms XXZ.StringsIX.Resonance.Model.opTerm_mixed
end XXZ.StringsIX.Resonance.Model
end
