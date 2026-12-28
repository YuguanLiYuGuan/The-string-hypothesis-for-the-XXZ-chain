import StringsIX.SpinImpRows
import StringsIX.SpinImpExp

/-! Constant and linear terms of the physical rows normalized
in the thermal variable β, where λ = 2s(η)β. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
variable {y : ℂ}

def Entire (A : ℂ → Block) := ∀ i j, AnalyticAt ℂ (fun a => A a i j) 0

theorem Entire.mul {A D : ℂ → Block} (ha : Entire A) (hd : Entire D) :
    Entire (fun a => A a * D a) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (ha i k).mul (hd k j)

theorem Entire.trace {A : ℂ → Block} (ha : Entire A) :
    AnalyticAt ℂ (fun a => Matrix.trace (A a)) 0 := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => ha i i

theorem section_entire (W : Q.Weights) (y : ℂ) (j k : Fin d) :
    Entire (fun a => sectionB W y a j k) :=
  fun b c => Differentiable.analyticAt (B_diff W (d-1) y j.val k.val b c) 0

theorem line_entire (W : Q.Weights) (x u : Spins R) (l : List (Fin R)) :
    Entire (fun a => line W a x u l) := by
  induction l with
  | nil => exact fun _ _ => analyticAt_const
  | cons i l ih =>
    have h : Entire (fun a => sectionK W a (x i) (u i)) := fun b c =>
      Differentiable.analyticAt (B_diff W 1 0 (x i).toNat (u i).toNat b c) 0
    exact h.mul ih

theorem shift_zero (W : Q.Weights) : displacement W 0 = 0 := mul_zero _

theorem entire_shift (W : Q.Weights) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun b => f (displacement W b)) 0 := by
  have he : AnalyticAt ℂ f (displacement W 0) := by rwa [shift_zero]
  exact he.comp (f:=displacement W) (analyticAt_const.mul analyticAt_id)

theorem step_shift (W : Q.Weights) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun b => f (displacement W b)) (2*W.s W.η * deriv f 0) 0 := by
  have h : HasDerivAt (displacement W) (2*W.s W.η) 0 := by
    unfold displacement
    simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul (2*W.s W.η)
  have he : HasDerivAt f (deriv f 0) (displacement W 0) := by
    rw [shift_zero]
    exact hf.differentiableAt.hasDerivAt
  rw [mul_comm]
  exact he.comp (0:ℂ) h

theorem ordinary_first (hW : Physical W) (hw : W.s W.η ≠ 0) (hR : 0 < R) :
    FirstOrder (basicRow R W) (ordinaryJ W) := by
  have he (x u : Spins R) := (line_entire W x u (List.finRange R).reverse).trace
  refine ⟨fun x u => entire_shift W (he x u),?_,fun x u => step_shift W (he x u)⟩
  have hn : (List.finRange R).reverse ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp at e
    omega
  ext x u
  change Matrix.trace (line W (displacement W 0) x u (List.finRange R).reverse) = _
  rw [shift_zero,line_trace hW hw x u _ hn,same_all,Matrix.one_apply]
  rfl

theorem extra_first (hW : Physical W) (hw : W.s W.η ≠ 0) (hR : 0 < R) (hy : Good W d y) :
    FirstOrder (extraRow R d W y) (J W y) := by
  have he (x u : Basis R d) : AnalyticAt ℂ (fun a => transfer W y a x u) 0 := by
    simp only [transfer_eq]
    exact ((section_entire W y x.2 u.2).mul (line_entire W x.1 u.1 _)).trace
  refine ⟨fun x u => entire_shift W (he x u),?_,fun x u => step_shift W (he x u)⟩
  ext x u
  rw [extraRow,Matrix.of_apply,shift_zero]
  exact transfer_zero hW hw hy hR x u

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.section_entire
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.line_entire
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.entire_shift
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.step_shift
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.ordinary_first
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.extra_first
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
