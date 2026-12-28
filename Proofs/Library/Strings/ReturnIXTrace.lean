import StringsIX.ReturnIXBoundary
import StringsIX.ReturnIXScale
import StringsIX.ReturnIXOperator

/-! The normalized auxiliary trace and the lower fused term in M.
Keep the two open auxiliary indices independent, including the
terms where exactly one of the passes starts at an endpoint. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns

def mobile (i j : c.Height) (κ : ℂ) := c.movingWeight i j κ / c.capRoot κ

theorem a_mobile (i j : c.Height) : AnalyticAt ℂ (c.mobile i j) 0 :=
  (c.a_movingWeight i j).div c.a_capRoot (by rw [c.capRoot_zero]; exact c.cap_ne)

theorem open_cap (hp : c.per = false) : c.cap 0 = c.ends₀.coeff c.v₀ 0 := by
  have hu : c.u 0 0 = c.v₀ := by simp [u,v₀]
  have hb := c.B_at c.t
  rw [arc_zero] at hb
  simp only [cap,hp,Bool.false_eq_true,ite_false,hu,Prod.fst_zero,hb,Ends.coeff,
    Ends.r,Finset.range_zero,Finset.prod_empty,one_mul,Ends.u_zero]

theorem mobile_end (hp : c.per = false) (a : Bool) :
    c.mobile (c.terminal a) (c.terminal a) 0 = c.endWeight a := by
  rw [mobile,c.movingWeight_zero,c.capRoot_zero,c.open_cap hp]
  exact c.open_weight hp a

def forward := c.normPass (1 : Equiv.Perm (Fin c.L))
def backward := c.normPass (Fin.revPerm (n:=c.L))

def perTerm (i : c.Height) (κ : ℂ) := c.twistCoeff i • c.forward i i κ
def opTerm (ij : c.Height × c.Height) (κ : ℂ) :=
  c.mobile ij.1 ij.2 κ • (c.backward ij.1 ij.2 κ * c.forward ij.2 ij.1 κ)

def traceD (κ : ℂ) : c.Full :=
  if c.per then ∑ i, c.perTerm i κ else ∑ ij, c.opTerm ij κ

def cutC (κ : ℂ) := (c.leading κ)⁻¹ • c.fused (κ,-κ) 1 (c.s-1)

theorem a_run (w : List Letter) (i j : c.Height) :
    AnalyticAt ℂ (fun κ => Returns.product c.localBlock w κ i j) 0 := by
  induction w generalizing i j with
  | nil => exact analyticAt_const
  | cons x w ih =>
    simp only [Returns.product,run_cons,Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (c.a_local x i k).mul (ih k j)

theorem a_pass {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : c.Height) (x y : Bits n) :
    AnalyticAt ℂ (fun κ => c.normPass π i j κ x y) 0 := by
  simp only [c.pass_entry]
  exact c.a_run _ i j

theorem a_perTerm (i : c.Height) (x y : Bits c.L) :
    AnalyticAt ℂ (fun κ => c.perTerm i κ x y) 0 :=
  analyticAt_const.mul (c.a_pass 1 i i x y)

theorem a_opTerm (ij : c.Height × c.Height) (x y : Bits c.L) :
    AnalyticAt ℂ (fun κ => c.opTerm ij κ x y) 0 :=
  (c.a_mobile ij.1 ij.2).mul (Finset.analyticAt_fun_sum _ fun u _ =>
    (c.a_pass Fin.revPerm ij.1 ij.2 x u).mul (c.a_pass 1 ij.2 ij.1 u y))

theorem a_traceD (x y : Bits c.L) : AnalyticAt ℂ (fun κ => c.traceD κ x y) 0 := by
  cases h : c.per
  · simp only [traceD,h,Bool.false_eq_true,ite_false,Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun ij _ => c.a_opTerm ij x y
  simp only [traceD,h,ite_true,Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => c.a_perTerm i x y

theorem a_cutC (l m : c.Site) : AnalyticAt ℂ (fun κ => c.cutC κ l m) 0 :=
  (c.a_leading.inv c.leading_ne).mul
    ((c.a_fused 1 (c.s-1) l m).comp_of_eq (f:=fun z : ℂ => (z,-z)) (by fun_prop) (by simp))

#print axioms XXZ.StringsIX.Resonance.Model.mobile_end
#print axioms XXZ.StringsIX.Resonance.Model.a_pass
#print axioms XXZ.StringsIX.Resonance.Model.a_traceD
#print axioms XXZ.StringsIX.Resonance.Model.a_cutC
end XXZ.StringsIX.Resonance.Model
end
