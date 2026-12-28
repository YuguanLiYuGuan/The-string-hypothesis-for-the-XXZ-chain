import StringsIX.OppStrip
import StringsIX.SpinImpAnalytic
import StringsIX.LocalUniform

/-! Holomorphic dependence in the strip. We evaluate the finite
derivative before passing to the pressure ensemble. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns Gibbs.Bond

attribute [local fun_prop] fstA sndA

theorem der_analytic (hg : Spin.scalar M η u ≠ 0) (n : ℕ)
    (i j : Aux M) (x y : Bits n) :
    AnalyticAt ℂ (fun v => derivPass M η v 0 n i j x y) u := by
  let σ := Product.order false n
  let F := fun z : ℂ × ℂ => Opp.pair M n η z.2 (Spin.scalar M η z.2) z.1 σ i j x y
  have ha : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2+η+z.1/4) (0,u) := by fun_prop
  have hb : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2-z.1/4) (0,u) := by fun_prop
  have hg' : AnalyticAt ℂ (fun z : ℂ × ℂ => (Spin.scalar M η z.2)^n) (0,u) := by
    simp only [Spin.scalar,Spin.S]
    fun_prop
  have he : AnalyticAt ℂ F (0,u) := by
    refine (hg'.inv (pow_ne_zero n hg)).mul ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ => ?_
    have h₁ := (row_analytic (z:=u+η+0/4) analyticAt_id η σ i.1 j.1 x k).comp (f:=fun z : ℂ × ℂ => z.2+η+z.1/4) (x:=(0,u)) ha
    have h₂ := (row_analytic (z:=u-0/4) analyticAt_id η σ i.2 j.2 k y).comp (f:=fun z : ℂ × ℂ => z.2-z.1/4) (x:=(0,u)) hb
    exact h₁.mul h₂
  simpa only [derivPass,Opp.error,mul_zero,zero_smul,sub_zero,derivM,Matrix.of_apply,
    F,σ] using analytic_partial he

theorem trace_analytic (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0) (n : ℕ)
    (x y : Bits n) :
    AnalyticAt ℂ (fun v => traceD hp v 0 n x y) u := by
  simp only [traceD,columnD,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ => analyticAt_const.mul
    (Finset.analyticAt_fun_sum Finset.univ fun j _ => analyticAt_const.mul (der_analytic hg n i j x y))

def finiteMean (hp : Interior M η) (b z Δ : ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  mean (freeExponent b z Δ n) (traceD hp u 0 n) / (n:ℂ)

theorem finite_analytic (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (b z Δ : ℝ) (n : ℕ) : AnalyticAt ℂ (finiteMean hp b z Δ n) u := by
  change AnalyticAt ℂ (fun v => finiteMean hp b z Δ n v) u
  simp only [finiteMean,mean,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,div_eq_mul_inv]
  refine AnalyticAt.mul ?_ analyticAt_const
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
  exact analyticAt_const.mul (trace_analytic hp hg n j i)

#print axioms der_analytic
#print axioms trace_analytic
#print axioms finite_analytic
end XXZ.StringsIX.Resonance.Opp
end
