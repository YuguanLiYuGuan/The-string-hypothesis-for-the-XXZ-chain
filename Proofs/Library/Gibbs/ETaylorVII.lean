import AnnalsGibbs.EFamilyVII
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The zero of the open transfer matrix at Δ = 0. We retain a
holomorphic remainder after removing the two leading coefficients. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount

variable {η : ℂ}

theorem sh_analytic (η : ℂ) : AnalyticAt ℂ (sh η) 0 :=
  analyticAt_const.mul (analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id))

theorem ch_analytic (η : ℂ) : AnalyticAt ℂ (ch η) 0 :=
  analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)

theorem flow_analytic (hc : sinh η ≠ 0) (hz : cosh η = 0)
    (l : List (Fin L)) (q : ℂ) (a b : Bool) :
    AnalyticAt ℂ (fun t => flow l η q t a b) 0 := by
  induction l generalizing a b with
  | nil =>
    simp only [flow_nil]
    by_cases he : a=b
    · simp only [he,ite_true,Open.b]
      have d : AnalyticAt ℂ (fun t => sign b * (sinh η*t)) 0 :=
        analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
      exact ((analyticAt_cosh.comp d).add (analyticAt_const.mul (analyticAt_sinh.comp d))).smul
        analyticAt_const
    · simp only [he,ite_false]
      exact analyticAt_const
  | cons i l ih =>
    have hg (x y : Bool) : AnalyticAt ℂ (fun t => gate i η t x y) 0 := by
      simp only [small_gate i hc hz,smallGate,of_apply]
      by_cases h : x=y
      · simp only [h,ite_true]
        exact ((ch_analytic η).smul analyticAt_const).add ((sh_analytic η).smul analyticAt_const)
      · simp only [h,ite_false]
        exact analyticAt_const
    simp only [flow_cons,Matrix.mul_apply,Fintype.sum_bool]
    exact ((((hg a true).mul (ih true true)).add ((hg a false).mul (ih false true))).mul
      (hg true b)).add
      ((((hg a true).mul (ih true false)).add ((hg a false).mul (ih false false))).mul
      (hg false b))

theorem divided_analytic (hc : sinh η ≠ 0) (hz : cosh η = 0)
    (i : Fin L) (l : List (Fin L)) (q r : ℂ) :
    AnalyticAt ℂ (divided i l η q r) 0 := by
  have h := flow_analytic hc hz l q
  have s := sh_analytic η
  have c := ch_analytic η
  have d (a b : Bool) := (h a b).mul (analyticAt_const (v:=E L i.val a b))
  have p := (s.neg.sub (analyticAt_const.mul c (f:=fun _ => 2*r))).div
    (analyticAt_const (v:=(2:ℂ))) two_ne_zero
  have m := (s.neg.add (analyticAt_const.mul c (f:=fun _ => 2*r))).div
    (analyticAt_const (v:=(2:ℂ))) two_ne_zero
  exact (((d false false).add (d true true)).add (c.smul ((d false true).add (d true false)))).add
    (s.smul ((p.smul ((h false false).mul analyticAt_const)).sub
      (m.smul ((h true true).mul analyticAt_const))))

#print axioms sh_analytic
#print axioms ch_analytic
#print axioms flow_analytic
#print axioms divided_analytic

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
