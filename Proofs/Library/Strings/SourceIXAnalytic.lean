import StringsIX.SourceIXAction

/-! Analyticity for the full column. The ordered sites are treated as in ImpLine. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction

theorem regular_thermal {ι : Type} [DecidableEq ι] (W : Q.Weights) (ξ : ι → ℂ)
    (a : List ι) (w : Aux ι) (y : ℂ) (k : ℕ) (x : ι → Bool) :
    AnalyticAt ℂ (fun t => ordered W.s 1 W.η (shifted W ξ 1 t)
      a w k x) y := by
  have hs (v : ℂ) : AnalyticAt ℂ W.s v :=
    Differentiable.analyticAt (fun r => (W.deriv r).differentiableAt) v
  have hd (i : ι) (m : ℕ) :
      AnalyticAt ℂ (fun t => W.s (shifted W ξ 1 t i+m*W.η)) y :=
    (hs _).comp (f:=fun t => shifted W ξ 1 t i+m*W.η)
      ((((analyticAt_const.sub analyticAt_id).sub analyticAt_const).div_const (c:=2)).add
        analyticAt_const)
  induction a generalizing k x with
  | nil => exact analyticAt_const
  | cons i a ih =>
    change AnalyticAt ℂ (fun t => localAction W.s 1 W.η (shifted W ξ 1 t i) i
      (ordered W.s 1 W.η (shifted W ξ 1 t) a w) k x) y
    unfold localAction
    split_ifs <;> first
      | exact ((hd i _).mul (ih _ _)).add (analyticAt_const.mul (ih _ _))
      | exact ((hd i _).mul (ih _ _)).add analyticAt_const

theorem regular_gate (e y : ℂ) (a d : Bool) (i k : Fin c.s) :
    AnalyticAt ℂ (fun t => step c e ((c.w-e-t)/2) a d i k) y := by
  by_cases he : a=d
  · subst d
    simp only [Ends.same]
    split_ifs
    · exact Complex.analyticAt_sinh.comp (f:=fun t => (c.w-e-t)/2+e/2-position c e a i)
        ((((analyticAt_const.sub analyticAt_id).div_const (c:=2)).add analyticAt_const).sub
          analyticAt_const)
    exact analyticAt_const
  have hh : d = !a := by cases a <;> cases d <;> simp_all
  subst d
  simp only [Ends.flip]
  exact analyticAt_const

theorem regular (z : ℝ) (p : Param n) (w : Vec c n) (i : Space c n) :
    AnalyticOnNhd ℂ (fun t => column c z p t w i) Set.univ := by
  intro y _
  unfold column
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro d _
  exact (analyticAt_const.mul (analyticAt_const.mul (regular_gate c p.1 y a d i.1 j))).mul
    ((regular_thermal (weights c) _ _ _ _ _ _).div_const)

#print axioms regular_thermal
#print axioms regular_gate
#print axioms regular
end XXZ.StringsIX.Highest.Exchange
end
