import StringsIX.SourceIXDense

/-! Analyticity in the spectral parameter of every fused column with the extra site. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix

theorem regular_step (e v y : ℂ) (a d : Bool) (i k : Fin c.s) :
    AnalyticAt ℂ (fun t => step c e (t+v) a d i k) y := by
  by_cases he : a=d
  · subst d
    simp only [Ends.same]
    split_ifs
    · exact Complex.analyticAt_sinh.comp (f:=fun t => t+v+e/2-position c e a i)
        (((analyticAt_id.add analyticAt_const).add analyticAt_const).sub analyticAt_const)
    exact analyticAt_const
  have hh : d = !a := by cases a <;> cases d <;> simp_all
  subst d
  simp only [Ends.flip]
  exact analyticAt_const

theorem regular_word (e y : ℂ) (o : Bool) (xs : List Bool) (v : ℂ) (j : ℕ)
    (i k : Fin c.s) :
    AnalyticAt ℂ (fun t => Ends.word c e o xs (t+v) j i k) y := by
  induction xs generalizing v j i k with
  | nil => exact analyticAt_const
  | cons x xs ih =>
    simp only [Ends.word_cons,Ends.act,Matrix.add_apply,add_assoc]
    apply AnalyticAt.add
    · simp only [Matrix.mul_apply]
      apply Finset.analyticAt_fun_sum
      intro r _
      exact (regular_step c e v y x o i r).mul (ih _ _ _ _)
    split_ifs
    · exact analyticAt_const
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro r _
    exact (regular_step c e v y x (!o) i r).mul (ih _ _ _ _)

theorem regular_row (z : ℝ) (p : Param n) (m : ℕ) (w : Vec c n)
    (i : Highest.Space c n) (y : ℂ) :
    AnalyticAt ℂ (fun t => fusedVector c z p m t w i) y := by
  simp only [fusedVector,row,part,onOne,operation,Finset.sum_apply,Matrix.mulVec,dotProduct,
    blockEntry,Ends.entry,passOne]
  apply Finset.analyticAt_fun_sum
  intro k _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro r _
  exact (regular_word c _ _ _ _ _ _ _ _).mul (regular_pass c _ _ _ _ _ _ _)

#print axioms regular_step
#print axioms regular_word
#print axioms regular_row
end XXZ.StringsIX.Highest.Join
end
