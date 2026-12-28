import StringsIX.HighestIXDResult
import StringsIX.HighestIXIdentify

/-! Recover the ordinary column at zero variation, for every
symmetric power. Only the first row of the extra site is needed. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem step_zero (v : ℂ) (x y : Bool) (l : Fin c.s) :
    step c 0 v x y c.topHeight l =
      if x=y ∧ c.topHeight=l then sinh v else 0 := by
  cases x <;> cases y
  · simp [same,up,Resonance.Model.topHeight]
  · rw [show true = !false from rfl,flip,up]
    simp [Resonance.Model.topHeight]
  · rw [show false = !true from rfl,flip,down]
    simp [Resonance.Model.topHeight]
  simp [same,down,Resonance.Model.topHeight]

theorem act_zero (v : ℂ) (x : Bool) (w : ℕ → Mat c.s) (j : ℕ) (l : Fin c.s) :
    act c 0 v false x w j c.topHeight l =
      if x then (if j=0 then 0 else sinh v*w (j-1) c.topHeight l)
      else sinh v*w j c.topHeight l := by
  by_cases hj : j=0 <;> cases x <;>
    simp [act,hj,Matrix.mul_apply,step_zero,ite_mul]

theorem entry_zero (v : ℂ) (a b j : ℕ) (l : Fin c.s) :
    entry c 0 v a b j c.topHeight l =
      if j=b ∧ c.topHeight=l then seg (c.eta 0) v (a+b) else 0 := by
  induction a generalizing v with
  | zero =>
    induction b generalizing j v with
    | zero =>
      change (if j=0 then (1:Mat c.s) else 0) c.topHeight l = _
      by_cases hj : j=0 <;> simp [hj,Matrix.one_apply,seg]
    | succ b ih =>
      have he : entry c 0 v 0 (b+1) =
          act c 0 v false true (entry c 0 (v+c.eta 0) 0 b) := by
        simp [entry,basis,List.replicate_succ,word_cons]
      rw [he,act_zero]
      cases j <;> simp [ih,seg_first,mul_ite]
  | succ a ih =>
    have he : entry c 0 v (a+1) b =
        act c 0 v false false (entry c 0 (v+c.eta 0) a b) := by
      simp [entry,basis,List.replicate_succ,word_cons]
    rw [he,act_zero,show a+1+b=a+b+1 by omega,seg_first]
    simp [ih,mul_ite]

#print axioms step_zero
#print axioms act_zero
#print axioms entry_zero
end XXZ.StringsIX.Highest.Ends
end
