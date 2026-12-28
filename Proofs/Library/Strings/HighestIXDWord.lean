import StringsIX.HighestIXOddEnds

/-! Differentiation with respect to the highest weight parameter. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem step_diff (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a 0) (x o : Bool)
    (i j : Fin c.s) :
    DifferentiableAt ℂ (fun e => step c e (a e) x o i j) 0 := by
  simp only [step,block,origin]
  cases x <;> cases o <;> simp only [Bool.false_eq_true,Bool.xor_self,Bool.false_xor,
      Bool.true_xor,Bool.not_false,↓reduceIte,band,Matrix.of_apply]
    <;> split <;> fun_prop

theorem word_diff (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a 0) (o : Bool) (xs : List Bool)
    (k : ℕ) (i j : Fin c.s) :
    DifferentiableAt ℂ (fun e => word c e o xs (a e) k i j) 0 := by
  induction xs generalizing a k i with
  | nil => exact differentiableAt_const _
  | cons x xs ih =>
    simp only [word_cons,act,Matrix.add_apply]
    have hd (y : Bool) (l : ℕ) : DifferentiableAt ℂ
        (fun e => (step c e (a e) x y * word c e o xs (a e+c.eta 0) l) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun b _ =>
        (step_diff c a ha x y i b).mul (ih _ (ha.add_const _) l b)
    apply (hd o k).add
    by_cases hk : k=0
    · simp only [hk,ite_true];exact differentiableAt_const _
    simp only [ite_eq_right hk]
    exact hd (!o) (k-1)

#print axioms step_diff
#print axioms word_diff
end XXZ.StringsIX.Highest.Ends
end
