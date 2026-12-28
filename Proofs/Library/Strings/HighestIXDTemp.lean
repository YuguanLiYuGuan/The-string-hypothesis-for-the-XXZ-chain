import StringsIX.HighestIXDWord

/-! Differentiability of the thermal trace at the extra site. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem thermal_diff (m k : ℕ) (u : Sites n → ℂ) (w : ℂ → Vec c n)
    (hw : ∀ i, DifferentiableAt ℂ (fun e => w e i) 0)
    (l : Fin c.s) (j : ℕ) (x : Singlet.State n) :
    DifferentiableAt ℂ (fun e => thermalStep c m k u (w e) l j x) 0 := by
  unfold thermalStep
  generalize pairs n = xs
  induction xs generalizing j x with
  | nil =>
    simp only [ordered,List.foldr_nil,Spin.slot]
    split <;> first | exact hw _ | exact differentiableAt_const _
  | cons i a ih =>
    change DifferentiableAt ℂ (fun e => ColumnTrace.localAction sinh m (c.eta 0)
      (u i) i (ordered sinh m (c.eta 0) u a (Spin.slot k (fun y => w e (l,y)))) j x) 0
    simp only [ColumnTrace.localAction]
    split_ifs <;> apply ((ih j x).const_mul _).add
      <;> first | exact (ih _ _).const_mul _ | exact differentiableAt_const _

theorem raw_diff (m : ℕ) (u : Sites n → ℂ) (w : ℂ → Vec c n)
    (hw : ∀ i, DifferentiableAt ℂ (fun e => w e i) 0) (v : ℂ → ℂ)
    (hv : DifferentiableAt ℂ v 0) (i : Space c n) (z : ℝ) :
    DifferentiableAt ℂ (fun e => raw c e (v e) u (w e) i z m) 0 := by
  unfold raw close entry
  apply DifferentiableAt.const_mul
  refine DifferentiableAt.fun_sum fun k _ => ?_
  apply DifferentiableAt.const_mul
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun l _ => ?_
  exact (word_diff c v hv false _ j i.1 l).mul (thermal_diff c m k u w hw l j i.2)

#print axioms thermal_diff
#print axioms raw_diff
end XXZ.StringsIX.Highest.Ends
end
