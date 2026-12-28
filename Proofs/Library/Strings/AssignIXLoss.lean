import StringsIX.AssignIXDiagonal

/-! The absolute deficit counts all unlifted roots as well. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout
open MeasureTheory Filter Set
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 770000

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {w : Prob.Weights ι}
  {T C : ℕ → Type} [∀ n, Fintype (T n)]
  (A : ∀ n, Layout (T n) (C n)) (δ : ℕ → ℝ)


theorem omissions {M : Sigma ι → ℕ} {ν : ℝ} {q : ℕ → ℕ}
    (hν : Tendsto (fun y => (M y:ℝ) / y.1) (Prob.large w) (𝓝 ν))
    (hδ : Tendsto δ atTop (𝓝 0))
    (ha : Tendsto (fun n => (A n).covered) atTop (𝓝 ν))
    (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun L => rounding A (q L) L) atTop (𝓝 0)) :
    Tendsto (fun y => (((M y - requested A δ (q y.1) y.1:ℕ):ℝ) / y.1))
      (Prob.large w) (𝓝 0) := by
  have hs := (tendsto_const_nhds (x:=(1:ℝ))).sub hδ
  have hu := hν.sub ((((hs.mul ha).comp hq).sub hr).comp (Prob.length w))
  simp only [sub_zero,one_mul,sub_self] at hu
  have hv := hu.max (tendsto_const_nhds (x:=(0:ℝ)))
  rw [max_self] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [(Prob.length w).eventually (eventually_gt_atTop 0)] with y hy
  change 0 < y.1 at hy
  have hL : 0 < (y.1:ℝ) := by exact_mod_cast hy
  by_cases hh : requested A δ (q y.1) y.1 ≤ M y
  · apply le_max_of_le_left
    simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Nat.cast_sub hh,rounding]
    have h := (A (q y.1)).count_lower (δ (q y.1)) y.1
    unfold requested
    field_simp
    linarith only [h]
  apply le_max_of_le_right
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hh),Nat.cast_zero,zero_div]

#print axioms omissions
end XXZ.StringsIX.Assign
end
