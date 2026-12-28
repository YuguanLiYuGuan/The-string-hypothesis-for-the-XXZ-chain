import StringsIX.LastSample

/-! On compact contours avoiding the shifted Q zeros, the boundary
sum is continuous also in the boundary fields and normalized coefficients. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Set Complex Finset Filter
open scoped Topology
variable {M s : ℕ} {v : ℂ} {x : Param M}
set_option maxHeartbeats 1550000

theorem ends_cont (t d : ℝ) (w : Param M × ℂ → ℂ) (hw : Continuous w) :
    Continuous (fun z => (Ends.mk t z.1.1 d).B (w z)) := by
  simp only [Ends.B,Q.ends,Q.boundary,Ends.η]
  fun_prop

theorem weight_cont (per : Bool) (L : ℕ) (t d : ℝ) (j : ℕ) (hv : v.re ≠ 0) :
    ContinuousAt (fun z : Param M × ℂ => weight per L t d z.1.1 z.2 j) (x,v) := by
  cases per
  · let V := fun (i : ℕ) (z : Param M × ℂ) => (Twisted.grid t).u z.2 i
    have hc (i) : Continuous (V i) := by unfold V Ends.u; fun_prop
    have hb (i) := ends_cont t d _ (hc i)
    have hd (i) := ends_cont t d _ (hc i).neg
    have hn (i) : (Ends.mk t x.1 d).B (-V i (x,v)) ≠ 0 :=
      (Ends.mk t x.1 d).reflected_ne hv i
    simp only [weight,Bool.false_eq_true,ite_false,Ends.edge,Ends.coeff,Ends.r]
    apply ContinuousAt.mul
    · apply ContinuousAt.div _ (hd j).continuousAt (hn j)
      apply ContinuousAt.mul
      · unfold ContinuousAt
        refine tendsto_finsetProd _ fun i _ => ?_
        exact (hb i).continuousAt.div (hd i).continuousAt (hn i)
      · simp only [Ends.u,Ends.η]; fun_prop
    · simp only [Ends.u,Ends.η]; fun_prop
  · simp only [weight,ite_true,Twisted.edge,Q.twist,Ends.u]
    apply ContinuousAt.mul
    · apply ContinuousAt.inv₀ (by fun_prop)
      exact pow_ne_zero _ (exp_ne_zero _)
    · fun_prop

theorem scalar_cont (per : Bool) (L : ℕ) (t d : ℝ) (hv : v.re ≠ 0)
    (hn : ∀ i ≤ s+1, vertex per t x v i ≠ 0) :
    ContinuousAt (Function.uncurry (scalar per L t d s)) (x,v) := by
  change ContinuousAt (fun z : Param M × ℂ => scalar per L t d s z.1 z.2) (x,v)
  unfold scalar F
  apply ContinuousAt.mul ((vertex_cont per t _).continuousAt.mul (vertex_cont per t _).continuousAt)
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i hi => ?_
  obtain ⟨_,hh⟩ := mem_Ico.mp hi
  exact (weight_cont per L t d i hv).div
    ((vertex_cont per t i).continuousAt.mul (vertex_cont per t (i+1)).continuousAt)
    (mul_ne_zero (hn i (by omega)) (hn (i+1) (by omega)))

#print axioms weight_cont
#print axioms scalar_cont
end XXZ.StringsIX.LastPair
end
