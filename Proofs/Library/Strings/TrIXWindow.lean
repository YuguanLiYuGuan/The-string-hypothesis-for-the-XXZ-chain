import StringsIX.TrIXTrace
import StringsIX.CompactIXPrefix

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open SeriesEnd
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}

theorem first_empty (X : Physical k) (ι : Bool) :
    pack (Product.join ι (1 : Physical 0) X) = pack X := by
  refine pack_ext (zero_add k) ?_
  intro a c
  have h : portion 0 0 a = portion 0 0 c := by funext i; exact Fin.elim0 i
  cases ι <;> simp [Product.join,first_part,last_part,Matrix.one_apply,h,Subsingleton.elim
    (portion 0 k a) (portion 0 k c)]

theorem side_value (hp : Word ι k P) (H : Product.State) (q : ℕ) :
    window H ι (P k) 0 q = mean (H (k+q)) (P (k+q)) := by
  have he := congrArg (fun A : Segment =>
    mean (H (A.1+q)) (Product.join ι A.2 (1:Physical q))) (first_empty (P k) ι)
  rw [hp.form le_rfl q]
  exact he

theorem side_diff (hp : Word ι k P) (hk : 0 < k)
    (hc : Deletion (freeExponent b z Δ) C γ) (hC : 2 ≤ C)
    (q : ℕ) :
    ‖mean (freeExponent b z Δ (k+q+1)) (P (k+q+1)) -
      mean (freeExponent b z Δ (k+q)) (P (k+q))‖ ≤ C * Real.exp (-γ*↑(q/2)) := by
  rw [norm_sub_rev, Nat.add_assoc,←side_value hp,←side_value hp]
  refine ((hc ι k (P k) hk 0 q (q/2)).2 (by omega) _ (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) (hp.norm_le _))
    (Real.exp_pos _).le

#print axioms first_empty
#print axioms side_value
#print axioms side_diff
end XXZ.StringsIX.TraceLimit
end
