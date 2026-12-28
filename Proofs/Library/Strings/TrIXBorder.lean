import StringsIX.TrIXLinks
import StringsIX.TrIXWindow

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
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd

theorem Interval.inside (h : Interval b z Δ ε d C) (hx : |x| ≤ 1) :
    Deletion (freeExponent (b+ε*x) z Δ) C (128*d) := by
  have hs : |ε*x| ≤ ε := by
    rw [abs_mul,abs_of_pos h.small]
    exact mul_le_of_le_one_right h.small.le hx
  exact h.bulk _ ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩

theorem drop (hd : 0 < d) (n k : ℕ) :
    Real.exp (-(128*d)*↑((n-k)/2)) ≤
      Real.exp (128*d)*Real.exp (12*d*k)*Real.exp (-12*d*n) := by
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have hh : (n:ℝ) ≤ k+2*↑((n-k)/2)+1 := by
    exact_mod_cast (show n ≤ k+2*((n-k)/2)+1 by omega)
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) ((n-k)/2))]

theorem Interval.gap (h : Interval b z Δ ε d C) (hx : |x| ≤ 1)
    (hp : Word ι k P) (hk : 0 < k) (n : ℕ) :
    ‖mean (freeExponent (b+ε*x) z Δ (n+1)) (P (n+1)) -
      mean (freeExponent (b+ε*x) z Δ n) (P n)‖ ≤
      C * (Real.exp (128*d)*Real.exp (12*d*k)*Real.exp (-12*d*n)) := by
  refine le_trans (b:=C * Real.exp (-(128*d)*↑((n-k)/2))) ?_
    (mul_le_mul_of_nonneg_left (drop h.pos n k) (le_trans (by norm_num) h.coeff))
  rcases le_total k n with ha|ha
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_sub_cancel_left]
    exact side_diff hp hk (h.inside hx) h.coeff q
  · rw [Nat.sub_eq_zero_of_le ha]
    simp only [Nat.zero_div,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    have hu (i : ℕ) : ‖mean (freeExponent (b+ε*x) z Δ i) (P i)‖ ≤ 1 :=
      (norm_state_trace (free_self ..) _).trans (hp.norm_le _)
    exact (norm_sub_le _ _).trans ((add_le_add (hu _) (hu _)).trans (by linarith [h.coeff]))

#print axioms Interval.inside
#print axioms drop
#print axioms Interval.gap
end XXZ.StringsIX.TraceLimit
end
