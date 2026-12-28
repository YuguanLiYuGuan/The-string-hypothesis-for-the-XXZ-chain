import StringsIX.MuIXMiddle
import StringsIX.TrIXBorder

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
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}


def bulkCost (C d : ℝ) : ℝ := 2 * Cluster.cost C (128*d) * Real.exp (64*d)

theorem Interval.middle_gap (h : Interval b z Δ ε d C) (hx : |x| ≤ 1)
    (hB : 0 < B) (hU : ‖U k‖ ≤ B) (hn : 2*(k+1) ≤ n) :
    let H := freeExponent (b+ε*x) z Δ
    ‖mean (H (n+1)) (middle U k (n+1)) - mean (H n) (middle U k n)‖ ≤
      B * bulkCost C d * Real.exp (-16*d*n) := by
  let H := freeExponent (b+ε*x) z Δ
  have hd := h.pos
  have hc : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  have hz : 0 < Cluster.cost C (128*d) := by unfold Cluster.cost;positivity
  obtain ⟨a,ha⟩ := (h.inside hx).bulk hc.le (by positivity) false (U k) (by omega)
  have hh (i : ℕ) (hi : n ≤ i) : ‖mean (H i) (middle U k i) - a‖ ≤
      Cluster.cost C (128*d) * B * Real.exp (-(128*d/2)*↑(n/4)) := by
    rw [(middle_place (by omega : k < i) H).1]
    refine (ha _ _ (n/4) (by omega) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hz.le) (Real.exp_pos _).le
  have he := norm_sub_le_norm_sub_add_norm_sub (mean (H (n+1)) (middle U k (n+1)))
    a (mean (H n) (middle U k n))
  rw [norm_sub_rev a] at he
  refine (he.trans (add_le_add (hh _ (by omega)) (hh _ le_rfl))).trans ?_
  rw [←two_mul]
  have hn' : (n:ℝ) ≤ 4*↑(n/4)+4 := by exact_mod_cast (show n ≤ 4*(n/4)+4 by omega)
  have hr : Real.exp (-(128*d/2)*↑(n/4)) ≤ Real.exp (64*d)*Real.exp (-16*d*n) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
    (mul_nonneg hz.le hB.le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold bulkCost
  ring

#print axioms Interval.middle_gap
end XXZ.StringsIX.TraceLimit
end
