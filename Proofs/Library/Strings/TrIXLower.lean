import StringsIX.TrIXDelta
import StringsIX.TrIXRatio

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

def Lower (b z Δ ε d r : ℝ) : Prop :=
  ∀ t ∈ ball (0:ℂ) r, ∀ n : ℕ, Real.exp (-d)^n ≤ ‖part b z Δ ε n t‖

theorem Interval.lower (h : Interval b z Δ ε d C) :
    ∃ r, 0 < r ∧ r ≤ 1/16 ∧ Lower b z Δ ε d r := by
  have hd := h.pos
  have ha := h.next_fast
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ n, Real.exp (-d)^n ≤ ‖part b z Δ ε n t‖ := by
    refine zero_free (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))
      (Real.exp_pos (-4*d)) (Real.exp_lt_one_iff.mpr (by linarith))
      ha.pos.le (part_zero b z Δ ε) (part_center b z Δ ε)
      (fun n => (diff_num b z Δ ε 1 n).continuous.continuousAt) ?_
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/16)] with t ht
    exact ha.spread hd (mem_ball_zero_iff.mp ht).le
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨min r (1/16),lt_min hr (by norm_num),min_le_right ..,
    fun _ ht => hr' (ball_subset_ball (min_le_left ..) ht)⟩

#print axioms Interval.lower
end XXZ.StringsIX.TraceLimit
end
