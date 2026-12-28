import StringsIX.ParamIXLimit
import Mathlib.Analysis.Convex.Deriv

/-! Continuity in anisotropy of the physical field derivative
at both rational and irrational angles. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 840000
variable {Z : Type} [TopologicalSpace Z] {b z Δ : Z → ℝ}


theorem secant_joint (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    {x : Z} {a : ℝ} (ha : a ≠ z x) :
    ContinuousAt (fun w => slope (pressure (b w) (Δ w)) (z w) a) x := by
  simp only [slope_def_field]
  exact ((pressure_joint hb continuous_const hΔ).continuousAt.sub
    (pressure_joint hb hz hΔ).continuousAt).div
      (continuousAt_const.sub hz.continuousAt) (sub_ne_zero.mpr ha)

/-- The two secants can be fixed before the change of parameters. -/
theorem field_derivative_joint (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    Continuous (fun x => deriv (pressure (b x) (Δ x)) (z x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,hs⟩ := (eventually_mem_nhdsWithin.and
      ((hasDerivAt_iff_tendsto_slope_left_right.mp
        ((pressure_diff (b x) (Δ x) (z x)).hasDerivAt)).1.eventually_const_lt hc)).exists
    have ha' : a < z x := ha
    filter_upwards [hz.continuousAt.eventually_const_lt ha',
      (secant_joint hb hz hΔ ha'.ne).eventually_const_lt hs] with w hw h
    refine h.trans_le ?_
    rw [slope_comm]
    exact (pressure_convex (b w) (Δ w)).slope_le_deriv (Set.mem_univ _)
      (Set.mem_univ _) hw (pressure_diff _ _ _)
  intro c hc
  obtain ⟨a,ha,hs⟩ := (eventually_mem_nhdsWithin.and
    ((hasDerivAt_iff_tendsto_slope_left_right.mp
      ((pressure_diff (b x) (Δ x) (z x)).hasDerivAt)).2.eventually_lt_const hc)).exists
  have ha' : z x < a := ha
  filter_upwards [hz.continuousAt.eventually_lt_const ha',
    (secant_joint hb hz hΔ ha'.ne').eventually_lt_const hs] with w hw h
  exact lt_of_le_of_lt ((pressure_convex (b w) (Δ w)).deriv_le_slope
    (Set.mem_univ _) (Set.mem_univ _) hw (pressure_diff _ _ _)) h

#print axioms field_derivative_joint
end XXZ.AnnalsGibbs.Gibbs.Bond
end
