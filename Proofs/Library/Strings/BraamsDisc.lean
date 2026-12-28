/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
/- Adapted for XXZ from Bastiaan J Braams, ComplexAnalysis/Harnack.lean
https://github.com/bjbraams/lean-CA/blob/bf70bd0a69d64c856d4a2434e57546fce56b9199/ComplexAnalysis/Harnack.lean
License copy: checks/StringsIX/third_party/Braams-LICENSE.
Changes: project namespace and imports, only lower closed-disc estimate, explicit continuity proof,
no dependency on TauCeti, and explicit axiom checks. -/
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue

noncomputable section
open Set Metric Filter Function InnerProductSpace Real Complex
open scoped Topology
namespace XXZ.StringsIX.Braams
set_option maxHeartbeats 800000

variable {c w z : ℂ} {R : ℝ}

/-- The Poisson kernel is continuous on the circle. -/
theorem continuousOn_poissonKernel_sphere (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c R) := by
  refine ContinuousOn.congr
    (f := fun z ↦ (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖(z - c) - (w - c)‖ ^ 2) ?_
    fun z _ ↦ poissonKernel_def c w z
  have hc : Continuous (fun z : ℂ ↦ z - c) := continuous_id.sub continuous_const
  refine ContinuousOn.div ((hc.norm.pow 2).sub continuous_const).continuousOn
    (((hc.sub continuous_const).norm.pow 2).continuousOn) fun z hz ↦ ?_
  rw [mem_sphere_iff_norm] at hz
  rw [mem_ball_iff_norm] at hw
  have hne : z - c - (w - c) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hz
    linarith
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)

/-- The lower bound for the Poisson kernel on the circle. -/
theorem le_poissonKernel (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    (R - ‖w - c‖) / (R + ‖w - c‖) ≤ poissonKernel c w z := by
  rw [poissonKernel_eq_re_herglotzRieszKernel, comp_apply, herglotzRieszKernel_def]
  exact le_re_herglotzRieszKernel hz hw

theorem harnack_lower (hR : 0 < R) {u : ℂ → ℝ} (hu : HarmonicContOnCl u (ball c R))
    (hpos : ∀ z ∈ sphere c R, 0 ≤ u z) (hw : w ∈ ball c R) :
    (R - ‖w - c‖) / (R + ‖w - c‖) * u c ≤ u w := by
  have hR' : |R| = R := abs_of_pos hR
  have hcont : ContinuousOn u (sphere c R) := hu.continuousOn_ball.mono sphere_subset_closedBall
  have hint : CircleIntegrable u c R := hcont.circleIntegrable hR.le
  have hkint : CircleIntegrable (poissonKernel c w • u) c R :=
    ((continuousOn_poissonKernel_sphere hw).smul hcont).circleIntegrable hR.le
  have hmean : circleAverage u c R = u c := by
    have hu' : HarmonicContOnCl u (ball c |R|) := by rwa [hR']
    exact hu'.circleAverage_eq
  have hpoisson : circleAverage (poissonKernel c w • u) c R = u w :=
    hu.circleAverage_poissonKernel_smul hw
  rw [← hpoisson, ← hmean, ← smul_eq_mul, ← circleAverage_fun_smul]
  refine circleAverage_mono (by fun_prop) hkint fun z hz ↦ ?_
  rw [hR'] at hz
  exact mul_le_mul_of_nonneg_right (le_poissonKernel hz hw) (hpos z hz)

#print axioms harnack_lower
end XXZ.StringsIX.Braams
end
