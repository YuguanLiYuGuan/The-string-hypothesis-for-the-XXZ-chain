import AFRUFamily
import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
/-! Simultaneous compact estimates for both end fields and the spectral variable. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1600000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Finset
open Q.Generic.ABA
open Step61.Site.Fusion

variable {T : Type} [TopologicalSpace T] {a g : T → ℝ} {V : T → ℂ}

namespace EndWeights


open StringsIX.Resonance.Opp
open Step61.Site.Fusion.Spin
variable [CompactSpace T]

theorem shift_bound {J : Type} [Fintype J] {F : T → J → ℂ → ℂ}
    {U : Set ℂ} (ho : IsOpen U) (hV : Continuous V) (hv : ∀ t, V t ∈ U)
    (hc : ∀ (r : ℝ) (hr : 0 < r),
      (∀ t z, ‖z‖ ≤ r → V t + z/4 ∈ U ∧ V t - z/4 ∈ U) →
      ∀ j, Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => F p.1 j p.2)
    (hd : ∀ t j z, V t + z/4 ∈ U → V t - z/4 ∈ U → DifferentiableAt ℂ (F t j) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t j, ‖F t j 0‖ + ‖deriv (F t j) 0‖ ≤ C := by
  obtain ⟨r,hr,hsub⟩ := (isCompact_range hV).exists_cthickening_subset_open ho
    (Set.range_subset_iff.mpr hv)
  have hb : ∀ t z, ‖z‖ ≤ r → V t + z/4 ∈ U ∧ V t - z/4 ∈ U := by
    intro t z hz
    have h := (Metric.closedBall_subset_cthickening (Set.mem_range_self (f:=V) t) r).trans hsub
    constructor <;> apply h <;> simp [Metric.mem_closedBall,dist_eq_norm] <;> linarith
  obtain ⟨C,hC,H⟩ := all_terms (F:=fun p : T × (Metric.closedBall (0:ℂ) r) =>
    fun j => F p.1 j p.2) (hc r hr hb)
  refine ⟨C + C/r, by positivity, fun t j => add_le_add
    (H (t, ⟨0,Metric.mem_closedBall_self hr.le⟩) j) ?_⟩
  have hf : DifferentiableOn ℂ (F t j) (Metric.closedBall 0 r) := fun z hz => by
    obtain ⟨ha,hh⟩ := hb t z (by simpa [Metric.mem_closedBall] using hz)
    exact (hd t j z ha hh).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => H (t,⟨z,Metric.sphere_subset_closedBall hz⟩) j)

theorem per_bound (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (v : ℂ) s,
    ‖AxPass.aPer M a s v 0‖ + ‖deriv (AxPass.aPer M a s v) 0‖ ≤ C := by
  refine ⟨1,zero_le_one,fun a v s => ?_⟩
  have h : ‖twistW M a s‖ = 1 := by
    simp [twistW,Twisted.weight,norm_pow,Twisted.norm_twist]
  change ‖twistW M a s‖ + ‖deriv (fun _ : ℂ => twistW M a s) 0‖ ≤ 1
  rw [deriv_const, norm_zero,add_zero,h]

#print axioms shift_bound
#print axioms per_bound
end EndWeights
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
