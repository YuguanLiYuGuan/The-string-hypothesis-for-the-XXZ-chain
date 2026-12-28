import AFQPreset
import Bridge.StepsEnergy

/-! The full energy_easyPlane_large conclusion for the original angle.
Statement adapted from the project's StepsEnergy.lean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Main Lines LinesAxis Lim Raw Asg
open Axis (Cyl)
open scoped LogQuad
open Gibbs.Bond (pressure)
variable {J h' b z ν : ℝ} {e : Boundary}
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1850000

theorem energy_easyPlane_large_original {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) (hJ : J ≠ 0)
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n))
    (hp : ∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
      PresetRoots q s (neg := false) (α := α) (B n) (w n))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z)
    {μ : ∀ n, Measure (Spins (n+2))}
    (hμ : (μ = fun n => (B n).gibbs b z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ μ = fun n => (B n).sector b z (M n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * α)) (π * α) x
        ∂((hyperbolic α).rootMeasure (e.r * (n+2)) (w n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have h0 : 0 < α := by linarith
  exact energy_easyPlane_large h1 h2 hJ B hw (preset_all_large h0 h2 B w hp)
    hν0 hν1 hz hμ hε

#print axioms energy_easyPlane_large_original
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
