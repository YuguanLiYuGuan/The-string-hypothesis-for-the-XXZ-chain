import AFQPreset
import AFFraction

/-! The full corollary_1_3_easyPlane_large conclusion for the original angle.
Statement adapted from the project's AFFraction.lean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Plane
open Gibbs.Bond (pressure)
set_option maxHeartbeats 1200000
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1850000

theorem corollary_1_3_easyPlane_large_original {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary}
    {b : ℝ}
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
      PresetRoots q s (neg := false) (α := α) (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c := by
  have h0 : 0 < α := by linarith
  obtain ⟨c,hc,hb⟩ := corollary_1_3_easyPlane_large (h':=h') (e:=e) h1 h2 hJ hν0 hν1 hz hε
  refine ⟨c,hc,fun B w roots pr => hb B w roots (preset_all_large h0 h2 B w pr)⟩

#print axioms corollary_1_3_easyPlane_large_original
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
