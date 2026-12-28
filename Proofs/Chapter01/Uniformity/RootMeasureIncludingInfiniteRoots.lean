import AnnalsGibbs.ClaudeTBAMainIb
import AnnalsGibbs.ClaudeTBAMainHe

/-! Theorem 1.2 in annals_final. Include both ends of the cylinder in a test,
and state the conditional particle-number limit separately from ChainLimits.number.
The proof of the first assertion already occurs in the shared source as
ClaudeTBAMainHe.sphere_of. The second uses ClaudeTBAMainIb.sector_event. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Main

theorem conditional_number {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n)
    {b z ν : ℝ} (M : ℕ → ℕ)
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (B n).sector b z (M n)
      {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hM.eventually (Metric.ball_mem_nhds ν hε)] with n hn
  symm
  apply sector_event B
  intro i hi he
  change ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν| at hi
  rw [he] at hi
  exact not_lt_of_ge hi (by simpa only [Metric.mem_ball, Real.dist_eq] using hn)

namespace Regime
open Raw Axis Lim Asg Ang
theorem with_endpoints {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {ψ : ℂ → S} (hc : Continuous ψ) (hψ : ∀ x, ψ (x + R.p) = ψ x)
    {ξ : ℂ ⊕ R.E → S} (h1 : ∀ x, ξ (.inl x) = ψ x)
    {μ : Measure ℂ} (h : R.RootsConverge P e w μ) (f : C(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |((e.r * (n+2) : ℕ) : ℝ)⁻¹ *
      ∑ i, f (ξ (w n ω i)) - ∫ x, f (ψ x) ∂μ|}) atTop (𝓝 0) :=
  sphere_of hc hψ h1 h f hε
end Regime

#print axioms conditional_number
#print axioms Regime.with_endpoints
end XXZ.AnnalsGibbs.TBA.Main
