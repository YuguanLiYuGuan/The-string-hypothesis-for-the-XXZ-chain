import XXZ.PhaseFourSiteLightBounds
import XXZ.PhaseFourSiteLightIdentity
import XXZ.PhaseFourSiteLightPath

/-! Step 70 fusion §1.1. Extend the limiting logarithmic
modulus from the middle line through a connected open strip.
A straight segment from a single real point to the requested
point suffices. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {F : ℕ → ℂ → ℂ} {v : ℂ → ℝ} {g : ℂ → ℂ} {S : Set ℂ} {w : ℂ} {x : ℝ}

theorem middle_convergence (h : Regular F S) (hs : IsOpen S) (hc : IsPreconnected S)
    (hg : AnalyticOnNhd ℂ g S) (hv : ∀ z ∈ S, Directional v g z)
    (hx : (x:ℂ) ∈ S) (hm : ∀ᶠ y : ℝ in 𝓝 x,
      Tendsto (fun n => values F n y) atTop (𝓝 (v y)) ∧
      Tangent (values F) v g y Complex.I) :
    TendstoLocallyUniformlyOn (gradients F) g atTop S := by
  refine extend_real (h.differentiable hs) h.bounded h.oscillation hg hc hx ?_
  have hy : ∀ᶠ y : ℝ in 𝓝 x, (y:ℂ) ∈ S :=
    (Complex.continuous_ofReal.tendsto x).eventually (hs.mem_nhds hx)
  have hu := eventually_eventually_nhds.mpr (hm.mono fun _ he => he.1)
  filter_upwards [hy,hm,hu] with y he hm' hu'
  exact ⟨he,both_components h.directional h.oscillation he (hv _ he) hu' hm'.2⟩

theorem interior (h : Regular F S) (hs : IsOpen S) (hc : IsPreconnected S)
    (hg : AnalyticOnNhd ℂ g S) (hv : ∀ z ∈ S, Directional v g z)
    (hx : (x:ℂ) ∈ S) (hm : ∀ᶠ y : ℝ in 𝓝 x,
      Tendsto (fun n => values F n y) atTop (𝓝 (v y)) ∧
      Tangent (values F) v g y Complex.I)
    (hw : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → (x:ℂ)+t*w ∈ S)
    {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 ((x:ℂ)+w))) :
    Tendsto (fun n => values F n (u n)) atTop (𝓝 (v ((x:ℂ)+w))) := by
  have hl := middle_convergence h hs hc hg hv hx hm
  have he : (x:ℂ)+w ∈ S := by simpa using hw 1 (by simp)
  exact moving h.directional h.bounded h.oscillation he hu
    (along_segment h.directional hv hl hw hm.self_of_nhds.1)

end XXZ.Step70.Fusion.Band.Single
end
