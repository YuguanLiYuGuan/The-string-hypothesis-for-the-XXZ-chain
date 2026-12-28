import LocalPressure
import Dominate
import Curvature
import Mathlib.Analysis.Complex.RealDeriv

/-! The analytic branch agrees with the real pressure on an interval.
Applying the real-axis derivative identities twice identifies the
curvature detected by the strict spectral inequality with the second
derivative of the physical pressure. The derivative identities are from
Mathlib v4.36.0, Analysis/Complex/RealDeriv (Apache-2.0). -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original

theorem pressure_analytic_field (b Δ z : ℝ) :
    AnalyticAt ℝ (Gibbs.Bond.pressure b Δ) z := by
  obtain ⟨p,A,h⟩ := complex_expansion b Δ z
  have hp : AnalyticAt ℝ p (z : ℂ) := h.reg.restrictScalars
  have hr : AnalyticAt ℝ (fun x : ℝ => (p x).re) z :=
    (Complex.reCLM.analyticAt _).comp (hp.comp (Complex.ofRealCLM.analyticAt z))
  refine hr.congr ?_
  filter_upwards [h.real_eq] with x hx
  simp [hx]

/-- Equality on the real axis implies equality of the derivatives on
a possibly smaller interval. No differentiability of g is assumed. -/
theorem deriv_extension {f : ℂ → ℂ} {g : ℝ → ℝ} {z : ℝ}
    (ha : AnalyticAt ℂ f (z : ℂ))
    (he : ∀ᶠ x : ℝ in 𝓝 z, f x = (g x : ℂ)) :
    ∀ᶠ x : ℝ in 𝓝 z, deriv f x = ((deriv g x : ℝ) : ℂ) := by
  filter_upwards [(Complex.continuous_ofReal.tendsto z).eventually ha.eventually_analyticAt,
    he.eventually_nhds] with x hx he'
  have hd := hx.differentiableAt.hasDerivAt
  have hg : HasDerivAt g (deriv f x).re x := by
    refine hd.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [he'] with y hy
    simp [hy]
  exact hd.comp_ofReal.unique (hg.differentiableAt.hasDerivAt.ofReal_comp.congr_of_eventuallyEq he')

theorem Expansion.curvature_eq {b Δ z : ℝ} {p A : ℂ → ℂ} (h : Expansion b Δ z p A) :
    deriv (deriv p) z = ((deriv (deriv (Gibbs.Bond.pressure b Δ)) z : ℝ) : ℂ) :=
  (deriv_extension h.reg.deriv (deriv_extension h.reg h.real_eq)).self_of_nhds

theorem pressure_curvature (b Δ z : ℝ) : 0 < deriv (deriv (Gibbs.Bond.pressure b Δ)) z := by
  obtain ⟨t,P,hb,he⟩ := oneStep_analytic_branch b Δ z
  have h := hb.expansion he
  have hr : ∀ᶠ x : ℝ in 𝓝 z, (Complex.log (t x) - (x : ℂ) / 2).im = 0 := by
    filter_upwards [h.real_eq] with x hx
    rw [hx, Complex.ofReal_im]
  obtain ⟨v,hv,h₂⟩ := vertical_curvature h.reg hr (hb.dominates he)
  rw [h.curvature_eq] at h₂
  exact hv.trans_eq (Complex.ofReal_injective h₂).symm

end XXZ.AnnalsGibbs.Original
