import XXZ.PhaseFourStationLimit
import XXZ.PhaseFourStationSine
import XXZ.PhaseFourSiteCircleActual
import XXZ.PhaseFourDimension
import XXZ.PhaseFourSiteFusionContract

/-! Real branch estimates from the ordered sites on their cyclic covers.
Only the finite tensor fusion identity is used as an algebraic input. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Arithmetic Arithmetic.Near Step70 Step70.Shift Orbits
variable {n m : ℕ} {x δ b : ℝ}
open Step61.Site MeasureTheory Step70.Angles Step70.Termwise
open scoped ENNReal Topology
open Matrix

theorem system : System := by
  obtain ⟨c,hc,hc1,h⟩ := Step61.Site.Station.actual
  have hb : 212 ≤ 212 - log c := by linarith [log_nonpos hc.le hc1]
  refine ⟨212-log c,by linarith,1,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨P,hP,hc'⟩ := h n
  intro x hx δ hd ha
  have hp := resume hx hd.1 ha
  have hi : (param x).re=0 := Ray.pure _
  obtain ⟨he,hc''⟩ := hc' _ hp hi
  have hd4 : 0 < δ/4 := by linarith [hd.1]
  obtain ⟨K,hK,hk,hb'⟩ := Step61.Site.Station.measured hP he hi hd4
    (by linarith [hd.2]) (fun _ h₁ h₂ => XXZ.Step65.Station.gap hx ha h₁ h₂) (fun _ hθ => Step61.Site.Fusion.Zhou.recurrence hi hp.sinh_ne hθ)
  have hr : 0 < c*‖Complex.sinh (param x)‖ := mul_pos hc (norm_pos_iff.mpr hp.sinh_ne)
  refine ⟨_,_,frames hP he hr hc'' (fun θ hθ j => op_le hK.le (hb' θ hθ j)),
    ?_,small_radius hc hc1 hx,by positivity,growth hn hx hd.1 hb hk hK.le⟩
  rw [vertical hx]
  exact (mul_le_of_le_one_left (Orbits.pos hx).le hc1).trans (by nlinarith [Orbits.sq hx])

theorem support (hs : Statistics)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) : Segment μ :=
  system.segment hs hj hw

theorem mass (hs : Statistics)
    {r : ℝ} (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  system.orders hs hr

theorem lp (hs : Statistics) {p : ℝ≥0∞} (hl : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) :=
  system.lp hs hl ht

theorem thermal (hs : Statistics)
    (hn : Nodes) (hr : FixedRational) : ThermalLimit G :=
  system.thermal hs hn hr

theorem dimension (hs : Statistics) (hn : Nodes) (hr : FixedRational)
    {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (Metric.ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  Step70.Poisson.local_dimension_G (thermal hs hn hr) ha hj hw

end XXZ.Step65.Station
end
