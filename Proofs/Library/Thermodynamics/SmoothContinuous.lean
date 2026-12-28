import XXZ.PhaseFourSmoothEdge
import XXZ.PhaseFourGAngleWeakProbe

/-! The angular separation needed at the limit only concerns a
fixed string. The irrationality is that of the limit parameter. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles Angles.Assignment Angles.Potential Step65.Ray
variable {α a x : ℝ} {t : Contour.Extension α} {n i : ℕ} 
open Volume Volume.Window
variable {q b p f : ℕ} {w : Window n q b p f}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ}
open Harmonic Angles.Contour Fusion
attribute [local instance] XXZ.Step70.Harmonic.period

theorem offset_angle (j : ℕ) : offset t a j = (vertexAngle t a (j+t.v):ℂ)*I := by
  unfold offset theta vertexAngle atAngle
  push_cast
  ring

theorem offset_ne (hi : Irrational α) (hx : 0 < x) {j l : ℕ} (hj : j ≠ l) :
    X (x+offset t α j) ≠ X (x+offset t α l) := by
  rw [offset_angle,offset_angle]
  intro he
  have h : cylinder x (vertexAngle t α (j+t.v)) =
      cylinder x (vertexAngle t α (l+t.v)) := by
    rw [cylinder_coe,cylinder_coe]
    exact he
  rw [cylinder_iff,Prod.mk.injEq,Prod.mk.injEq] at h
  have he' := (h.resolve_right (fun hn => by linarith [hn.1])).2
  have hh := vertex_dist t α (j+t.v) (l+t.v)
  rw [he',dist_self] at hh
  exact angleShift_ne_zero hi (show ((j+t.v:ℕ):ℤ) ≠ ((l+t.v:ℕ):ℤ) by omega)
    (norm_eq_zero.mp hh.symm)

theorem offset_real (j : ℕ) : (offset t a j).re = 0 := by
  simp [offset_angle]

theorem offset_limit {β : ℕ → ℝ} (h : Tendsto β atTop (𝓝 a)) (t : Contour.Extension α)
    (j : ℕ) :
    Tendsto (fun i => offset t (β i) j) atTop (𝓝 (offset t a j)) := by
  have hb : Continuous (fun y => offset t y j) := by
    unfold offset theta evalAngle atAngle
    fun_prop
  exact hb.continuousAt.tendsto.comp h

theorem theta_limit {β : ℕ → ℝ} (h : Tendsto β atTop (𝓝 a)) (t : Contour.Extension α)
    (j : ℕ) :
    Tendsto (fun i => theta t (β i) j) atTop (𝓝 (theta t a j)) := by
  have hb : Continuous (fun y => theta t y j) := by
    unfold theta evalAngle
    fun_prop
  exact hb.continuousAt.tendsto.comp h

theorem loc_cost (hx : 0 < x) {u : ℕ → ℝ} {β : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 a))
    (t : Contour.Extension α) (j : ℕ) :
    Tendsto (fun i => siteCost (u i+theta t (β i) j)) atTop
      (𝓝 (siteCost (x+theta t a j))) := by
  have hv := (hu.ofReal.add (theta_limit hb t j)).div_const 2
  obtain ⟨h₁,h₂⟩ := hyperbolic_ne hx (evalAngle t a (j+t.v:ℕ))
  have hs := Complex.continuous_sinh.continuousAt.tendsto.comp hv
  have hc := Complex.continuous_cosh.continuousAt.tendsto.comp hv
  exact ((hc.div_const 2).div hs h₁).sub ((hs.div_const 2).div hc h₂)

end XXZ.Step70.Smooth
end
