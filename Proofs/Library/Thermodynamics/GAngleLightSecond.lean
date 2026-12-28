import XXZ.PhaseFourGAngleLightSchwarz
import Mathlib.Analysis.Complex.HasPrimitives

/-! Step 70, step70_fusion.md §7.1.
Use a primitive of f'/f on the disc to eliminate the choice of
an analytic logarithm. Schwarz's lemma, now applied to f'/(nf),
bounds the second derivative of the logarithm. -/
noncomputable section
open Set Metric Real
namespace XXZ.Step70.Angles.Potential

variable {n : ℕ} {x : ℂ} {r K : ℝ} {f : ℂ → ℂ}

theorem LogBound.differentiable (h : LogBound n K f x) :
    DifferentiableAt ℂ (logDeriv f) x :=
  h.analytic.deriv.differentiableAt.div h.analytic.differentiableAt h.ne

theorem logDeriv_bound (hn : 0 < n) (hr : 0 < r)
    (hb : ∀ z ∈ ball x r, LogBound n K f z) :
    ‖logDeriv f x‖ / (n:ℝ) ≤ (exp (2*K)+1)/r := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball x r) :=
    fun z hz => (hb z hz).differentiable.differentiableWithinAt
  obtain ⟨L,hL,hD⟩ := hd.isExactOn_ball.with_val_at x (Complex.log (f x))
  let g (z : ℂ) := Complex.exp (L z)/f z
  have h0 (z : ℂ) (hz : z ∈ ball x r) : HasDerivAt g 0 z := by
    have hu := (hb z hz).ne
    have he := (hD z hz).cexp.div (hb z hz).analytic.differentiableAt.hasDerivAt hu
    rw [logDeriv_apply] at he
    convert he using 1
    field_simp
    ring
  refine logDeriv_bound_of_log (L:=L) hn hr (fun z hz => ⟨hD z hz,?_⟩) hb
  have hc : g z = g x := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected (fun w hw => (h0 w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (h0 w hw).deriv) hz (mem_ball_self hr)
  have hu := (hb x (mem_ball_self hr)).ne
  unfold g at hc
  rwa [hL,Complex.exp_log hu,div_self hu,div_eq_iff (hb z hz).ne,one_mul] at hc

theorem logDeriv_second (hn : 0 < n) (hr : 0 < r)
    (hb : ∀ z ∈ ball x r, LogBound n K f z) :
    ‖deriv (logDeriv f) x‖ / (n:ℝ) ≤ 8*(exp (2*K)+1)/r^2 := by
  let g (z : ℂ) := logDeriv f z/(n:ℂ)
  have hr' := half_pos hr
  have h0 (z : ℂ) (hz : z ∈ ball x (r/2)) :
      ∀ w ∈ ball z (r/2), LogBound n K f w := by
    intro w hw
    exact hb w (mem_ball.mpr (by linarith [dist_triangle w z x,mem_ball.mp hz,mem_ball.mp hw]))
  have h1 (z : ℂ) (hz : z ∈ ball x (r/2)) : ‖g z‖ ≤ (exp (2*K)+1)/(r/2) := by
    unfold g
    rw [norm_div,Complex.norm_natCast]
    exact logDeriv_bound hn hr' (h0 z hz)
  have h2 (z : ℂ) (hz : z ∈ ball x (r/2)) :
      HasDerivAt g (deriv (logDeriv f) z/(n:ℂ)) z :=
    (h0 z hz z (mem_ball_self hr')).differentiable.hasDerivAt.div_const _
  have hd : DifferentiableOn ℂ g (ball x (r/2)) :=
    fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt
  have hm : MapsTo g (ball x (r/2)) (closedBall (g x) (2*((exp (2*K)+1)/(r/2)))) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h1 z hz) (h1 x (mem_ball_self hr')))
  have hh := Complex.norm_deriv_le_div_of_mapsTo_ball hd hm hr'
  rw [(h2 x (mem_ball_self hr')).deriv,norm_div,Complex.norm_natCast] at hh
  exact hh.trans_eq (by field_simp; ring)

end XXZ.Step70.Angles.Potential
end
