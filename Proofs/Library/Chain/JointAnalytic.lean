import AnnalsGibbs.ClaudeTBATayA

/-! Joint analyticity in two complex variables. On a small polydisc
Cauchy's formula pairs the boundary values in the second coordinate
with the Cauchy kernel. Both are analytic one-variable functions with
values in the Banach algebra of bounded continuous functions of the angle.
We use TBA.Taylor.differentiableAt_toB for differentiation in the uniform
norm and Mathlib4 v4.36.0 (Apache 2.0) for the Cauchy integral formula. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Metric TBA.Taylor
open scoped Topology BoundedContinuousFunction

private theorem analytic_toB {c : ℂ} {r M : ℝ} (hr : 0 < r) {F : ℂ → ℝ → ℂ}
    (hc : ∀ z ∈ ball c r, Continuous (F z))
    (hb : ∀ z ∈ ball c r, ∀ t, ‖F z t‖ ≤ M)
    (hd : ∀ t, DifferentiableOn ℂ (fun z => F z t) (ball c r)) :
    AnalyticAt ℂ (fun z => toB (F z)) c := by
  refine DifferentiableOn.analyticAt (s := ball c r) ?_ (ball_mem_nhds c hr)
  intro z hz
  obtain ⟨s,hs,hi⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  exact (differentiableAt_toB hs (fun w hw => hc w (hi hw)) (fun w hw => hb w (hi hw))
    (fun t => (hd t).mono hi)).differentiableWithinAt

private theorem circle_functional (c : ℂ) (r : ℝ) :
    ∃ A : (ℝ →ᵇ ℂ) →L[ℂ] ℂ, ∀ φ : ℝ →ᵇ ℂ,
      A φ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ t in (0:ℝ)..2 * Real.pi, deriv (circleMap c r) t • φ t := by
  let k := deriv (circleMap c r)
  have hc : Continuous k := by
    rw [show k = fun t => circleMap 0 r t * Complex.I from funext (deriv_circleMap c r)]
    exact (continuous_circleMap _ _).mul continuous_const
  have hi (φ : ℝ →ᵇ ℂ) :
      IntervalIntegrable (fun t => k t • φ t) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hc.smul φ.continuous).intervalIntegrable _ _
  let L : (ℝ →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ t in (0:ℝ)..2 * Real.pi, k t • φ t
      map_add' := fun φ ψ => by
        refine Eq.trans ?_ (intervalIntegral.integral_add (hi φ) (hi ψ))
        exact intervalIntegral.integral_congr fun t _ => smul_add (k t) (φ t) (ψ t)
      map_smul' := fun a φ => by
        rw [RingHom.id_apply]
        refine Eq.trans ?_ (intervalIntegral.integral_smul a (fun t => k t • φ t))
        exact intervalIntegral.integral_congr fun t _ => smul_comm (k t) a (φ t) }
  have hL (φ : ℝ →ᵇ ℂ) : ‖L φ‖ ≤ |r| * (2 * Real.pi) * ‖φ‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |r| * ‖φ‖)
      fun t _ => ?_).trans_eq ?_
    · rw [norm_smul, show ‖k t‖ = |r| by simp [k, deriv_circleMap]]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm t) (abs_nonneg _)
    · rw [sub_zero, abs_of_pos Real.two_pi_pos]
      ring
  exact ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹ • L.mkContinuous _ hL, fun _ => rfl⟩

theorem analytic_joint {U : Set (ℂ × ℂ)} {g : ℂ × ℂ → ℂ} (hu : IsOpen U)
    (hg : DifferentiableOn ℂ g U) : AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r,hr,hs⟩ : ∃ r > 0, ∀ y ∈ ball x r, y ∈ U ∧ ‖g y‖ < ‖g x‖ + 1 :=
    Metric.eventually_nhds_iff_ball.mp ((hu.eventually_mem hx).and
      ((hg.continuousOn.continuousAt (hu.mem_nhds hx)).norm.eventually (gt_mem_nhds (lt_add_one _))))
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hsub (z : ℂ) (hz : z ∈ ball x.1 R) (w : ℂ) (hw : w ∈ closedBall x.2 R) :
      (z,w) ∈ U ∧ ‖g (z,w)‖ < ‖g x‖ + 1 := by
    apply hs
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans (half_lt_self hr),
      (mem_closedBall.mp hw).trans_lt (half_lt_self hr)⟩
  have hline (z : ℂ) (hz : z ∈ ball x.1 R) : DifferentiableOn ℂ (fun w => g (z,w))
      (closedBall x.2 R) := by
    intro w hw
    exact (DifferentiableAt.comp (g := g) (f := fun w => (z,w)) w
      (hg.differentiableAt (hu.mem_nhds (hsub z hz w hw).1))
      ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  let V := fun (z : ℂ) (t : ℝ) => g (z,circleMap x.2 R t)
  have ht (t : ℝ) := sphere_subset_closedBall (circleMap_mem_sphere x.2 hR.le t)
  have hc (z : ℂ) (hz : z ∈ ball x.1 R) : Continuous (V z) :=
    (hline z hz).continuousOn.comp_continuous (continuous_circleMap _ _) ht
  have hb (z : ℂ) (hz : z ∈ ball x.1 R) (t : ℝ) : ‖V z t‖ ≤ ‖g x‖ + 1 :=
    (hsub z hz _ (ht t)).2.le
  have hv : AnalyticAt ℂ (fun z => toB (V z)) x.1 := by
    refine analytic_toB hR hc hb fun t z hz => ?_
    exact (DifferentiableAt.comp (g := g) (f := fun z => (z,circleMap x.2 R t)) z
      (hg.differentiableAt (hu.mem_nhds (hsub z hz _ (ht t)).1))
      (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  let K := fun (w : ℂ) (t : ℝ) => (circleMap x.2 R t - w)⁻¹
  have hsep (w : ℂ) (hw : w ∈ ball x.2 (R/2)) (t : ℝ) :
      R/2 ≤ ‖circleMap x.2 R t - w‖ := by
    have he := mem_sphere.mp (circleMap_mem_sphere x.2 hR.le t)
    rw [← dist_eq_norm]
    rw [mem_ball] at hw
    linarith [dist_triangle (circleMap x.2 R t) w x.2]
  have hn (w : ℂ) (hw : w ∈ ball x.2 (R/2)) (t : ℝ) : circleMap x.2 R t - w ≠ 0 :=
    norm_pos_iff.mp ((half_pos hR).trans_le (hsep w hw t))
  have hk (w : ℂ) (hw : w ∈ ball x.2 (R/2)) : Continuous (K w) :=
    ((continuous_circleMap _ _).sub continuous_const).inv₀ (hn w hw)
  have hm (w : ℂ) (hw : w ∈ ball x.2 (R/2)) (t : ℝ) : ‖K w t‖ ≤ (R/2)⁻¹ := by
    unfold K
    rw [norm_inv, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (half_pos hR) (hsep w hw t)
  have hK : AnalyticAt ℂ (fun w => toB (K w)) x.2 := by
    refine analytic_toB (half_pos hR) hk hm fun t w hw => ?_
    exact (((differentiableAt_const _).sub differentiableAt_id).inv (hn w hw t)).differentiableWithinAt
  obtain ⟨A,hA⟩ := circle_functional x.2 R
  have ha : AnalyticAt ℂ (fun y : ℂ × ℂ => A (toB (K y.2) * toB (V y.1))) x :=
    (A.analyticAt _).comp ((hK.comp analyticAt_snd).mul (hv.comp analyticAt_fst))
  refine ha.congr ?_
  filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
  have hz : y.1 ∈ ball x.1 R := hy.1.trans (half_lt_self hR)
  have hw : y.2 ∈ ball x.2 (R/2) := hy.2
  rw [hA, inv_smul_eq_iff₀ Complex.two_pi_I_ne_zero,
    ← (hline y.1 hz).circleIntegral_sub_inv_smul (show y.2 ∈ ball x.2 R from
      hy.2.trans (half_lt_self hR))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change _ • (toB (K y.2) t * toB (V y.1) t) = _
  rw [toB_apply (hk _ hw) (hm _ hw), toB_apply (hc _ hz) (hb _ hz)]
  rfl

end XXZ.AnnalsGibbs.Original
