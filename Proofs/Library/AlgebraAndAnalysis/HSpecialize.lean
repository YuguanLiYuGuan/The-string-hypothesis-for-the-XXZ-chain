import XXZ.Paper93BHRadius
/-! A.3. Pass a divided difference in the site direction through a
removable point in the angular parameter. No uniform bound on the
inverse Jacobian in the unscaled variables is assumed. -/
noncomputable section
open Complex Filter Metric
open scoped Topology
namespace XXZ.Paper93B.H
variable {d : ℕ} {r : ℝ} {b a : ℂ}
set_option maxHeartbeats 1200000

lemma site_quotient {f : ℂ → ℂ} (hr : 0 < r)
    (ha : ∀ t ∈ closedBall (0:ℂ) r, AnalyticAt ℂ f t ∧ ‖f t‖ ≤ 1)
    (ht : Tendsto (fun t => (-(t^d))⁻¹ * f t) (𝓝[≠] (0:ℂ)) (𝓝 b))
    {t : ℂ} (h : t ∈ ball (0:ℂ) r) (hne : t ≠ 0) :
    dist ((-(t^d))⁻¹ * f t) b ≤ (2*((r^d)⁻¹)/r)*‖t‖ := by
  let G := fun t : ℂ => (-(t^d))⁻¹ * f t
  have h₀ : HS.fill G 0 = b := ht.limUnder_eq
  have hm : MeromorphicAt G 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => -(z^d)) 0 by fun_prop).meromorphicAt.inv.mul
      (ha 0 (mem_closedBall_self hr.le)).1.meromorphicAt
  have hv := ht.norm.eventually (gt_mem_nhds (show ‖b‖ < ‖b‖+1 by linarith))
  have hc : DiffContOnCl ℂ (HS.fill G) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl_ball ?_ subset_rfl
    intro x hx
    by_cases he : x = 0
    · subst x
      exact (HS.fill_axis hm rfl (hv.mono (fun _ hu _ => hu.le))).1.differentiableAt.differentiableWithinAt
    exact (HS.fill_regular ((show AnalyticAt ℂ (fun t : ℂ => -(t^d)) x by fun_prop).inv
      (neg_ne_zero.mpr (pow_ne_zero d he)) |>.mul (ha x hx).1)).differentiableAt.differentiableWithinAt
  have he (x : ℂ) (hx : x ∈ closedBall (0:ℂ) r) (hn : x ≠ 0) : HS.fill G x = G x := by
    exact HS.fill_eq (((show AnalyticAt ℂ (fun t : ℂ => -(t^d)) x by fun_prop).inv
      (neg_ne_zero.mpr (pow_ne_zero d hn)) |>.mul (ha x hx).1)).continuousAt
  have hb (x : ℂ) (hx : x ∈ ball (0:ℂ) r) : ‖HS.fill G x‖ ≤ (r^d)⁻¹ := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_ (subset_closure hx)
    intro z hz
    have hs := frontier_ball_subset_sphere hz
    have h' := mem_sphere_zero_iff_norm.mp hs
    have hh := sphere_subset_closedBall hs
    rw [he z hh (norm_pos_iff.mp (h'.symm ▸ hr : 0 < ‖z‖))]
    unfold G
    rw [norm_mul,norm_inv,norm_neg,norm_pow,h']
    exact mul_le_of_le_one_right (by positivity) (ha z hh).2
  have hd : Set.MapsTo (HS.fill G) (ball 0 r) (closedBall (HS.fill G 0) (2*((r^d)⁻¹))) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb x hx) (hb _ (mem_ball_self hr)))
  have hd' := dist_le_div_mul_dist_of_mapsTo_ball hc.differentiableOn hd h
  rw [he t (ball_subset_closedBall h) hne,h₀,dist_zero_right] at hd'
  exact hd'

theorem specialize {F : ℂ × ℂ → ℂ} {b : ℂ → ℂ}
    (ha : AnalyticAt ℂ F (a,0)) (h₀ : F (a,0) = 0) (hb : ContinuousAt b a)
    (hf : ∃ᶠ z in 𝓝 a, Tendsto (fun t => (-(t^d))⁻¹ * F (z,t)) (𝓝[≠] (0:ℂ)) (𝓝 (b z))) :
    Tendsto (fun t => (-(t^d))⁻¹ * F (a,t)) (𝓝[≠] (0:ℂ)) (𝓝 (b a)) := by
  have hs := ha.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖F (a,0)‖ < 1 by rw [h₀,norm_zero];norm_num))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hs)
  let R := r/2
  have hR : 0 < R := half_pos hr
  have hu (z t : ℂ) (hz : z ∈ ball a R) (ht : t ∈ closedBall (0:ℂ) R) :
      AnalyticAt ℂ F (z,t) ∧ ‖F (z,t)‖ ≤ 1 := by
    have h : (z,t) ∈ ball (a,0) r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp hz).trans (half_lt_self hr),(mem_closedBall.mp ht).trans_lt (half_lt_self hr)⟩
    exact ⟨(hr' h).1,(hr' h).2.le⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun t : ℂ => 2*((R^d)⁻¹)/R*‖t‖) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℂ => 2*((R^d)⁻¹)/R*‖t‖) 0 := by fun_prop
    have hv := hc.tendsto
    simp only [norm_zero,mul_zero] at hv
    exact hv.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR),self_mem_nhdsWithin] with t ht' hn
  have hv := (hu a t (mem_ball_self hR) (ball_subset_closedBall ht')).1.continuousAt
  have hh : ContinuousAt (fun z => F (z,t)) a := hv.comp_of_eq
    (show ContinuousAt (fun z : ℂ => (z,t)) a by fun_prop) rfl
  have hc : ContinuousAt (fun z => dist ((-(t^d))⁻¹ * F (z,t)) (b z)) a :=
    (continuousAt_const.mul hh).dist hb
  refine le_of_tendsto_of_frequently hc.tendsto ?_
  have hh' : ∀ᶠ z in 𝓝 a, z ∈ ball a R := ball_mem_nhds a hR
  apply (hf.and_eventually hh').mono
  intro z hz
  exact site_quotient (f:=fun t => F (z,t)) hR (fun y hy =>
    ⟨(hu z y hz.2 hy).1.comp_of_eq (show AnalyticAt ℂ (fun x => (z,x)) y by fun_prop) rfl,
     (hu z y hz.2 hy).2⟩) hz.1 ht' hn

end XXZ.Paper93B.H

