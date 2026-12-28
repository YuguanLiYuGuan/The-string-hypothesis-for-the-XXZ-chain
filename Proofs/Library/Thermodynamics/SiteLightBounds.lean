import XXZ.PhaseFourSiteLightLog
import XXZ.PhaseFourGAngleLightSecond

/-! Step 69 §7. The product and the separate exponential upper
bounds give local bounds for the logarithms. The first two
derivative estimates then give all the required compactness. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
open Angles.Potential
variable {S : Set ℂ} {F : ℕ → ℂ → ℂ}

def Regular (F : ℕ → ℂ → ℂ) (S : Set ℂ) :=
  ∀ z ∈ S, ∃ K r : ℝ, 0<r ∧ ∀ᶠ n in atTop, ∀ w ∈ ball z r, LogBound n K (F n) w

theorem Regular.directional (h : Regular F S) : Derivatives (values F) (gradients F) S := by
  intro z hz
  obtain ⟨K,r,hr,he⟩ := h z hz
  exact ⟨r,hr,he.mono fun n hn w hw => log_normed (hn w hw).analytic.differentiableAt (hn w hw).ne⟩

theorem Regular.bounded (h : Regular F S) : Bounded (gradients F) S := by
  intro z hz
  obtain ⟨K,r,hr,he⟩ := h z hz
  refine ⟨((exp (2*K)+1)/r)/2,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn h₀
  rw [gradients,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,mul_comm (2:ℝ),
    ←div_div]
  exact div_le_div_of_nonneg_right (logDeriv_bound h₀ hr hn) (by norm_num)

theorem Regular.differentiable (h : Regular F S) (hs : IsOpen S) :
    ∀ z ∈ S, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ S ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (gradients F n) U := by
  intro z hz
  obtain ⟨K,r,hr,he⟩ := h z hz
  refine ⟨ball z r ∩ S,isOpen_ball.inter hs,⟨mem_ball_self hr,hz⟩,inter_subset_right,?_⟩
  filter_upwards [he] with n hn w hw
  exact ((hn w hw.1).differentiable.div_const _).differentiableWithinAt

theorem Regular.oscillation (h : Regular F S) : Oscillation (gradients F) S := by
  intro z hz ε hε
  obtain ⟨K,r,hr,he⟩ := h z hz
  let B := 8*(exp (2*K)+1)/(r/2)^2
  have hb : 0 < B := by unfold B;positivity
  refine ⟨min (r/2) (ε/B),lt_min (half_pos hr) (div_pos hε hb),?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn h₀ w hw
  have hh (v : ℂ) (hv : v ∈ ball z (r/2)) :
      ∀ u ∈ ball v (r/2), LogBound n K (F n) u :=
    fun u hu => hn u (mem_ball.mpr (by linarith [dist_triangle u v z,mem_ball.mp hv,mem_ball.mp hu]))
  have ht (v : ℂ) (hv : v ∈ ball z (r/2)) : ‖deriv (gradients F n) v‖ ≤ B := by
    have hd := ((hh v hv v (mem_ball_self (half_pos hr))).differentiable.hasDerivAt).div_const
      (2*n:ℂ)
    unfold gradients
    rw [hd.deriv,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,mul_comm (2:ℝ),
      ←div_div]
    exact (div_le_div_of_nonneg_right (logDeriv_second h₀ (half_pos hr) (hh _ hv))
      (by norm_num : (0:ℝ)≤2)).trans (half_le_self hb.le)
  have hv (v : ℂ) (hv : v ∈ ball z (r/2)) : DifferentiableAt ℂ (gradients F n) v :=
    (hh v hv v (mem_ball_self (half_pos hr))).differentiable.div_const _
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball.mp hw)
  rw [dist_eq_norm]
  refine ((convex_ball z (r/2)).norm_image_sub_le_of_norm_deriv_le hv ht
    (mem_ball_self (half_pos hr)) (mem_ball.mpr h₁)).trans_lt ?_
  rw [←dist_eq_norm,mul_comm]
  exact (lt_div_iff₀ hb).mp h₂

end XXZ.Step70.Fusion.Band.Single
end
