import XXZ.PhaseFourGAnglePhaseCentres
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Step 70, step70_assignment.md (4). When Ψ is near −1,
subtract log(−Ψ) from its local logarithm. The quantitative inverse
estimate for the phase then locates a nearby zero of 1+Ψ. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {x : ℂ} {σ n η c C r : ℝ} {f p : ℂ → ℂ}

theorem scale_small_log (hs : σ = 1 ∨ σ = -1) (hn : 1 ≤ n)
    {u : ℂ} (hu : ‖1+u‖ ≤ 1/2) :
    ‖scale σ n (Complex.log (-u))‖ ≤ ‖1+u‖/4 := by
  have hp := zero_lt_one.trans_le hn
  have h0 := Complex.norm_log_one_add_half_le_self
    (show ‖-(1+u)‖ ≤ 1/2 by rw [norm_neg]; exact hu)
  rw [show 1 + -(1+u) = -u by ring,norm_neg] at h0
  rw [scale,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul,
    norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pi_pos,abs_of_pos hp,
    div_le_iff₀ (by positivity : 0 < 2*π*n)]
  have hπ : 6 ≤ 2*π*n := by
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ 2*π) hn
    linarith [pi_gt_three]
  linarith [mul_le_mul_of_nonneg_left hπ (norm_nonneg (1+u))]

theorem Disc.zero_of_small (h : Disc p x (η/2) c C) (hs : σ = 1 ∨ σ = -1) (hn : 1 ≤ n)
    (he : ∀ z ∈ closedBall x (η/2), f z = exponential σ n p z)
    (hu : ‖1+f x‖ ≤ 1/2) (hv : ‖1+f x‖ ≤ c*η) :
    ∃ z ∈ closedBall x (η/2), 1+f z = 0 := by
  let y := p x - scale σ n (Complex.log (-f x))
  have hy : dist (p x) y ≤ c/2*(η/2) := by
    rw [dist_eq_norm,show p x-y = scale σ n (Complex.log (-f x)) by unfold y; ring]
    exact (scale_small_log hs hn hu).trans (by linarith)
  obtain ⟨z,⟨hz,hp⟩,_⟩ := h.exists_eq hy
  have hf : f x ≠ 0 := by
    rw [he x h.center,exponential]
    exact Complex.exp_ne_zero _
  have hπ := scale_exp hs (zero_lt_one.trans_le hn) (Complex.log (-f x))
  have h1 : (σ:ℂ)*n*p z*(2*π*Complex.I) =
      (σ:ℂ)*n*p x*(2*π*Complex.I)-Complex.log (-f x) := by
    rw [hp]
    unfold y
    linear_combination -hπ
  refine ⟨z,hz,?_⟩
  rw [he z hz,exponential,h1,Complex.exp_sub,Complex.exp_log (neg_ne_zero.mpr hf),
    show Complex.exp ((σ:ℂ)*n*p x*(2*π*Complex.I)) = f x from (he x h.center).symm,
    div_neg,div_self hf,add_neg_cancel]

theorem Disc.boundary_estimate (h : Disc p x (η/2) c C) (hs : σ = 1 ∨ σ = -1)
    (hn : 1 ≤ n) (hη : η ≤ 1)
    (he : ∀ z ∈ closedBall x (η/2), f z = exponential σ n p z)
    (hsep : ∀ z : ℂ, 1+f z = 0 → η ≤ dist z x) :
    min 1 c / 4 * η * max 1 ‖f x‖ ≤ ‖1+f x‖ := by
  have hp : 0 < η := by linarith [h.radius]
  have hc : 0 ≤ min 1 c := le_min zero_le_one h.lower.le
  have hnorm : max 1 ‖f x‖ ≤ 1+‖1+f x‖ := by
    refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
    have h0 := norm_sub_le (1+f x) 1
    rw [add_sub_cancel_left,norm_one] at h0
    exact h0.trans_eq (add_comm _ _)
  by_cases hu : ‖1+f x‖ ≤ 1/2
  · have hv : c*η < ‖1+f x‖ := by
      by_contra! hsmall
      obtain ⟨z,hz,h0⟩ := h.zero_of_small hs hn he hu hsmall
      linarith [hsep z h0,mem_closedBall.mp hz]
    have h1 : max 1 ‖f x‖ ≤ 4 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ min 1 c / 4 * η from mul_nonneg (div_nonneg hc (by norm_num)) hp.le)
    linarith [mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) c) hp.le]
  · have h2 : min 1 c / 4 * η ≤ 1/4 := by
      have h3 := mul_le_mul (min_le_left (1:ℝ) c) hη hp.le zero_le_one
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ max 1 ‖f x‖)).trans ?_
    linarith

theorem boundary_estimate (hs : σ = 1 ∨ σ = -1)
    (hn : 1 ≤ n) (hp : 0 < η) (hη : η ≤ 1) (hr : η/2 < r) (hc : 0 < c)
    (hd : ∀ z ∈ ball x r, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hl : ∀ z ∈ closedBall x (η/2), c ≤ (scale σ n (logDeriv f z)).re)
    (hu : ∀ z ∈ closedBall x (η/2), ‖scale σ n (logDeriv f z)‖ ≤ C)
    (hsep : ∀ z : ℂ, 1+f z = 0 → η ≤ dist z x) :
    min 1 c / 4 * η * max 1 ‖f x‖ ≤ ‖1+f x‖ := by
  have hr' := (half_pos hp).trans hr
  obtain ⟨L,_,hD⟩ := log_on_ball hr' hd
    (Complex.exp_log (hd x (mem_ball_self hr')).2)
  let p := fun z => scale σ n (L z)
  have h₁ (z : ℂ) (hz : z ∈ closedBall x (η/2)) :
      HasDerivAt p (scale σ n (logDeriv f z)) z :=
    scale_deriv (hD z (closedBall_subset_ball hr hz)).1 σ n
  have h₂ : Disc p x (η/2) c C := by
    refine ⟨half_pos hp,hc,fun z hz => (h₁ z hz).differentiableAt,?_,?_⟩
    · intro z hz
      rw [(h₁ z hz).deriv]
      exact hl z hz
    · intro z hz
      rw [(h₁ z hz).deriv]
      exact hu z hz
  refine h₂.boundary_estimate hs hn hη ?_ hsep
  intro z hz
  rw [exponential,show p z = scale σ n (L z) from rfl,
    scale_exp hs (zero_lt_one.trans_le hn),(hD z (closedBall_subset_ball hr hz)).2]

end XXZ.Step70.Angles.Phase
end

noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment Contour.Extension

variable {α l M C r : ℝ} {j : ℕ} {F : ℕ → Factors}

/-- Bound (4), uniformly for points in a fixed narrower neighborhood
of the real segment. No assumption on a minimum distance between
distinct complex zeros is needed. -/
theorem Limits.boundary (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ w ∈ ball (a:ℂ) b,
      (∀ z : ℂ, 1+(F n).psi z = 0 → minRadius n ≤ dist z w) →
        K * minRadius n * max 1 ‖(F n).psi w‖ ≤ ‖1+(F n).psi w‖ := by
  let t := atRow hα hi j
  have hf : ∀ᶠ n in atTop, OnSegment (F n).psi l M := by
    filter_upwards [hd] with n hn a ha
    have hp := hn a ha _ (mem_ball_self hr)
    exact ⟨hp.1,hp.2.1⟩
  have ha : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, AnalyticAt ℂ (F n).psi x :=
    hf.mono (fun _ hn x hx => (hn x hx).1)
  obtain ⟨c,_,hc,_,hs⟩ := phaseDerivative_bounds hα hi j hl (h.realPhase_deriv ha)
  obtain ⟨ρ,hρ,hu,hq⟩ := uniform_lower_radius hr hc hC
  have ht : Tendsto (fun n : ℕ => minRadius n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using minRadius_power_limit 0
  refine ⟨ρ/2,min 1 (c/2)/4,half_pos hρ,by positivity,?_⟩
  filter_upwards [hd,hf,hs,eventually_ge_atTop 1,ht.eventually_lt_const hρ,
    ht.eventually_lt_const zero_lt_one] with n hn hseg hpos hN hη hη' x hx w hw hsep
  let q := fun y => scale t.σ n (logDeriv (F n).psi y)
  have hdiff (y : ℂ) (hy : y ∈ ball (x:ℂ) r) : DifferentiableAt ℂ q y := by
    obtain ⟨h1,h2,_⟩ := hn x hx y hy
    exact ((h1.deriv.differentiableAt.div h1.differentiableAt h2).const_mul _).div_const _
  have hv : c < (q x).re := by
    have he := (hpos x hx).1
    rw [hseg.phase_deriv hx,rate] at he
    unfold q
    rw [scale_re]
    exact he.trans_eq (by ring)
  have hd' : closedBall w (ρ/2) ⊆ ball (x:ℂ) ρ :=
    closedBall_subset_ball' (by linarith [mem_ball.mp hw])
  have hr' : minRadius n / 2 < ρ/2 := by linarith
  have hw' : closedBall w (minRadius n/2) ⊆ ball (x:ℂ) ρ :=
    (closedBall_subset_closedBall hr'.le).trans hd'
  refine boundary_estimate (C:=C) t.sign (Nat.one_le_cast.mpr hN) (exp_pos _) hη'.le hr'
    (half_pos hc) ?_ ?_ ?_ hsep
  · intro z hz
    have h0 := hn x hx z (ball_subset_ball hu.le (hd' (ball_subset_closedBall hz)))
    exact ⟨h0.1,h0.2.1⟩
  · intro z hz
    exact hq q x hdiff (fun y hy => (hn x hx y hy).2.2) hv z (hw' hz)
  · intro z hz
    exact (hn x hx z (ball_subset_ball hu.le (hw' hz))).2.2

end XXZ.Step70.Angles.Phase
end
