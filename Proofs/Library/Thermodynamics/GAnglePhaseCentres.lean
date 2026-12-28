import XXZ.PhaseFourGAnglePhaseZeros
import Mathlib.Analysis.Complex.HasPrimitives

/-! Step 70, step70_assignment.md §2. Integrate the logarithmic
derivative in a disc, using the real-axis logarithm at its center.
Convert the analytic and derivative estimates to the hypotheses for
a unique simple zero near a numbered center. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {f : ℂ → ℂ} {x v : ℂ} {r R c C σ n : ℝ}

theorem log_on_ball (hr : 0 < r)
    (ha : ∀ z ∈ ball x r, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hv : Complex.exp v = f x) :
    ∃ L : ℂ → ℂ, L x = v ∧
      ∀ z ∈ ball x r, HasDerivAt L (logDeriv f z) z ∧ Complex.exp (L z) = f z := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball x r) := by
    intro z hz
    obtain ⟨hf,hn⟩ := ha z hz
    exact (hf.deriv.differentiableAt.div hf.differentiableAt hn).differentiableWithinAt
  obtain ⟨L,hL,hD⟩ := hd.isExactOn_ball.with_val_at x v
  let g (z : ℂ) := f z * Complex.exp (-L z)
  have h0 (z : ℂ) (hz : z ∈ ball x r) : HasDerivAt g 0 z := by
    obtain ⟨hf,hn⟩ := ha z hz
    have he : deriv f z * Complex.exp (-L z) +
        f z * (Complex.exp (-L z) * (-logDeriv f z)) = 0 := by
      rw [logDeriv_apply]
      field_simp
      ring
    rw [← he]
    exact hf.differentiableAt.hasDerivAt.mul (hD z hz).neg.cexp
  have h1 : g x = 1 := by
    rw [show g x = f x * Complex.exp (-L x) from rfl,hL,Complex.exp_neg,hv,
      mul_inv_cancel₀ (ha x (mem_ball_self hr)).2]
  refine ⟨L,hL,fun z hz => ⟨hD z hz,?_⟩⟩
  have he : g z = g x := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected (fun w hw => (h0 w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (h0 w hw).deriv) hz (mem_ball_self hr)
  rw [h1] at he
  change f z * Complex.exp (-L z) = 1 at he
  rw [Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _),one_mul] at he
  exact he.symm

def scale (σ n : ℝ) (w : ℂ) := (-Complex.I)*(σ:ℂ)*w/(2*π*n)

theorem scale_re (σ n : ℝ) (w : ℂ) :
    (scale σ n w).re = σ*w.im/(2*π*n) := by
  rw [scale,show (2:ℂ)*π*n = ((2*π*n:ℝ):ℂ) by simp]
  rw [Complex.div_ofReal_re]
  simp [Complex.mul_re,Complex.mul_im]

theorem scale_im (σ n : ℝ) (w : ℂ) :
    (scale σ n w).im = -(σ*w.re)/(2*π*n) := by
  rw [scale,show (2:ℂ)*π*n = ((2*π*n:ℝ):ℂ) by simp]
  rw [Complex.div_ofReal_im]
  simp [Complex.mul_re,Complex.mul_im]

theorem scale_exp (hs : σ = 1 ∨ σ = -1) (hn : 0 < n) (w : ℂ) :
    (σ:ℂ)*n*scale σ n w*(2*π*Complex.I) = w := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hp : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  unfold scale
  rcases hs with rfl|rfl <;> push_cast <;> field_simp <;>
    linear_combination -w * Complex.I_sq

theorem scale_deriv {L : ℂ → ℂ} {w z : ℂ} (h : HasDerivAt L w z) (σ n : ℝ) :
    HasDerivAt (fun a => scale σ n (L a)) (scale σ n w) z :=
  (h.const_mul _).div_const _

theorem numbered_simple_zero {l M a : ℝ}
    (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hR : 0 < R) (hr : R < r) (hc : 0 < c) (hsmall : n*C*(2*R) < 1)
    (ha : a ∈ Icc l M) (hf : OnSegment f l M)
    (hd : ∀ z ∈ ball (a:ℂ) r, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hl : ∀ z ∈ closedBall (a:ℂ) R, c ≤ (scale σ n (logDeriv f z)).re)
    (hu : ∀ z ∈ closedBall (a:ℂ) R, ‖scale σ n (logDeriv f z)‖ ≤ C)
    (he : |log ‖f a‖| ≤ π*n*c*R)
    (hm : Booking.Numbered (realPhase σ n l f) n a) :
    ∃ z ∈ closedBall (a:ℂ) R, 1+f z = 0 ∧ deriv (fun w => 1+f w) z ≠ 0 ∧
      ∀ w ∈ closedBall (a:ℂ) R, 1+f w = 0 → w = z := by
  have hv := hf.exp_lift ha
  obtain ⟨L,hL,hD⟩ := log_on_ball (hR.trans hr) hd hv
  let p := fun z => scale σ n (L z)
  have h₁ (z : ℂ) (hz : z ∈ closedBall (a:ℂ) R) :
      HasDerivAt p (scale σ n (logDeriv f z)) z :=
    scale_deriv (hD z (closedBall_subset_ball hr hz)).1 σ n
  have h₂ : Disc p (a:ℂ) R c C := by
    refine ⟨hR,hc,fun z hz => (h₁ z hz).differentiableAt,?_,?_⟩
    · intro z hz
      rw [(h₁ z hz).deriv]
      exact hl z hz
    · intro z hz
      rw [(h₁ z hz).deriv]
      exact hu z hz
  refine h₂.one_zero hs hn hsmall ?_ ?_ ?_
  · unfold p
    rw [hL,scale_re]
    exact hm
  · intro z hz
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hr hz)] with w hw
    rw [exponential,show p w = scale σ n (L w) from rfl,scale_exp hs hn,(hD w hw).2]
  · rw [← hv,Complex.norm_exp,log_exp] at he
    unfold p
    rw [hL,scale_im,abs_div,abs_neg,abs_mul,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,
      one_mul,abs_of_pos (by positivity : 0 < 2*π*n),div_le_iff₀ (by positivity : 0 < 2*π*n)]
    exact he.trans_eq (by ring)

end XXZ.Step70.Angles.Phase
end

/-! Step 70, step70_assignment.md §§1–2. The modulus error
D exp(−n^(3/4)) yields one simple zero inside the prescribed
superpolynomial radius for each numbered center in a fixed interval. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment

def fusionError (n : ℝ) := exp (-(n^((3:ℝ)/4)))

theorem fusionError_le :
    ∀ᶠ n : ℕ in atTop, fusionError n ≤ minRadius n := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<3/4)).bound one_pos
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht] with n hn
  have h1 : (log (n:ℝ))^2 ≤ (n:ℝ)^((3:ℝ)/4) := by
    simpa only [Real.norm_eq_abs,one_mul,Real.rpow_two,abs_of_nonneg (sq_nonneg (log (n:ℝ))),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn
  exact exp_le_exp.mpr (neg_le_neg h1)

theorem log_modulus_bound {u δ : ℝ} (h : |u-1| ≤ δ) (hd : δ ≤ 1/2) :
    |log u| ≤ 2*δ := by
  have hp := (abs_nonneg _).trans h
  rw [abs_le] at h
  have hu : 0 < u := by linarith
  have h1 := log_le_sub_one_of_pos hu
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at h2
  have h3 : u⁻¹ ≤ 2*δ+1 := by
    rw [inv_le_iff_one_le_mul₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ u by linarith) hp]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {c C D r : ℝ}

theorem required_radius (hc : 0 < c) (hD : 0 ≤ D) (hr : 0 < r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ assignmentError n < r ∧
      n*C*(2*assignmentError n) < 1 ∧ D*fusionError n ≤ 1/2 ∧
      2*(D*fusionError n) ≤ π*n*c*assignmentError n := by
  have h1 : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using assignmentError_limit 0
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)*C*(2*assignmentError n)) atTop (𝓝 0) := by
    have ht := (assignmentError_limit 1).const_mul (2*C)
    rw [mul_zero] at ht
    exact ht.congr fun n => by ring
  have h3 : Tendsto (fun n : ℕ => D*minRadius n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,mul_zero] using (minRadius_power_limit 0).const_mul D
  have ht : Tendsto (fun n : ℕ => (π*c)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos pi_pos hc)
  filter_upwards [eventually_gt_atTop 0,h1.eventually_lt_const hr,
      h2.eventually_lt_const zero_lt_one,h3.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      fusionError_le,ht.eventually (eventually_ge_atTop (2*D))] with n hn hR hsmall hδ hle h4
  have he := mul_le_mul_of_nonneg_left hle hD
  refine ⟨hn,hR,hsmall,he.trans hδ.le,?_⟩
  have hv : 0 ≤ assignmentError n := (exp_pos _).le
  have hu : assignmentError n ≤ 1 := exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  have h5 : minRadius n ≤ assignmentError n := by
    rw [← assignmentError_sq,sq]
    exact mul_le_of_le_one_right hv hu
  have h6 := mul_le_mul_of_nonneg_right h4 hv
  linarith [mul_le_mul_of_nonneg_left h5 hD]

theorem numbered_roots {σ l M : ℝ} {F : ℕ → ℂ → ℂ}
    (hs : σ = 1 ∨ σ = -1) (hc : 0 < c) (hD : 0 ≤ D) (hr : 0 < r)
    (hf : ∀ᶠ n : ℕ in atTop, OnSegment (F n) l M)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r, AnalyticAt ℂ (F n) z ∧ F n z ≠ 0)
    (hderiv : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      c ≤ (scale σ n (logDeriv (F n) z)).re ∧ ‖scale σ n (logDeriv (F n) z)‖ ≤ C)
    (hmod : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, |‖F n a‖ - 1| ≤ D * fusionError n) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, Booking.Numbered (realPhase σ n l (F n)) n a →
      ∃ z ∈ closedBall (a:ℂ) (assignmentError n), 1+F n z = 0 ∧
        deriv (fun w => 1+F n w) z ≠ 0 ∧
        ∀ w ∈ closedBall (a:ℂ) (assignmentError n), 1+F n w = 0 → w = z := by
  filter_upwards [required_radius hc hD hr C,hf,hd,hderiv,hmod]
    with n hsize hF hreg hb he a ha hm
  obtain ⟨hn,hR,hsmall,hδ,hε⟩ := hsize
  exact numbered_simple_zero hs (Nat.cast_pos.mpr hn) (exp_pos _) hR hc hsmall ha hF (hreg a ha)
    (fun z hz => (hb a ha z (closedBall_subset_ball hR hz)).1)
    (fun z hz => (hb a ha z (closedBall_subset_ball hR hz)).2)
    ((log_modulus_bound (he a ha) hδ).trans hε) hm

end XXZ.Step70.Angles.Phase
end

/-! The real lower bound from (18) suffices if the normalized
logarithmic derivative is bounded throughout a fixed strip.
Cauchy's estimate gives a common smaller radius. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment Contour.Extension

variable {r c C : ℝ}

theorem uniform_lower_radius (hr : 0 < r) (hc : 0 < c) (hC : 0 < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∀ (q : ℂ → ℂ) (x : ℂ),
      (∀ z ∈ ball x r, DifferentiableAt ℂ q z) →
      (∀ z ∈ ball x r, ‖q z‖ ≤ C) → c < (q x).re →
        ∀ z ∈ ball x ρ, c/2 ≤ (q z).re := by
  let K := C/(r/2)
  have hK : 0 < K := div_pos hC (half_pos hr)
  let ρ := min (r/2) (c/2/K)
  have hρ : 0 < ρ := lt_min (half_pos hr) (div_pos (half_pos hc) hK)
  have hu : ρ ≤ r/2 := min_le_left _ _
  have hv : ρ*K ≤ c/2 := (le_div_iff₀ hK).mp (min_le_right _ _)
  refine ⟨ρ,hρ,by linarith,?_⟩
  intro q x hd hb he z hz
  have hd' (w : ℂ) (hw : w ∈ ball x ρ) : ‖deriv q w‖ ≤ K := by
    have h0 := mem_ball.mp hw
    have hs : closedBall w (r/2) ⊆ ball x r := closedBall_subset_ball' (by linarith)
    have hg : DiffContOnCl ℂ q (ball w (r/2)) :=
      ⟨fun y hy => (hd y (hs (ball_subset_closedBall hy))).differentiableWithinAt,
       fun y hy => (hd y (hs (closure_ball_subset_closedBall hy))).continuousAt.continuousWithinAt⟩
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hg
      (fun y hy => hb y (hs (sphere_subset_closedBall hy)))
  have h1 := (convex_ball x ρ).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => hd y (ball_subset_ball (show ρ ≤ r by linarith) hy))
    hd' hz (mem_ball_self hρ)
  have h2 := mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hK.le
  rw [norm_sub_rev x z] at h1
  rw [dist_eq_norm] at h2
  have h3 := Complex.re_le_norm (q x-q z)
  rw [Complex.sub_re] at h3
  linarith

variable {α l M D : ℝ} {j : ℕ} {F : ℕ → Factors}

theorem Limits.numbered_roots (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hD : 0 ≤ D)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hmod : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, |‖(F n).psi a‖ - 1| ≤ D * fusionError n) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      Booking.Numbered (realPhase (atRow hα hi j).σ n l (F n).psi) n a →
      ∃ z ∈ closedBall (a:ℂ) (assignmentError n), 1+(F n).psi z = 0 ∧
        deriv (fun w => 1+(F n).psi w) z ≠ 0 ∧
        ∀ w ∈ closedBall (a:ℂ) (assignmentError n), 1+(F n).psi w = 0 → w = z := by
  let t := atRow hα hi j
  have hf : ∀ᶠ n in atTop, OnSegment (F n).psi l M := by
    filter_upwards [hd] with n hn a ha
    have hp := hn a ha _ (mem_ball_self hr)
    exact ⟨hp.1,hp.2.1⟩
  have ha : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, AnalyticAt ℂ (F n).psi x :=
    hf.mono (fun _ hn x hx => (hn x hx).1)
  obtain ⟨c,_,hc,_,hs⟩ := phaseDerivative_bounds hα hi j hl (h.realPhase_deriv ha)
  obtain ⟨ρ,hρ,hu,hq⟩ := uniform_lower_radius hr hc hC
  refine Phase.numbered_roots (F:=fun n => (F n).psi) (C:=C) t.sign (half_pos hc) hD hρ hf ?_ ?_ hmod
  · filter_upwards [hd] with n hn x hx z hz
    have h0 := hn x hx z (ball_subset_ball hu.le hz)
    exact ⟨h0.1,h0.2.1⟩
  filter_upwards [hd,hf,hs] with n hn hseg hpos x hx z hz
  let q := fun w => scale t.σ n (logDeriv (F n).psi w)
  have hdiff (w : ℂ) (hw : w ∈ ball (x:ℂ) r) : DifferentiableAt ℂ q w := by
    obtain ⟨h1,h2,_⟩ := hn x hx w hw
    exact ((h1.deriv.differentiableAt.div h1.differentiableAt h2).const_mul _).div_const _
  have hv : c < (q x).re := by
    have he := (hpos x hx).1
    rw [hseg.phase_deriv hx,rate] at he
    unfold q
    rw [scale_re]
    exact he.trans_eq (by ring)
  exact ⟨hq q x hdiff (fun w hw => (hn x hx w hw).2.2) hv z hz,
    (hn x hx z (ball_subset_ball hu.le hz)).2.2⟩

end XXZ.Step70.Angles.Phase
end
