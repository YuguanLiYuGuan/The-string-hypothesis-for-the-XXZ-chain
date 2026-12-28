import Paper117B.PhaseZero
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
appendices/fus_roots.tex:106–114. Distances are infima over the half-integer
levels used by Booking.Numbered. For the complex distance the same levels
are embedded into ℂ along the real axis.
-/

set_option autoImplicit false
noncomputable section
namespace XXZ.Paper117B.PhaseZero
open Real Set Metric
open Step70.Angles Step70.Angles.Phase

def levels (n : ℝ) : Set ℝ := {y | Booking.Numbered id n y}

def radial (n : ℝ) (z : ℂ) : ℝ := Real.exp (-(2 * π * n * |z.im|))

variable {p : ℂ → ℂ} {L R D H b M E n σ r : ℝ} {w : ℂ}

theorem level_mem (hn : 0 < n) (k : ℤ) : ((k:ℝ) + 1/2) / n ∈ levels n :=
  ⟨k, mul_div_cancel₀ _ hn.ne'⟩

theorem levels_nonempty (hn : 0 < n) : (levels n).Nonempty := ⟨_, level_mem hn 0⟩

/-- Rounding ties do not affect the minimum distance. -/
theorem half_distance (hn : 0 < n) (x : ℝ) :
    n * infDist x (levels n) = |n*x - 1/2 - round (n*x - 1/2)| := by
  have eqn : ∀ y : ℝ, ∀ k : ℤ, n*y = k + (1:ℝ)/2 →
      n * dist x y = |n*x - 1/2 - k| := by
    intro y k hk
    rw [Real.dist_eq, ← abs_of_pos hn, ← abs_mul, mul_sub]
    simp only [abs_of_pos hn, hk]
    congr 1
    ring
  apply le_antisymm
  · have hm := level_mem hn (round (n*x - 1/2))
    exact (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hm) hn.le).trans_eq
      (eqn _ _ (mul_div_cancel₀ _ hn.ne'))
  · rw [← div_le_iff₀' hn, le_infDist (levels_nonempty hn)]
    rintro y ⟨k,hk⟩
    rw [div_le_iff₀' hn, eqn y k hk]
    exact round_le _ _

theorem nearest_level (hn : 0 < n) (x : ℝ) :
    ∃ y ∈ levels n, dist x y = infDist x (levels n) := by
  let k := round (n*x - 1/2)
  refine ⟨_, level_mem hn k, mul_left_cancel₀ hn.ne' ?_⟩
  rw [half_distance hn, Real.dist_eq, ← abs_of_pos hn, ← abs_mul, mul_sub]
  simp only [abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
  congr 1
  dsimp [k]
  ring

theorem half_distance_le (hn : 0 < n) (x : ℝ) :
    n * infDist x (levels n) ≤ 1/2 := by
  rw [half_distance hn]
  exact abs_sub_round _

theorem level_cos (hn : 0 < n) (x : ℝ) :
    Real.cos (2 * π * n * x) = 2 * Real.sin (π * n * infDist x (levels n)) ^ 2 - 1 := by
  rw [mul_assoc π n, half_distance hn, ← abs_of_pos Real.pi_pos, ← abs_mul]
  simp only [abs_of_pos Real.pi_pos]
  let k := round (n*x - 1/2)
  have harg : 2 * π * n * x = (2 * (π * (n*x - 1/2 - k)) + π) + k * (2 * π) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_two_mul_eq_one_sub]
  change -(1 - 2 * Real.sin (π * (n*x - 1/2 - k)) ^ 2) =
    2 * Real.sin |π * (n*x - 1/2 - k)| ^ 2 - 1
  rcases le_total 0 (π * (n*x - 1/2 - k)) with hx|hx
  · rw [abs_of_nonneg hx]; ring
  · rw [abs_of_nonpos hx, Real.sin_neg]; ring

theorem sq_exp_ratio (u : ℂ) (s : ℝ) (hu : u.re = ‖u‖ * (2*s^2 - 1))
    (hu0 : 0 < ‖u‖) :
    (‖1 + u‖ / max 1 ‖u‖)^2 =
      (1 - min ‖u‖ ‖u‖⁻¹)^2 + 4 * min ‖u‖ ‖u‖⁻¹ * s^2 := by
  have he : ‖1 + u‖^2 = (1 - ‖u‖)^2 + 4 * ‖u‖ * s^2 := by
    have h1 := Complex.sq_norm_sub_sq_re (1+u)
    have h2 := Complex.sq_norm_sub_sq_re u
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h1
    linear_combination h1 - h2 + 2*hu
  rw [div_pow, he]
  rcases le_total ‖u‖ 1 with h|h
  · rw [max_eq_left h, min_eq_left (h.trans ((one_le_inv₀ hu0).2 h))]
    ring
  · rw [max_eq_right h, min_eq_right (((inv_le_one₀ hu0).2 h).trans h)]
    field_simp
    ring

/-- The identity in the display at 109–111, for either sign and without
any zero-free assumption. -/
theorem phase_square (hs : σ = 1 ∨ σ = -1) (hn : 0 < n) (p : ℂ → ℂ) (w : ℂ) :
    (‖1 + exponential σ n p w‖ / max 1 ‖exponential σ n p w‖)^2 =
      (1 - radial n (p w))^2 +
      4 * radial n (p w) * Real.sin (π * n * infDist (p w).re (levels n))^2 := by
  let u := (σ:ℂ)*n*p w*(2*π*Complex.I)
  have hre : u.re = -(σ * (2*π*n) * (p w).im) := by
    simp [u, Complex.mul_re, Complex.mul_im]
    ring
  have him : u.im = σ * (2*π*n*(p w).re) := by
    simp [u, Complex.mul_re, Complex.mul_im]
    ring
  have hc : Real.cos u.im = Real.cos (2*π*n*(p w).re) := by
    rw [him]
    rcases hs with rfl|rfl <;> simp
  have hmin : min ‖exponential σ n p w‖ ‖exponential σ n p w‖⁻¹ = radial n (p w) := by
    change min ‖Complex.exp u‖ ‖Complex.exp u‖⁻¹ = _
    have hm : min (Real.exp u.re) (Real.exp (-u.re)) = Real.exp (-|u.re|) := by
      rcases le_total 0 u.re with hx|hx
      · rw [abs_of_nonneg hx, min_eq_right (Real.exp_le_exp.2 (by linarith))]
      · rw [abs_of_nonpos hx, neg_neg, min_eq_left (Real.exp_le_exp.2 (by linarith))]
    rw [Complex.norm_exp, ← Real.exp_neg, hm, hre, abs_neg, abs_mul, abs_mul,
      abs_of_pos (show 0 < 2*π*n by positivity)]
    have hσ : |σ| = 1 := by rcases hs with rfl|rfl <;> norm_num
    rw [hσ, one_mul]
    rfl
  rw [← hmin]
  refine sq_exp_ratio _ _ ?_ (by rw [exponential, Complex.norm_exp]; positivity)
  change (Complex.exp u).re = ‖Complex.exp u‖ * _
  rw [Complex.exp_re, Complex.norm_exp, hc, level_cos hn]

/-- No zero in the open disc means no half-integer level in its image ball. -/
theorem Hyp.no_level (h : Hyp p L R D H b M E) (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hr : 0 < r) (hsub : closedBall w r ⊆ rectangle L R D H)
    (hfree : ∀ z ∈ ball w r, 1 + exponential σ n p z ≠ 0) :
    b*r ≤ infDist (p w) (Complex.ofReal '' levels n) := by
  rw [le_infDist ((levels_nonempty hn).image _)]
  rintro _ ⟨y, ⟨k,hk⟩, rfl⟩
  by_contra! hlt
  obtain ⟨z,hz,he⟩ := h.ball_image hr hsub (mem_ball.2 (by rwa [dist_comm] : dist (y:ℂ) (p w) < b*r))
  exact hfree z hz (by rw [exponential, he, exponential_half hs (m := k) (y := y) (n := n) hk, add_neg_cancel])


theorem level_coordinates (hn : 0 < n) (z : ℂ) :
    (infDist z (Complex.ofReal '' levels n))^2 = infDist z.re (levels n)^2 + z.im^2 := by
  have e : ∀ y : ℝ, dist z (y:ℂ)^2 = dist z.re y ^ 2 + z.im^2 := by
    intro y
    rw [dist_eq_norm, Real.dist_eq, sq_abs]
    have h := Complex.sq_norm_sub_sq_re (z - y)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    linarith
  obtain ⟨y,hy,he⟩ := nearest_level hn z.re
  have hx : infDist z (Complex.ofReal '' levels n) = dist z (y:ℂ) := by
    refine le_antisymm (infDist_le_dist_of_mem ⟨y,hy,rfl⟩)
      ((le_infDist ((levels_nonempty hn).image _)).2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    apply le_of_sq_le_sq _ dist_nonneg
    rw [e, e, he]
    exact add_le_add_left (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem ht) 2) _
  rw [hx, e, he]

/-- The radial part controls the imaginary coordinate when ρ ≥ 1/2. -/
theorem radial_bound (hn : 0 < n) (z : ℂ) (hρ : 1/2 ≤ radial n z) :
    π * n * |z.im| ≤ 1 - radial n z := by
  have h1 : radial n z * Real.exp (2*π*n*|z.im|) = 1 := by
    rw [radial, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*π*n*|z.im|))
    (show 0 ≤ radial n z from (Real.exp_pos _).le)
  have h3 := mul_le_mul_of_nonneg_right hρ (show 0 ≤ 2*π*n*|z.im| by positivity)
  linarith only [h1,h2,h3]

theorem sine_bound (hn : 0 < n) (x : ℝ) :
    2*n*infDist x (levels n) ≤ Real.sin (π*n*infDist x (levels n)) := by
  have hπ := Real.pi_pos
  have hd : 0 ≤ infDist x (levels n) := infDist_nonneg
  have h1 : π*n*infDist x (levels n) ≤ π/2 := by
    linarith only [mul_le_mul_of_nonneg_left (half_distance_le hn x) hπ.le]
  exact le_trans (le_of_eq (by field_simp)) (Real.mul_le_sin (by positivity) h1)

/-- Both coordinates in the large-ρ case. -/
theorem phase_linear (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hρ : 1/2 ≤ radial n (p w)) :
    n * infDist (p w) (Complex.ofReal '' levels n) ≤
      ‖1 + exponential σ n p w‖ / max 1 ‖exponential σ n p w‖ := by
  have h0 : 0 ≤ infDist (p w).re (levels n) := infDist_nonneg
  have hx : n * infDist (p w).re (levels n) ≤ Real.sin (π*n*infDist (p w).re (levels n)) :=
    le_trans (by linarith only [mul_nonneg hn.le h0]) (sine_bound hn _)
  have hy : n * |(p w).im| ≤ 1 - radial n (p w) := by
    refine le_trans ?_ (radial_bound hn _ hρ)
    have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn.le hπ) (abs_nonneg _)
  have hys := pow_le_pow_left₀ (by positivity) hy 2
  rw [mul_pow, sq_abs] at hys
  have hxs := (pow_le_pow_left₀ (mul_nonneg hn.le h0) hx 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ 4 * radial n (p w) by linarith))
  rw [mul_pow] at hxs
  apply le_of_sq_le_sq _ (div_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
  rw [phase_square hs hn, mul_pow, level_coordinates hn, mul_add, add_comm]
  exact add_le_add hys hxs

/-- The lower bound of the appendix obtained by the two cases of its proof. -/
theorem Hyp.away_by_distance (h : Hyp p L R D H b M E)
    (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hsub : closedBall w r ⊆ rectangle L R D H)
    (hfree : ∀ z ∈ ball w r, 1 + exponential σ n p z ≠ 0) :
    1/2 * min 1 (n*b*r) ≤ ‖1 + exponential σ n p w‖ / max 1 ‖exponential σ n p w‖ := by
  have h0 := div_nonneg (norm_nonneg (1 + exponential σ n p w))
    (zero_le_one.trans (le_max_left (1:ℝ) ‖exponential σ n p w‖))
  rcases le_or_gt r 0 with hr|hr
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (mul_pos hn h.pos).le hr))) h0
  rcases lt_or_ge (radial n (p w)) (1/2) with hρ|hρ
  · have ht : 1/2 ≤ 1 - radial n (p w) := by linarith
    refine le_trans (mul_le_of_le_one_right (by norm_num) (min_le_left _ _)) (ht.trans ?_)
    apply le_of_sq_le_sq _ h0
    rw [phase_square hs hn]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _))
  · have hb := mul_le_mul_of_nonneg_left (h.no_level hs hn hr hsub hfree) hn.le
    rw [← mul_assoc] at hb
    refine le_trans ?_ (hb.trans (phase_linear hs hn hρ))
    have hpos := mul_pos (mul_pos hn h.pos) hr
    linarith only [hpos, min_le_right (1:ℝ) (n*b*r)]

#print axioms phase_square
#print axioms Hyp.no_level
#print axioms Hyp.away_by_distance
end XXZ.Paper117B.PhaseZero
