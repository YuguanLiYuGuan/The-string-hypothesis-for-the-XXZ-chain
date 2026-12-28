import AnnalsGibbs.ClaudeTBATrunc
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
Circular means (13b_precision.tex:219-227).  log max(|w-a|, r) is the mean of log|·-a| over the circle of radius r about w.  More
generally let f be holomorphic near the closed disc and let the points p_i contain its zeros with multiplicity.  By Jensen's
formula the mean of log|f| exceeds log|f(w)| at most by the cost of the points, and it is never smaller.  The circular means of a
continuous function converge to it uniformly on compact sets.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Real (circleAverage circleAverage_mono circleAverage_const circleAverage_fun_add circleAverage_mono_on_of_le_circle
  circleAverage_congr_codiscreteWithin circleAverage_map_add_const circleAverage_congr_sphere circleAverage_eq_integral_add)

/-! ### Means of logarithms -/

/-- **The truncated logarithm is a circular mean**: log max(|w-a|, r) is the mean of log|·-a| over the circle of radius r
about w. -/
theorem mean_log {r : ℝ} (h : 0 < r) (w a : ℂ) :
    circleAverage (fun z => Real.log ‖z - a‖) w r = Real.log (max ‖w - a‖ r) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog h.ne', Real.posLog_eq_log_max_one (by positivity)]
  have h1 : max ‖w - a‖ r = r * max 1 (r⁻¹ * ‖w - a‖) := by
    rw [mul_max_of_nonneg _ _ h.le, mul_one, mul_inv_cancel_left₀ h.ne', max_comm]
  rw [h1, Real.log_mul h.ne' (lt_max_of_lt_left one_pos).ne']

theorem log_circ_int {f : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall w r)) :
    CircleIntegrable (fun z => Real.log ‖f z‖) w r := by
  refine MeromorphicOn.circleIntegrable_log_norm (AnalyticOnNhd.meromorphicOn (hf.mono ?_))
  rw [abs_of_pos hr]
  exact sphere_subset_closedBall

/-- The mean of log|f| for f(z) = (z-a)g(z) with g holomorphic and without zeros on the closed disc: only log|w-a| changes, the
harmonic part log|g(w)| does not. -/
theorem mean_factor {f g : ℂ → ℂ} {a w : ℂ} {r : ℝ} (hr : 0 < r) (hfg : ∀ z, f z = (z - a) * g z)
    (hg : AnalyticOnNhd ℂ g (closedBall w r)) (h0 : ∀ z ∈ closedBall w r, g z ≠ 0) :
    circleAverage (fun z => Real.log ‖f z‖) w r = Real.log (max ‖w - a‖ r) + Real.log ‖g w‖ := by
  have h1 : circleAverage (fun z => Real.log ‖f z‖) w r = circleAverage (fun z => Real.log ‖z - a‖ + Real.log ‖g z‖) w r := by
    refine circleAverage_congr_codiscreteWithin ?_ hr.ne'
    filter_upwards [compl_singleton_mem_codiscreteWithin a, self_mem_codiscreteWithin (sphere w |r|)] with z hz hz'
    have h2 : z ∈ closedBall w r := by rw [abs_of_pos hr] at hz'; exact sphere_subset_closedBall hz'
    rw [hfg, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)) (norm_ne_zero_iff.2 (h0 z h2))]
  have h3 : circleAverage (fun z => Real.log ‖g z‖) w r = Real.log ‖g w‖ := by
    refine AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (g := g) ?_ ?_ <;> rw [abs_of_pos hr]
    exacts [hg, h0]
  rw [h1, circleAverage_fun_add (log_circ_int hr fun z _ => by fun_prop) (log_circ_int hr hg), mean_log hr, h3]

/-! ### Shifts and isometries -/

theorem mean_shift (f : ℂ → ℝ) (c w : ℂ) (r : ℝ) : circleAverage (fun z => f (z + c)) w r = circleAverage f (w + c) r := by
  rw [← circleAverage_map_add_const, ← circleAverage_map_add_const (c := w + c)]
  simp only [add_assoc]

theorem circ_int_shift {f : ℂ → ℝ} {c w : ℂ} {r : ℝ} (h : CircleIntegrable f (w + c) r) :
    CircleIntegrable (fun z => f (z + c)) w r := by
  unfold CircleIntegrable at *
  refine h.congr fun θ _ => ?_
  simp only [circleMap]
  congr 1; ring

/-- The reflection x + iy ↦ y + ix. -/
def swap (z : ℂ) : ℂ := ⟨z.im, z.re⟩

theorem swap_swap (z : ℂ) : swap (swap z) = z := rfl

theorem swap_cont : Continuous swap := by
  have : swap = fun z : ℂ => (z.im : ℂ) + (z.re : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [swap]
  rw [this]; fun_prop

theorem swap_dist (z w : ℂ) : dist (swap z) (swap w) = dist z w := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, add_comm]; rfl

theorem swap_circle (w : ℂ) (r θ : ℝ) : swap (circleMap w r θ) = circleMap (swap w) r (π / 2 - θ) := by
  have h : ∀ (v : ℂ) (t : ℝ), circleMap v r t = ⟨v.re + r * Real.cos t, v.im + r * Real.sin t⟩ := fun v t => by
    unfold circleMap
    rw [Complex.exp_mul_I]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [h, h, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rfl

/-- Circular means are invariant under the reflection. -/
theorem mean_swap (f : ℂ → ℝ) (w : ℂ) (r : ℝ) : circleAverage (fun z => f (swap z)) w r = circleAverage f (swap w) r := by
  rw [circleAverage_eq_integral_add (-(3 * π / 2)), circleAverage]
  congr 1
  have h1 : ∀ θ : ℝ, f (swap (circleMap w r (θ + -(3 * π / 2)))) = f (circleMap (swap w) r (2 * π - θ)) := fun θ => by
    rw [swap_circle]
    congr 2; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_left (fun θ => f (circleMap (swap w) r θ)) (2 * π), sub_self, sub_zero]

/-! ### Uniform convergence of the means of a continuous function -/

/-- **The circular means converge uniformly**: if D is continuous on an open set U that contains the compact set K, then for each
ε > 0 all circles of radius at most r₁ about points of K lie in U and the means of D over them differ from D by at most ε. -/
theorem mean_near {D : ℂ → ℝ} {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hD : ContinuousOn D U)
    {ε : ℝ} (hε : 0 < ε) : ∃ r₁ > 0, ∀ r, 0 ≤ r → r ≤ r₁ → ∀ w ∈ K, closedBall w r ⊆ U ∧ CircleIntegrable D w r ∧
      |circleAverage D w r - D w| ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open hU hKU
  have h2 : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨δ', hδ', h4⟩ := Metric.uniformContinuousOn_iff.1 (h2.uniformContinuousOn_of_continuous (hD.mono h1)) ε hε
  refine ⟨min δ (δ'/2), lt_min hδ (half_pos hδ'), fun r h0 hr w hw => ?_⟩
  have h5 : closedBall w r ⊆ cthickening δ K := (closedBall_subset_closedBall (hr.trans (min_le_left _ _))).trans
    (closedBall_subset_cthickening hw δ)
  have h6 : CircleIntegrable D w r := ContinuousOn.circleIntegrable h0 ((hD.mono (h5.trans h1)).mono sphere_subset_closedBall)
  have h7 : ∀ z ∈ sphere w |r|, |D z - D w| ≤ ε := fun z hz => by
    rw [abs_of_nonneg h0] at hz
    have h8 := h4 z (h5 (sphere_subset_closedBall hz)) w (h5 (mem_closedBall_self h0)) (by
      rw [mem_sphere.1 hz]; exact hr.trans_lt (by have := min_le_right δ (δ'/2); linarith))
    rw [Real.dist_eq] at h8
    exact h8.le
  refine ⟨h5.trans h1, h6, abs_le.2 ⟨?_, ?_⟩⟩
  · have := circleAverage_mono (circleIntegrable_const (D w - ε) w r) h6 fun z hz => by linarith [(abs_le.1 (h7 z hz)).1]
    rw [circleAverage_const] at this
    linarith
  · have := circleAverage_mono_on_of_le_circle (a := D w + ε) h6 fun z hz => by linarith [(abs_le.1 (h7 z hz)).2]
    linarith

/-- The circular means of a continuous function converge to it uniformly on compact sets as the radius tends to 0. -/
theorem mean_unif {D : ℂ → ℝ} {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hD : ContinuousOn D U) :
    TendstoUniformlyOn (fun r w => circleAverage D w r) D (𝓝[>] 0) K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨r₁, h1, h2⟩ := mean_near hK hU hKU hD (half_pos hε)
  filter_upwards [Ioc_mem_nhdsGT h1] with r hr w hw
  rw [dist_comm, Real.dist_eq]
  exact ((h2 r hr.1.le hr.2 w hw).2.2).trans_lt (half_lt_self hε)

/-! ### Jensen's formula with the points -/

section Jensen
variable {ι : Type*} [Fintype ι] {p : ι → ℂ} {f : ℂ → ℂ} {w : ℂ} {r : ℝ}

open Classical in
/-- The multiplicity of u among the points p_i. -/
def mul (p : ι → ℂ) (u : ℂ) : ℕ := (Finset.univ.filter fun i => p i = u).card

theorem mul_eq_zero {u : ℂ} : mul p u = 0 ↔ ∀ i, p i ≠ u := by
  classical
  unfold mul
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- If the points contain the zeros of f with multiplicity, then f does not vanish at the other points of the set. -/
theorem ne_zero_of_mul (hf : AnalyticAt ℂ f w) (hm : analyticOrderAt f w ≤ mul p w) (hp : ∀ i, p i ≠ w) : f w ≠ 0 := by
  rw [mul_eq_zero.2 hp, Nat.cast_zero, nonpos_iff_eq_zero] at hm
  exact hf.analyticOrderAt_eq_zero.1 hm

/-- **Jensen's formula with the points.**  Let f be holomorphic on a neighbourhood of the closed disc of radius r about w, let the
points p_i contain its zeros in this disc with multiplicity, and let w be none of them.  Then log|f(w)| is at most the mean of
log|f| over the circle of radius r about w and at least this mean minus Σ_i [log max(|w-p_i|, r) - log|w-p_i|]. -/
theorem jensen_cost (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall w r)) (hp : ∀ i, p i ≠ w)
    (hm : ∀ u ∈ closedBall w r, analyticOrderAt f u ≤ mul p u) :
    circleAverage (fun z => Real.log ‖f z‖) w r - cost p r w ≤ Real.log ‖f w‖ ∧
      Real.log ‖f w‖ ≤ circleAverage (fun z => Real.log ‖f z‖) w r := by
  classical
  have hw : w ∈ closedBall w r := mem_closedBall_self hr.le
  have h0 : f w ≠ 0 := ne_zero_of_mul (hf w hw) (hm w hw) hp
  have hf' : AnalyticOnNhd ℂ f (closedBall w |r|) := by rwa [abs_of_pos hr]
  have hJ := AnalyticOnNhd.circleAverage_log_norm hf' h0
  rw [abs_of_pos hr] at hJ
  set d := MeromorphicOn.divisor f (closedBall w r) with hd
  have hd0 : ∀ u, 0 ≤ d u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u
  have hd1 : ∀ u ∈ closedBall w r, (d u : ℝ) ≤ mul p u := fun u hu => by
    have h1 : d u = ((analyticOrderAt f u).map (↑)).untop₀ := MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu
    have h2 := hm u hu
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2)
    rw [← hn] at h1 h2
    have h3 : d u = n := by rw [h1]; rfl
    rw [h3]
    exact_mod_cast h2
  have hd2 : ∀ u, u ∉ closedBall w r → d u = 0 := fun u hu => Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have hdw : d w = 0 := by
    have h1 : d w = ((analyticOrderAt f w).map (↑)).untop₀ := MeromorphicOn.AnalyticOnNhd.divisor_apply hf hw
    rw [h1, (hf w hw).analyticOrderAt_eq_zero.2 h0]; rfl
  -- the terms of the sum over the zeros
  have ht : ∀ u, 0 ≤ (d u : ℝ) * Real.log (r * ‖w - u‖⁻¹) := fun u => by
    by_cases hu : u ∈ closedBall w r
    · by_cases huw : u = w
      · rw [huw, hdw]; simp
      · have h1 : 0 < ‖w - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm huw))
        have h2 : ‖w - u‖ ≤ r := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.1 hu
        refine mul_nonneg (by exact_mod_cast hd0 u) (Real.log_nonneg ?_)
        rw [← div_eq_mul_inv, le_div_iff₀ h1, one_mul]; exact h2
    · rw [hd2 u hu]; simp
  rw [hJ]
  refine ⟨?_, le_add_of_nonneg_left (finsum_nonneg ht)⟩
  have hfin := d.finiteSupport (isCompact_closedBall w r)
  have hS : ∑ᶠ u, (d u : ℝ) * Real.log (r * ‖w - u‖⁻¹) = ∑ u ∈ hfin.toFinset, (d u : ℝ) * Real.log (r * ‖w - u‖⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun u hu => ?_
    rw [Finite.coe_toFinset]
    intro h
    exact hu (by simp [h])
  have hc : ∑ u ∈ hfin.toFinset, (d u : ℝ) * Real.log (r * ‖w - u‖⁻¹) ≤ cost p r w := by
    have e1 : ∀ u ∈ hfin.toFinset, (d u : ℝ) * Real.log (r * ‖w - u‖⁻¹) ≤
        ∑ i ∈ Finset.univ.filter fun i => p i = u, (Real.log (max (dist w (p i)) r) - Real.log (dist w (p i))) := fun u hu => by
      have hu' : d u ≠ 0 := by simpa using hu
      have hub : u ∈ closedBall w r := by by_contra h; exact hu' (hd2 u h)
      have huw : u ≠ w := fun h => hu' (by rw [h, hdw])
      have h1 : 0 < ‖w - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm huw))
      have h2 : dist w u ≤ r := by rw [dist_comm]; exact hub
      have h3 : ∀ i ∈ Finset.univ.filter fun i => p i = u,
          Real.log (max (dist w (p i)) r) - Real.log (dist w (p i)) = Real.log (r * ‖w - u‖⁻¹) := fun i hi => by
        rw [(Finset.mem_filter.1 hi).2, max_eq_right h2, dist_eq_norm, Real.log_mul hr.ne' (inv_ne_zero h1.ne'), Real.log_inv]
        ring
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (hd1 u hub) (Real.log_nonneg ?_)
      rw [← div_eq_mul_inv, le_div_iff₀ h1, one_mul, ← dist_eq_norm]; exact h2
    refine (Finset.sum_le_sum e1).trans ?_
    unfold cost
    refine Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg fun u _ => Finset.sum_nonneg fun i _ => ?_
    exact cost_term_nonneg (dist_pos.2 (hp i).symm) r
  rw [hS]
  linarith

end Jensen

/-! ### The function sin(z/2) -/

/-- sin(z/2)/z, with the value 1/2 at z = 0. -/
def sg (z : ℂ) : ℂ := dslope (fun z => Complex.sin (z / 2)) 0 z

theorem sin_sg (z : ℂ) : Complex.sin (z / 2) = (z - 0) * sg z := by
  have h := sub_smul_dslope (fun z => Complex.sin (z / 2)) 0 z
  simp only [zero_div, Complex.sin_zero, sub_zero, smul_eq_mul] at h
  rw [sub_zero]
  exact h.symm

theorem sg_diff : Differentiable ℂ sg := by
  have h1 : Differentiable ℂ fun z : ℂ => Complex.sin (z / 2) := by fun_prop
  exact differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 h1.differentiableOn)

theorem sg_zero : sg 0 = 1 / 2 := by
  unfold sg
  rw [dslope_same]
  have h1 : HasDerivAt (fun z : ℂ => Complex.sin (z / 2)) (Complex.cos (0 / 2) * (1 / 2)) 0 :=
    ((hasDerivAt_id (0:ℂ)).div_const 2).csin
  rw [h1.deriv, zero_div, Complex.cos_zero, one_mul]

/-- sin(z/2)/z has no zeros where |Re z| < 2π. -/
theorem sg_ne {z : ℂ} (hz : |z.re| < 2 * π) : sg z ≠ 0 := by
  intro h
  by_cases h0 : z = 0
  · rw [h0, sg_zero] at h; norm_num at h
  · have h1 : Complex.sin (z / 2) = 0 := by rw [sin_sg, h, mul_zero]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
    have h2 : z = ((2 * π * k : ℝ) : ℂ) := by
      push_cast; linear_combination 2 * hk
    have h3 : k ≠ 0 := by rintro rfl; exact h0 (by rw [h2]; simp)
    rw [h2, Complex.ofReal_re, abs_mul, abs_of_pos Real.two_pi_pos] at hz
    have h4 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs h3
    nlinarith [Real.two_pi_pos]

/-- The mean of log|sin(·/2)| over the circle of radius r about z. -/
def mS (r : ℝ) (z : ℂ) : ℝ := circleAverage (fun v => Real.log ‖Complex.sin (v / 2)‖) z r

/-- In the local coordinate only log|z| is changed: the mean is log max(|z|, r) + log|sin(z/2)/z| for |Re z| + r < 2π. -/
theorem mS_eq {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : |z.re| + r < 2 * π) : mS r z = Real.log (max ‖z‖ r) + Real.log ‖sg z‖ := by
  have h1 := mean_factor (f := fun v => Complex.sin (v / 2)) (g := sg) (a := 0) (w := z) hr sin_sg
    (fun v _ => sg_diff.analyticAt v) fun v hv => sg_ne (by
      have h2 : |v.re - z.re| ≤ r := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hv)
      have h3 := abs_sub_abs_le_abs_sub v.re z.re
      linarith)
  rw [sub_zero] at h1
  exact h1

theorem norm_sin_add (v : ℂ) (k : ℤ) : ‖Complex.sin ((v + ((2 * π * k : ℝ) : ℂ)) / 2)‖ = ‖Complex.sin (v / 2)‖ := by
  have h1 : (v + ((2 * π * k : ℝ) : ℂ)) / 2 = v / 2 + k * (π : ℂ) := by push_cast; ring
  have h2 : Function.Periodic (fun x : ℂ => ‖Complex.sin x‖) (π : ℂ) := fun x => by
    change ‖Complex.sin (x + π)‖ = ‖Complex.sin x‖
    rw [Complex.sin_add_pi, norm_neg]
  rw [h1]
  exact h2.int_mul k (v / 2)

theorem mS_add (r : ℝ) (z : ℂ) (k : ℤ) : mS r (z + ((2 * π * k : ℝ) : ℂ)) = mS r z := by
  have h := mean_shift (fun v => Real.log ‖Complex.sin (v / 2)‖) ((2 * π * k : ℝ) : ℂ) z r
  simp only [norm_sin_add] at h
  exact h.symm

/-- An integer multiple of 2π reduces the real part to at most π. -/
theorem exists_red (z : ℂ) : ∃ k : ℤ, |(z + ((2 * π * k : ℝ) : ℂ)).re| ≤ π := by
  refine ⟨-round (z.re / (2 * π)), ?_⟩
  have h1 := abs_sub_round (z.re / (2 * π))
  have h2 : (z + ((2 * π * (-round (z.re / (2 * π)) : ℤ) : ℝ) : ℂ)).re = 2 * π * (z.re / (2 * π) - round (z.re / (2 * π))) := by
    rw [Complex.add_re, Complex.ofReal_re]; push_cast; field_simp; ring
  rw [h2, abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

/-- The truncated logarithm of sin is continuous for 0 < r < π. -/
theorem mS_cont {r : ℝ} (hr : 0 < r) (hr' : r < π) : Continuous (mS r) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨k, hk⟩ := exists_red z₀
  set c : ℂ := ((2 * π * k : ℝ) : ℂ) with hc
  have h1 : ∀ᶠ z in 𝓝 z₀, |(z + c).re| + r < 2 * π := by
    have h2 : Continuous fun z : ℂ => |(z + c).re| + r := by fun_prop
    exact h2.continuousAt.eventually_lt continuousAt_const (by linarith)
  have h2 : (fun z => Real.log (max ‖z + c‖ r) + Real.log ‖sg (z + c)‖) =ᶠ[𝓝 z₀] mS r := by
    filter_upwards [h1] with z hz
    rw [← mS_eq hr hz, hc, mS_add]
  refine ContinuousAt.congr ?_ h2
  have h3 : ContinuousAt (fun z : ℂ => max ‖z + c‖ r) z₀ := by fun_prop
  have h4 : ContinuousAt (fun z : ℂ => ‖sg (z + c)‖) z₀ :=
    (sg_diff.continuous.comp (continuous_id.add continuous_const)).norm.continuousAt
  refine (h3.log (lt_max_of_lt_right hr).ne').add (h4.log (norm_ne_zero_iff.2 (sg_ne ?_)))
  linarith [Real.pi_pos]

/-- The truncation changes nothing if |Im z| ≥ r. -/
theorem mS_far {r : ℝ} (hr : 0 < r) (hr' : r < π) {z : ℂ} (hz : r ≤ |z.im|) : mS r z = Real.log ‖Complex.sin (z / 2)‖ := by
  obtain ⟨k, hk⟩ := exists_red z
  have h1 : r ≤ ‖z + ((2 * π * k : ℝ) : ℂ)‖ := by
    refine hz.trans (le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _))
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have h2 : z + ((2 * π * k : ℝ) : ℂ) ≠ 0 := norm_pos_iff.1 (hr.trans_le h1)
  rw [← mS_add r z k, mS_eq hr (by linarith), max_eq_left h1, ← norm_sin_add z k, sin_sg, sub_zero, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 (sg_ne (by linarith [Real.pi_pos])))]

/-- log max(d, r') ≤ log max(d, r) ≤ log max(d, r') + log(r/r') for r' ≤ r. -/
theorem log_max_lip {d r r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) :
    Real.log (max d r') ≤ Real.log (max d r) ∧ Real.log (max d r) ≤ Real.log (max d r') + Real.log (r / r') := by
  have h1 : 0 < max d r' := lt_max_of_lt_right h0
  have hr := h0.trans_le h
  refine ⟨Real.log_le_log h1 (max_le_max le_rfl h), ?_⟩
  rw [← Real.log_mul h1.ne' (div_pos hr h0).ne']
  refine Real.log_le_log (lt_max_of_lt_right hr) (max_le ?_ ?_)
  · have h2 : 1 ≤ r / r' := (one_le_div h0).2 h
    calc d ≤ max d r' := le_max_left _ _
      _ ≤ max d r' * (r / r') := le_mul_of_one_le_right h1.le h2
  · calc r = r' * (r / r') := by field_simp
      _ ≤ max d r' * (r / r') := by gcongr; exact le_max_right _ _

theorem mS_lip {r r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) (hr : r < π) (z : ℂ) :
    mS r' z ≤ mS r z ∧ mS r z ≤ mS r' z + Real.log (r / r') := by
  obtain ⟨k, hk⟩ := exists_red z
  rw [← mS_add r z k, ← mS_add r' z k, mS_eq (h0.trans_le h) (by linarith), mS_eq h0 (by linarith)]
  have h1 := log_max_lip (d := ‖z + ((2 * π * k : ℝ) : ℂ)‖) h0 h
  constructor <;> linarith [h1.1, h1.2]

#print axioms mean_log
#print axioms mean_factor
#print axioms mean_unif
#print axioms jensen_cost
#print axioms mS_eq
#print axioms mS_cont

end XXZ.AnnalsGibbs.TBA.Trunc
end
