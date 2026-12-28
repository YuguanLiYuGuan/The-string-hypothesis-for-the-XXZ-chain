import XXZ.PhaseFourGAngle

/-! The Clausen series of order two. Abel regularization gives its derivative
away from the logarithmic singularities. Only the logarithmic Taylor series is
needed to identify the derivatives of the regularized sums. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

/-- The n=0 term is zero in ℝ. -/
def clausen (y : ℝ) : ℝ := ∑' n : ℕ, sin (n*y) / (n:ℝ)^2

private def approx (r y : ℝ) : ℝ := ∑' n : ℕ, r^n * sin (n*y) / (n:ℝ)^2

private def logTerm (r y : ℝ) : ℝ :=
  - log ‖1 - (r:ℂ) * Complex.exp (y * Complex.I)‖

theorem continuous_clausen : Continuous clausen := by
  unfold clausen
  refine continuous_tsum (f := fun (n : ℕ) (y : ℝ) => sin (n*y)/(n:ℝ)^2)
    (fun n => by fun_prop) (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)) ?_
  intro n x
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sq_nonneg _)

@[simp] theorem clausen_zero : clausen 0 = 0 := by simp [clausen]

private theorem approx_limit (y : ℝ) :
    Tendsto (fun r => approx r y) (𝓝[<] 1) (𝓝 (clausen y)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun r (n : ℕ) => r^n * sin (n*y) / (n:ℝ)^2)
    (g := fun n => sin (n*y)/(n:ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)) ?_ ?_
  · intro n
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1:ℝ)) (tendsto_id (x := 𝓝 (1:ℝ)))).pow n).mul_const
        (sin (n*y))).div_const ((n:ℝ)^2)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr' n
    have h1 : r < 1 := hr
    have h2 : 0 < r := hr'
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), abs_mul,
      abs_of_nonneg (pow_nonneg h2.le n)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h2.le h1.le)).trans (abs_sin_le_one _)

private theorem logTerm_sum {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    HasSum (fun n : ℕ => r^n * cos (n*y) / n) (logTerm r y) := by
  have hz : ‖(r:ℂ) * Complex.exp (y * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  rw [Complex.neg_re, Complex.log_re] at ht
  apply ht.congr_fun
  intro n
  rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem approx_deriv {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    HasDerivAt (approx r) (logTerm r y) y := by
  let f (n : ℕ) (x : ℝ) := r^n * sin (n*x) / (n:ℝ)^2
  let g (n : ℕ) (x : ℝ) := r^n * cos (n*x) / n
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (f n) (g n x) x := by
    by_cases hn : n = 0
    · subst n
      simp [f,g]
      exact hasDerivAt_const x 0
    have h := ((((hasDerivAt_id' x).const_mul (n:ℝ)).sin).const_mul (r^n)).div_const ((n:ℝ)^2)
    convert h using 1
    unfold g
    field_simp
  have hb (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ r^n := by
    by_cases hn : n = 0
    · simp [g,hn]
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 0 ≤ r^n := pow_nonneg hr.1.le n
    unfold g
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hp, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (div_le_self (by positivity) h).trans
      (mul_le_of_le_one_right hp (abs_cos_le_one _))
  have h0 : Summable (fun n => f n 0) := by simp [f]
  rw [← (logTerm_sum hr y).tsum_eq]
  exact hasDerivAt_tsum (summable_geometric_of_lt_one hr.1.le hr.2) hd hb h0 y

private theorem continuous_logTerm {y : ℝ} (h : 1 - Complex.exp (y * Complex.I) ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => logTerm p.1 p.2) (1,y) := by
  unfold logTerm
  apply ContinuousAt.neg
  apply ContinuousAt.log
  · fun_prop
  · simpa using h

private theorem clausen_deriv_aux {y : ℝ} (h : 1 - Complex.exp (y * Complex.I) ≠ 0) :
    HasDerivAt clausen (logTerm 1 y) y := by
  have h₀ : Tendsto (fun p : ℝ × ℝ => (p.1,p.2)) (𝓝[<] 1 ×ˢ 𝓝 y) (𝓝 (1,y)) := by
    rw [nhds_prod_eq]
    exact tendsto_id.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  have h₁ : Tendsto (fun p : ℝ × ℝ => ((1:ℝ),p.2)) (𝓝[<] 1 ×ˢ 𝓝 y) (𝓝 (1,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  have ht : TendstoUniformlyOnFilter logTerm (logTerm 1) (𝓝[<] 1) (𝓝 y) := by
    rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    have hc := continuous_logTerm h
    have he := ((hc.tendsto.comp h₁).dist (hc.tendsto.comp h₀))
    rw [dist_self] at he
    exact he.eventually (gt_mem_nhds hε)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f := approx) ht ?_ (Eventually.of_forall approx_limit)
  have hr : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
      with r hr hr'
    exact ⟨hr',hr⟩
  filter_upwards [tendsto_fst.eventually hr] with p hp
  exact approx_deriv hp p.2

private theorem chord_norm {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖1 - Complex.exp (((2*π*x:ℝ):ℂ) * Complex.I)‖ = 2 * sin (π*x) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have h : cos (2*π*x) = 1 - 2 * sin (π*x)^2 := by
    rw [mul_assoc,cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (π*x)]
  nlinarith [sin_sq_add_cos_sq (2*π*x)]

theorem hasDerivAt_clausen {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt clausen (-log (2*sin (π*x))) (2*π*x) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
  have h := clausen_deriv_aux (y := 2*π*x)
    (norm_ne_zero_iff.mp ((chord_norm hx).trans_ne (by positivity)))
  simpa only [logTerm,Complex.ofReal_one,one_mul,chord_norm hx] using h

end XXZ.Step70.Angles
