import XXZ.PhaseFourGAngleClausen

/-! Identification with the exact Fourier definition in Step 70 (2). -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

private def value (x : ℝ) : ℝ := -2*x * log (2*sin (π*x)) - clausen (2*π*x)/π

private theorem value_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt value (dH x) x := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
  have hd := (hasDerivAt_id' x).const_mul (-2:ℝ)
  have ht := (hasDerivAt_id' x).const_mul π
  have hl := ((ht.sin.const_mul 2).log (show 2 * sin (π*x) ≠ 0 by positivity))
  have hc := (hasDerivAt_clausen hx).comp x ((hasDerivAt_id' x).const_mul (2*π))
  rw [dH_eq hx.1, cot_eq_cos_div_sin]
  convert (hd.mul hl).sub (hc.div_const π) using 1
  all_goals first | rfl | (field_simp; ring)

private theorem value_zero_limit : Tendsto value (𝓝[>] 0) (𝓝 0) := by
  have hh : ContinuousAt (fun x : ℝ => log (2*π*sinc (π*x))) 0 := by
    apply ContinuousAt.log
    · fun_prop
    · simp [pi_ne_zero]
  have hc : ContinuousAt (fun x : ℝ => -2 * (x*log x + x*log (2*π*sinc (π*x))) -
      clausen (2*π*x)/π) 0 := by
    have hm := continuous_mul_log.continuousAt (x := (0:ℝ))
    have hCl := continuous_clausen
    exact (continuousAt_const.mul (hm.add ((continuousAt_id' 0).mul hh))).sub
      ((hCl.comp (by fun_prop : Continuous fun x : ℝ => 2*π*x)).continuousAt.div_const π)
  have ht := hc.continuousWithinAt (s := Ioi (0:ℝ))
  rw [ContinuousWithinAt] at ht
  simp only [mul_zero, zero_mul, clausen_zero, zero_div, add_zero, sub_zero] at ht
  apply ht.congr'
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with x hx hx'
    exact ⟨hx,hx'⟩
  filter_upwards [he] with x hx
  have hx' := hx.1
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
  have hi : 2*π*sinc (π*x) * x = 2*sin (π*x) := by
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  have hn : 2*π*sinc (π*x) ≠ 0 := by rw [sinc_of_ne_zero (by positivity)]; positivity
  rw [value, ← hi, log_mul hn hx'.ne']
  ring

/-- Exact identification with Step 70 (2), including H(0)=0. -/
theorem H_eq_clausen {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    H x = -2*x * log (2*sin (π*x)) - clausen (2*π*x)/π := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]
    simp
  have hH (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := hasDerivAt_H (Ioo_subset_Ico_self ht)
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (f := H) (g := value)
    (s := Ioo (0:ℝ) 1) isPreconnected_Ioo
    (fun t ht => (hH t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (value_deriv ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hH t ht).deriv, (value_deriv ht).deriv])
  have h₀ : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) :=
      (hasDerivAt_H (x := 0) ⟨le_rfl,one_pos⟩).continuousAt.continuousWithinAt (s := Ioi 0)
    simpa only [H_zero] using ht
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with y hy hy'
    exact ⟨hy,hy'⟩
  have he' : H =ᶠ[𝓝[>] 0] fun t => value t + c := he.mono (fun _ ht => hc ht)
  have hz := tendsto_nhds_unique (h₀.congr' he') (value_zero_limit.add_const c)
  rw [zero_add] at hz
  change H x = value x
  simpa only [← hz, add_zero] using hc (show x ∈ Ioo (0:ℝ) 1 from ⟨h,hx.2⟩)

theorem clausen_reflect (y : ℝ) : clausen (2*π-y) = -clausen y := by
  rw [clausen,clausen,← tsum_neg]
  apply tsum_congr
  intro n
  rw [show (n:ℝ)*(2*π-y) = -((n:ℝ)*y)+n*(2*π) by ring, sin_add_nat_mul_two_pi, sin_neg, neg_div]

theorem G_third : G (1/3) = 3*clausen (2*π/3) / (4*π) := by
  have hs (k : ℕ) : summand (k+1) (1/3) = 0 := by
    unfold summand
    rw [term, ite_eq_left (by norm_num), show (1:ℝ)-1/3-1/3 = 1/3 by norm_num,
      term_tie k _ _ (by norm_num)]
  have ht : G (1/3) = summand 0 (1/3) := by
    unfold G
    apply tsum_eq_single 0
    intro n hn
    cases n with
    | zero => contradiction
    | succ k => exact hs k
  rw [ht, summand, term, ite_eq_left (by norm_num), show (1:ℝ)-1/3 = 2/3 by norm_num,
    D, show (2:ℝ)/3 - 1/3 = 1/3 by norm_num, H_eq_clausen (by norm_num),
    H_eq_clausen (by norm_num), show π*(2/3) = π - π*(1/3) by ring, sin_pi_sub,
    show 2*π*(2/3) = 2*π-2*π/3 by ring, clausen_reflect, show 2*π*(1/3) = 2*π/3 by ring]
  norm_num [w]
  ring

end XXZ.Step70.Angles
