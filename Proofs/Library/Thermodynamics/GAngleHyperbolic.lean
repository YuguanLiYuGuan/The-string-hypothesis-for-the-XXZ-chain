import XXZ.PhaseFourGAngleRate

/-! Step 68 §4. The derivative of the regularized integrand is a positive
sum of elementary exponentials. Its integral is the series for J. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

def sinhDerivative (c t : ℝ) := 2 * (cosh (2*c*t) - 1) / sinh t ^ 2

theorem sinhDerivative_nonneg (c t : ℝ) : 0 ≤ sinhDerivative c t :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_cosh _))) (sq_nonneg _)

private def mode (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (8 * (cosh (2*c*t) - 1)) * ((n+1:ℝ) * exp (-2*t)^(n+1))

private theorem mode_nonneg (c : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ mode c n t := by
  unfold mode
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_cosh _))) (by positivity)

private theorem csch_sq {t : ℝ} (ht : 0 < t) :
    exp (-2*t) / (1 - exp (-2*t))^2 = 1 / (4 * sinh t ^ 2) := by
  have h : exp (-2*t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hp := sinh_pos_iff.mpr ht
  rw [div_eq_div_iff (pow_ne_zero _ (sub_pos.mpr h).ne') (by positivity)]
  rw [sinh_eq, show -2*t = -(t+t) by ring,exp_neg,exp_add,exp_neg]
  field_simp
  ring

private theorem mode_sum (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => mode c n t) (sinhDerivative c t) := by
  have h : ‖exp (-2*t)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    linarith
  have h' := hasSum_coe_mul_geometric_of_norm_lt_one h
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,csch_sq ht] at h'
  have he : sinhDerivative c t = (8 * (cosh (2*c*t)-1)) * (1 / (4*sinh t^2)) := by
    unfold sinhDerivative
    ring
  rw [he]
  simpa only [mode,Nat.cast_add,Nat.cast_one] using h'.mul_left (8 * (cosh (2*c*t)-1))

private theorem mode_exp (c : ℝ) (n : ℕ) (t : ℝ) :
    mode c n t = 4 * (n+1:ℝ) *
      ((exp ((-2*((n+1:ℝ)-c))*t) + exp ((-2*((n+1:ℝ)+c))*t)) -
        2 * exp ((-2*(n+1:ℝ))*t)) := by
  rw [mode,cosh_eq,← exp_nat_mul,Nat.cast_add,Nat.cast_one,
    show -2*((n+1:ℝ)-c)*t = 2*c*t + (n+1:ℝ)*(-2*t) by ring,
    show -2*((n+1:ℝ)+c)*t = -(2*c*t) + (n+1:ℝ)*(-2*t) by ring,
    show -2*(n+1:ℝ)*t = (n+1:ℝ)*(-2*t) by ring, exp_add,exp_add]
  ring

private theorem mode_integral {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    IntegrableOn (mode c n) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), mode c n t) = 4*c^2 / ((n+1:ℝ)^2-c^2) := by
  have hx : c < (n+1:ℝ) := by linarith [hc.2,Nat.cast_nonneg (α := ℝ) n]
  have hy := hc.1
  have h1 : -2*((n+1:ℝ)-c) < 0 := by linarith
  have h2 : -2*((n+1:ℝ)+c) < 0 := by linarith
  have h3 : -2*(n+1:ℝ) < 0 := by linarith
  have i1 := integrableOn_exp_mul_Ioi h1 0
  have i2 := integrableOn_exp_mul_Ioi h2 0
  have i3 := integrableOn_exp_mul_Ioi h3 0
  have i12 : IntegrableOn (fun t => exp ((-2*((n+1:ℝ)-c))*t) + exp ((-2*((n+1:ℝ)+c))*t))
      (Ioi 0) := i1.add i2
  have he := funext (mode_exp c n)
  rw [he]
  constructor
  · exact ((i1.add i2).sub (i3.const_mul 2)).const_mul _
  · rw [integral_const_mul, integral_sub i12 (i3.const_mul 2), integral_add i1 i2,
      integral_const_mul, integral_exp_mul_Ioi h1, integral_exp_mul_Ioi h2,
      integral_exp_mul_Ioi h3, mul_zero, mul_zero, mul_zero, exp_zero]
    have hp := sub_pos.mpr hx
    have hp' := sub_pos.mpr (pow_lt_pow_left₀ hx hy.le (show (2:ℕ) ≠ 0 by decide))
    field_simp
    ring

theorem sinhDerivative_integral {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    (∫ t in Ioi (0:ℝ), sinhDerivative c t) = J c := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi (n : ℕ) : Integrable (mode c n) μ := (mode_integral hc n).1
  have hs : HasSum (fun n => ∫ t, mode c n t ∂μ) (J c) := by
    apply (J_series hc).congr_fun
    intro n
    exact (mode_integral hc n).2
  have hn : Summable (fun n => ∫ t, ‖mode c n t‖ ∂μ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mode_nonneg c _ _)] using hs.summable
  calc
    _ = ∫ t, ∑' n, mode c n t ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (mode_sum c ht).tsum_eq.symm
    _ = J c := (hasSum_integral_of_summable_integral_norm hi hn).unique hs

theorem sinhDerivative_integrable {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (sinhDerivative c) (Ioi 0) := by
  have hp (n : ℕ) : 0 < 4*c^2 / ((n+1:ℝ)^2-c^2) := by
    have h : c < (n+1:ℝ) := by linarith [hc.2,Nat.cast_nonneg (α := ℝ) n]
    exact div_pos (by have := hc.1; positivity)
      (sub_pos.mpr (pow_lt_pow_left₀ h hc.1.le (by decide)))
  have hJ : 0 < J c := by
    rw [← (J_series hc).tsum_eq]
    exact (J_series hc).summable.tsum_pos (fun n => (hp n).le) 0 (hp 0)
  by_contra h
  exact hJ.ne' ((sinhDerivative_integral hc).symm.trans (integral_undef h))

end XXZ.Step70.Angles
end

/-! Step 68 §4. Fubini's theorem applied to a nonnegative derivative
recovers the regularized hyperbolic integral, including its convergence. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

def regularized (c t : ℝ) := (sinh (2*c*t) - 2*c*t) / (t * sinh t^2)

private theorem integrate_c {t : ℝ} (ht : 0 < t) (c : ℝ) :
    (∫ x in (0:ℝ)..c, sinhDerivative x t) = regularized c t := by
  have hp := sinh_pos_iff.mpr ht
  have h (x : ℝ) : HasDerivAt (fun z => regularized z t) (sinhDerivative x t) x := by
    have h₁ := ((hasDerivAt_id' x).const_mul 2).mul_const t
    unfold sinhDerivative regularized
    convert (h₁.sinh.fun_sub h₁).div_const (t * sinh t^2) using 1
    field_simp
  have hcont : Continuous (fun x => sinhDerivative x t) := by unfold sinhDerivative; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hcont.intervalIntegrable _ _)]
  simp [regularized]

private theorem J_integrable {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable J volume 0 c := by
  have h : ContinuousOn J (uIcc 0 c) := by
    rw [uIcc_of_le hc.1.le]
    exact fun x hx => ((analyticAt_dH ⟨hx.1,hx.2.trans_lt hc.2⟩).continuousAt.sub
      continuousAt_const).continuousWithinAt
  exact h.intervalIntegrable

private theorem J_integral {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    (∫ x in (0:ℝ)..c, J x) = H c + 2*c := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 c) : HasDerivAt (fun z => H z + 2*z) (J x) x := by
    rw [uIcc_of_le hc.1.le] at hx
    have h := hasDerivAt_H (show x ∈ Ico (0:ℝ) 1 from ⟨hx.1,hx.2.trans_lt hc.2⟩)
    simpa only [J,dH_zero,sub_neg_eq_add,mul_one] using h.fun_add ((hasDerivAt_id' x).const_mul 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (J_integrable hc)]
  simp

private theorem double_integrable {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    Integrable (Function.uncurry sinhDerivative)
      ((volume.restrict (Ioc 0 c)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (Function.uncurry sinhDerivative) := by
    unfold Function.uncurry sinhDerivative
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sinhDerivative_integrable ⟨hx.1,hx.2.trans_lt hc.2⟩
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.1.le).mp (J_integrable hc)
    apply Integrable.congr hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have he := sinhDerivative_integral (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,hx.2.trans_lt hc.2⟩)
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg
      (sinhDerivative_nonneg _ _)] using he.symm

private theorem regularized_ae {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    (fun t => ∫ x in Ioc (0:ℝ) c, sinhDerivative x t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      regularized c := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← intervalIntegral.integral_of_le hc.1.le]
  exact integrate_c ht c

theorem regularized_integrable {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (regularized c) (Ioi 0) :=
  (double_integrable hc).integral_prod_right.congr (regularized_ae hc)

theorem regularized_integral {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    (∫ t in Ioi (0:ℝ), regularized c t) = H c + 2*c := by
  rw [← integral_congr_ae (regularized_ae hc),
    ← integral_integral_swap (f := sinhDerivative) (double_integrable hc),
    ← J_integral hc,intervalIntegral.integral_of_le hc.1.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact sinhDerivative_integral ⟨hx.1,hx.2.trans_lt hc.2⟩

theorem regularized_scaled {s l : ℕ} (hl : l ∈ Ioo 0 s) :
    IntegrableOn (fun z => (s:ℝ) * regularized ((l:ℝ)/s) (s*z)) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), (s:ℝ) * regularized ((l:ℝ)/s) (s*z)) =
        H ((l:ℝ)/s) + 2*((l:ℝ)/s) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast hl.1.trans hl.2
  have hc : (l:ℝ)/s ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hl.1) hs,(div_lt_one hs).mpr (by exact_mod_cast hl.2)⟩
  constructor
  · have hi := (integrableOn_Ioi_comp_mul_left_iff (regularized ((l:ℝ)/s)) 0 hs).mpr
      (by simpa only [mul_zero] using regularized_integrable hc)
    exact hi.const_mul _
  · rw [integral_const_mul,← smul_eq_mul,integral_comp_mul_left_Ioi' _ _ hs,mul_zero,
      regularized_integral hc]

end XXZ.Step70.Angles
