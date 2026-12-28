import XXZ.PhaseFourDetOrbitModes

/-! Step 65 orbit §2. Subtract the polynomial given by the retained
Fourier coefficients. Multiplication by each Rᵢ involves a finite
convolution. All modes outside [0,a) were bounded in OrbitModes. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Real Topology
namespace XXZ.Step65.Orbits.Annulus
variable {g h : ℂ → ℂ} {a : ℕ} {q B H : ℝ}

theorem continuous_wave (j : ℤ) : Continuous (wave j) := by
  unfold wave
  fun_prop

theorem continuous_trace (p : ℂ[X]) : Continuous (tracePoly p) := by
  unfold tracePoly
  fun_prop

theorem mode_sub (j : ℤ) (hg : Continuous g) (hh : Continuous h) :
    mode (g-h) j = mode g j - mode h j := by
  simp only [mode,mean,Pi.mul_apply,Pi.sub_apply,mul_sub]
  have hw := continuous_wave j
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),smul_sub]

theorem mode_small (j : ℤ) (hb : ∀ t : ℝ, ‖g (t*I)‖ ≤ B) : ‖mode g j‖ ≤ B := by
  apply mean_norm
  intro t
  rw [Pi.mul_apply,norm_mul,wave_norm j 0,ofReal_zero,zero_add,mul_zero,Real.exp_zero,one_mul]
  exact hb t

theorem Bounds.remainder (p : Bounds a q B H g) (j : ℤ) :
    ‖mode (g-tracePoly (trunc a g)) j‖ ≤ B/q := by
  rw [mode_sub _ p.regular.continuous (continuous_trace _),mode_tracePoly]
  by_cases hj : 0 ≤ j
  · rw [ite_eq_left hj,coeff_trunc]
    split
    · rw [Int.natCast_natAbs,abs_of_nonneg hj,sub_self,norm_zero]
      exact div_nonneg p.error p.pos.le
    · next h =>
      rw [sub_zero]
      exact p.high (by omega)
  rw [ite_eq_right hj,sub_zero]
  exact (p.low (not_le.mp hj)).trans (le_div_self p.error p.pos p.le_one)

theorem wave_translate (j : ℤ) (k : ℕ) (z : ℂ) :
    wave j z * exp z ^ k = wave (j-k) z := by
  rw [wave,wave,←exp_nat_mul,←exp_add]
  congr 1
  push_cast
  ring

theorem mode_product (j : ℤ) (hg : Continuous g) (p : ℂ[X]) :
    mode (g*tracePoly p) j = ∑ k ∈ p.support, p.coeff k * mode g (j-k) := by
  have he (z : ℂ) : (wave j * (g*tracePoly p)) z =
      ∑ k ∈ p.support, p.coeff k * (wave (j-k) * g) z := by
    simp only [Pi.mul_apply,tracePoly,eval_eq_sum,Polynomial.sum,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [←wave_translate]
    ring
  have hm (k : ℕ) : Continuous (wave (j-k) * g) := (continuous_wave _).mul hg
  simp only [mode,mean,he]
  rw [intervalIntegral.integral_finsetSum
    (f:=fun k t => p.coeff k * (wave (j-k) * g) ((0:ℝ)+t*I))
    (fun k _ => Continuous.intervalIntegrable
      (continuous_const.mul ((hm k).comp (by fun_prop))) _ _),Finset.smul_sum]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,mul_smul_comm]

theorem mode_add (j : ℤ) (hg : Continuous g) (hh : Continuous h) :
    mode (g+h) j = mode g j + mode h j := by
  simp only [mode,mean,Pi.mul_apply,Pi.add_apply,mul_add]
  have hw := continuous_wave j
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),smul_add]

theorem Bounds.approx (p : Bounds a q B H g) (R G : ℂ[X]) {E : ℝ}
    (hr : ∀ t : ℝ, ‖tracePoly G (t*I)-g (t*I)*tracePoly R (t*I)‖ ≤ E) (k : ℕ) :
    ‖(G-trunc a g*R).coeff k‖ ≤ E + (∑ j ∈ R.support, ‖R.coeff j‖) * (B/q) := by
  have he : tracePoly (G-trunc a g*R) =
      (tracePoly G-g*tracePoly R) + (g-tracePoly (trunc a g))*tracePoly R := by
    funext z
    simp only [tracePoly,eval_sub,eval_mul,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    ring
  have h0 : Continuous g := p.regular.continuous
  have ht := h0.sub (continuous_trace (trunc a g))
  have h : mode (tracePoly (G-trunc a g*R)) k = (G-trunc a g*R).coeff k := by
    simp [mode_tracePoly]
  rw [←h,he,mode_add _ ((continuous_trace G).sub (h0.mul (continuous_trace R)))
    (ht.mul (continuous_trace R)),mode_product _ ht R]
  apply (norm_add_le _ _).trans
  apply add_le_add (mode_small _ hr)
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (p.remainder _) (norm_nonneg _)

end XXZ.Step65.Orbits.Annulus
