import XXZ.PhaseFourDetOrbitDenominator
import Mathlib.Analysis.Polynomial.MahlerMeasure
import XXZ.PhaseFourDetOrbitApplied
import XXZ.PhaseThreeNearSigma

/-! Step 65 orbit §2, factors of a product. Use Mathlib's Mignotte
coefficient bound and sum the binomial coefficients. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {n m : ℕ} {P Q R S : ℂ[X]} {z : ℂ}

theorem mignotte (hQ : Q.Monic) (P : ℂ[X]) :
    coeffSum P ≤ 2^P.natDegree * coeffSum (P*Q) := by
  have hh : 1 ≤ Q.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hQ.leadingCoeff,norm_one])
  change P.sum (fun _ c => ‖c‖) ≤ _
  rw [sum_over_range _ (by simp)]
  apply le_trans (b:=∑ j ∈ range (P.natDegree+1),
    (P.natDegree.choose j : ℝ)*coeffSum (P*Q))
  · refine sum_le_sum fun i _ => ?_
    apply (norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i P Q hh).trans
    exact mul_le_mul_of_nonneg_left (mahlerMeasure_le_sum_norm_coeff _) (by positivity)
  rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  exact le_rfl

theorem value_unit (hz : ‖z‖ = 1) (P : ℂ[X]) : ‖P.eval z‖ ≤ coeffSum P := by
  simpa using eval_growth (le_refl P.natDegree) le_rfl hz.le

theorem products (hp : P.natDegree+Q.natDegree ≤ n) (hr : R.natDegree+S.natDegree ≤ n) :
    coeffSum (P*Q-R*S) ≤ (n+1:ℝ)*(coeffSum P*coeffSum Q+coeffSum R*coeffSum S) := by
  have h : (P*Q-R*S).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans hp) (natDegree_mul_le.trans hr))
  apply (coeffSum_le h).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (add_nonneg (mul_nonneg (coeffSum_nonneg _) (coeffSum_nonneg _))
    (mul_nonneg (coeffSum_nonneg _) (coeffSum_nonneg _)))
  intro z hz
  rw [eval_sub,eval_mul,eval_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (value_unit hz _) (value_unit hz _)
    (norm_nonneg _) (coeffSum_nonneg _)) (mul_le_mul (value_unit hz _) (value_unit hz _)
    (norm_nonneg _) (coeffSum_nonneg _))

end XXZ.Step65.Orbits.Annulus

end

/-! Step 65 orbit §2. Bound W by evaluating on the same fixed
circle used for the interpolation. Angular denominators enter
through 1/|sinh η|. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {M N : ℕ} {η v : ℂ} {P Q : ℂ[X]}

theorem sinh_circle (hv : ‖exp (2*v)‖ = 32) : 1 ≤ ‖sinh (2*v)‖ := by
  have hi : ‖(exp (2*v))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by linarith)
  rw [sinh,exp_neg,norm_div,Complex.norm_ofNat]
  linarith [norm_sub_norm_le (exp (2*v)) (exp (2*v))⁻¹]

theorem W_circle (hη : η.re = 0) (hv : ‖exp (2*v)‖ = 32)
    (hp : P.natDegree ≤ M) (hq : Q.natDegree ≤ N) :
    ‖sinh η‖ * ‖(W η P Q).eval (s v)‖ ≤
      24 * (coeffSum P * 11^M) * (coeffSum Q * 11^N) := by
  have hu := line_upper hv.ge (by linarith)
  have h₁ : ‖s (v+η/2)‖ ≤ 11 := by
    have h := line_shift (u:=η/2) (by simp [hη]) v
    exact line_upper (by linarith) (by linarith)
  have h₂ : ‖s (v-η/2)‖ ≤ 11 := by
    rw [sub_eq_add_neg]
    have h := line_shift (u:=-(η/2)) (by simp [hη]) v
    exact line_upper (by linarith) (by linarith)
  have hp' : 0 ≤ coeffSum P * 11^M := mul_nonneg (coeffSum_nonneg _) (by positivity)
  have he := congrArg norm (W_eval η P Q v)
  rw [two_shifts,←sinh_two_mul,norm_mul,norm_mul,norm_mul] at he
  apply (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (norm_nonneg _) (sinh_circle hv)) (norm_nonneg _)).trans
  rw [he]
  have hs : ‖1+s v‖ ≤ 12 := (norm_add_le _ _).trans (by rw [norm_one];linarith)
  apply (mul_le_mul hs (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans
  rw [norm_mul,norm_mul]
  have h₃ := mul_le_mul (eval_disk hp h₁) (eval_disk hq h₂) (norm_nonneg _) hp'
  have h₄ := mul_le_mul (eval_disk hp h₂) (eval_disk hq h₁) (norm_nonneg _) hp'
  linarith only [h₃,h₄]

theorem W_bound (hη : η.re = 0) (hn : sinh η ≠ 0)
    (hp : P.natDegree ≤ M) (hq : Q.natDegree ≤ N) :
    coeffSum (W η P Q) ≤ (M+N+1:ℝ) *
      (24 * (coeffSum P * 11^M) * (coeffSum Q * 11^N) / ‖sinh η‖) := by
  have hb := coeffSum_nonneg P
  have hc := coeffSum_nonneg Q
  apply (coeffSum_le ((W_le hn P Q).trans (Nat.add_le_add hp hq))).trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (by positivity)
  intro z hz
  apply annular_max (le_refl 32) _ (by linarith)
  intro w hw
  obtain ⟨v,rfl⟩ := as_exp (norm_pos_iff.mp (show 0 < ‖w‖ by linarith))
  rw [x_exp,le_div_iff₀ (norm_pos_iff.mpr hn),mul_comm]
  exact W_circle hη hw hp hq

end XXZ.Step65.Orbits.Annulus

end

/-! Step 65 orbit §2. Explicit estimates for the quotients in the
centre identity. These estimates depend on the coefficients of the
original polynomials and their first derivatives. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {m n d M N : ℕ} {P Q H A B D R U V : ℂ[X]} {η c : ℂ}

theorem monic_part (hA : A.Monic) (hR : R.Monic) (ha : A=R*P) :
    coeffSum R ≤ 2^R.natDegree * coeffSum A := by
  have hp : P.Monic := by
    have h := hA.leadingCoeff
    rw [ha,leadingCoeff_mul,hR.leadingCoeff,one_mul] at h
    exact h
  rw [ha]
  exact mignotte hp _

theorem source_factors (hR : R.Monic)
    (hp : P.natDegree + V.natDegree ≤ N) (hq : Q.natDegree + U.natDegree ≤ N)
    (ha : A = R*P) (hb : B = R*Q) :
    coeffSum (P*V-Q*U) ≤ (N+1:ℝ) *
      (2^P.natDegree*coeffSum A*coeffSum V+2^Q.natDegree*coeffSum B*coeffSum U) := by
  apply (products hp hq).trans
  have h₁ := mignotte hR P
  have h₂ := mignotte hR Q
  rw [mul_comm P R,←ha] at h₁
  rw [mul_comm Q R,←hb] at h₂
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₁ (coeffSum_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (coeffSum_nonneg _))) (by positivity)

theorem factor_bound (hQ : Q.Monic) (he : C c * X^n = Q*H + D)
    (hd : D.natDegree ≤ n) :
    coeffSum H ≤ 2^H.natDegree * ((n+1:ℝ)*(‖c‖+coeffSum D)) := by
  apply (mignotte hQ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm H Q,←sub_eq_iff_eq_add.mpr he]
  apply (coeffSum_le ((natDegree_sub_le _ _).trans
    (max_le (natDegree_C_mul_X_pow_le _ _) hd))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (add_nonneg (norm_nonneg _) (coeffSum_nonneg _))
  intro z hz
  rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow,hz,one_pow,mul_one]
  exact add_le_add le_rfl (value_unit hz _)

end XXZ.Step65.Orbits.Annulus

end

/-! Step 65 orbit §2. Angular denominators and the derivative of δ. -/
noncomputable section
open Complex Polynomial Finset
open scoped Real
namespace XXZ.Step65.Orbits.Annulus
open Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Arithmetic.Near
variable {m d : ℕ}

theorem sinh_angle_norm (d m : ℕ) : ‖sinh (angle d m)‖ = sigma (Arithmetic.Near.node m d) := by
  let u := (d:ℝ)*π/m
  have he : angle d m = (u:ℂ)*Complex.I := by
    unfold angle u
    push_cast
    ring
  rw [he,sinh_mul_I,norm_mul,norm_I,mul_one,←ofReal_sin,norm_real,Real.norm_eq_abs,sigma]
  change |Real.sin u| = Real.sqrt (1-(2*Real.cos u)^2/4)
  rw [show 1-(2*Real.cos u)^2/4=Real.sin u^2 by linarith [Real.sin_sq_add_cos_sq u],
    Real.sqrt_sq_eq_abs]

theorem inv_sinh_angle (hd : d.Coprime m) (hp : 0 < d) (ht : d < m) :
    ‖sinh (angle d m)‖⁻¹ ≤ m := by
  have hn : Arithmetic.Near.node m d ∈ nodes m := mem_image.mpr
    ⟨d,mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,ht⟩,hd⟩,rfl⟩
  have hm : 0 < (m:ℝ) := by exact_mod_cast (hp.trans ht)
  rw [sinh_angle_norm]
  have hs := (nodes_sigma hn).2.2
  have hx := (div_le_iff₀ hm).mp hs
  exact (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) hs)).mpr (by linarith)

theorem delta_norm (hm : 2 ≤ m) (hd : d.Coprime m) :
    ‖deriv (δ m) (angle d m)‖ = m*‖sinh (angle d m)‖⁻¹ := by
  let α := angle d m
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hz : sinh (m*α) = 0 := by
    have h := delta_zero (by omega : 0 < m) d
    rw [δ,div_eq_zero_iff] at h
    exact h.resolve_right hs
  have hc : ‖cosh (m*α)‖ = 1 := by
    have h := cosh_sq_sub_sinh_sq (m*α)
    rw [hz,zero_pow (by norm_num : 2 ≠ 0),sub_zero] at h
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp
    rw [←norm_pow,h,norm_one]
  have hp := ((hasDerivAt_id' α).const_mul (m:ℂ)).csinh.div (hasDerivAt_sinh α) hs
  change ‖deriv (fun t => sinh (m*t)/sinh t) α‖ = m*‖sinh α‖⁻¹
  erw [hp.deriv]
  simp [hz,norm_pow,hc]
  have hn := norm_pos_iff.mpr hs
  field_simp

end XXZ.Step65.Orbits.Annulus
