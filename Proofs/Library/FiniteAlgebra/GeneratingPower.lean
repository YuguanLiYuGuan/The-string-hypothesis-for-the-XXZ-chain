import XXZ.PhaseThreeGeneratingTaylor

/-! Step 61 arithmetic §2. Put τ = z/√n. The difference between the
leading base and its centering factor is of order 1/n. -/

noncomputable section
open Finset Filter Complex
open Polynomial.Chebyshev
open scoped Topology
namespace XXZ.PhaseThreeCount.Main

variable {s : ℕ}

def theta (z : ℂ) (n : ℕ) := argCos (2*exp (scale z n)-1)
def shift (s : ℕ) (z : ℂ) (n : ℕ) := (cos (theta z n / s)-1)/2

theorem theta_limit (z : ℂ) : Tendsto (theta z) atTop (𝓝 0) := by
  apply argCos_limit
  simpa only [mul_one,show (2:ℂ)-1=1 by norm_num] using
    (((exp_scale_limit z).const_mul 2).sub_const 1)

theorem shift_limit (s : ℕ) (z : ℂ) : Tendsto (shift s z) atTop (𝓝 0) := by
  have h := ((continuous_cos.continuousAt.tendsto.comp
    ((theta_limit z).div_const (s:ℂ))).sub_const 1).div_const 2
  rw [zero_div,cos_zero,sub_self,zero_div] at h
  exact h

theorem shift_relation (hs : 0 < s) (z : ℂ) (n : ℕ) :
    (T ℂ s).eval (1+2*shift s z n) = 2*exp (scale z n)-1 := by
  have he : 1+2*shift s z n = cos (theta z n / s) := by unfold shift; ring
  rw [he,T_complex_cos,Int.cast_natCast,
    mul_div_cancel₀ _ (show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne'),theta,cos_argCos]

theorem shift_expansion (hs : 0 < s) (z : ℂ) :
    ∃ B : ℂ → ℂ, Continuous B ∧ B 0 = (s:ℂ)^2*((s:ℂ)^2-1)/3 ∧
      ∀ n, exp (scale z n)-1 = (s:ℂ)^2*shift s z n + shift s z n ^ 2 * B (shift s z n) := by
  obtain ⟨B,hb,h0,h⟩ := cheb_expansion s
  refine ⟨B,hb,h0,fun n => ?_⟩
  linear_combination (h (shift s z n) - shift_relation hs z n)/2

theorem shift_sq (hs : 0 < s) (z : ℂ) :
    Tendsto (fun n : ℕ => n * shift s z n ^ 2) atTop (𝓝 (z^2 / (s:ℂ)^4)) := by
  obtain ⟨B,hb,_,h⟩ := shift_expansion hs z
  let L n := (s:ℂ)^2 + shift s z n * B (shift s z n)
  have ht := shift_limit s z
  have hl : Tendsto L atTop (𝓝 ((s:ℂ)^2)) := by
    have hl := (ht.mul (hb.continuousAt.tendsto.comp ht)).const_add ((s:ℂ)^2)
    rw [zero_mul,add_zero] at hl
    exact hl
  have hnz : (s:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs.ne')
  have lim := (exp_scale_sq z).div (hl.pow 2) (pow_ne_zero _ hnz)
  rw [← pow_mul] at lim
  refine lim.congr' ?_
  filter_upwards [hl.eventually_ne hnz] with n hn
  have he : exp (scale z n)-1 = shift s z n * L n := by rw [h]; unfold L; ring
  simp only [Pi.div_apply,he,mul_pow,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]

theorem center_expansion (hs : 0 < s) (z : ℂ) :
    ∃ B : ℂ → ℂ, Continuous B ∧ B 0 = (s:ℂ)^2*((s:ℂ)^2-1)/2 ∧
      ∀ n, exp (scale z n)-1 =
        (s:ℂ)^2*(exp (scale (z/(s:ℂ)^2) n)-1) +
        (exp (scale (z/(s:ℂ)^2) n)-1)^2 * B (exp (scale (z/(s:ℂ)^2) n)-1) := by
  obtain ⟨B,hb,h0,h⟩ := binomial_expansion (s^2)
  push_cast at h0 h
  refine ⟨B,hb,h0,fun n => ?_⟩
  have h' := h (exp (scale (z/(s:ℂ)^2) n)-1)
  rw [add_sub_cancel,← exp_nat_mul, Nat.cast_pow,show (s:ℂ)^2 * scale (z/(s:ℂ)^2) n =
      scale z n by unfold scale; rw [← mul_div_assoc,mul_div_cancel₀ _ (pow_ne_zero _
        (show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne'))]] at h'
  linear_combination h'

theorem center_limit (hs : 0 < s) (z : ℂ) :
    Tendsto (fun n : ℕ => n * ((1+shift s z n) / exp (scale (z/(s:ℂ)^2) n) - 1))
      atTop (𝓝 (z^2 * ((s:ℂ)^2 - 1) / (6*(s:ℂ)^4))) := by
  obtain ⟨A,ha,ha0,hA⟩ := shift_expansion hs z
  obtain ⟨B,hb,hb0,hB⟩ := center_expansion hs z
  let v n := exp (scale (z/(s:ℂ)^2) n)
  have hv : Tendsto v atTop (𝓝 1) := exp_scale_limit _
  have hv' : Tendsto (fun n => v n - 1) atTop (𝓝 0) := by
    simpa only [sub_self] using hv.sub_const 1
  have h1 := (shift_sq hs z).mul (ha.continuousAt.tendsto.comp (shift_limit s z))
  have h2 := (exp_scale_sq (z/(s:ℂ)^2)).mul (hb.continuousAt.tendsto.comp hv')
  have h := ((h2.sub h1).div_const ((s:ℂ)^2)).div hv one_ne_zero
  have hnz : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [ha0,hb0,div_one] at h
  convert! h.congr' (f₂ := fun n : ℕ => n * ((1+shift s z n) / v n - 1)) ?_ using 2
  · field_simp
    ring
  refine Eventually.of_forall fun n => ?_
  have e : (v n-1)^2 * B (v n-1) - shift s z n ^ 2 * A (shift s z n) =
      (s:ℂ)^2 * (1+shift s z n - v n) := by
    unfold v
    linear_combination hA n - hB n
  change (n * (v n-1)^2 * B (v n-1) - n * shift s z n ^ 2 * A (shift s z n)) /
    (s:ℂ)^2 / v n = _
  rw [mul_assoc,mul_assoc (n:ℂ),← mul_sub,e]
  have hvn : v n ≠ 0 := exp_ne_zero _
  field_simp

theorem centered_power (hs : 0 < s) (z : ℂ) :
    Tendsto (fun n : ℕ => (((2+2*cos (theta z n / s))/4) /
      exp (scale (z/(s:ℂ)^2) n))^n)
      atTop (𝓝 (exp (z^2 * ((s:ℂ)^2 - 1) / (6*(s:ℂ)^4)))) := by
  apply (tendsto_one_add_pow_exp_of_tendsto (center_limit hs z)).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [shift]
  ring

end XXZ.PhaseThreeCount.Main
