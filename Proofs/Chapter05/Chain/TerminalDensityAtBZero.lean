import AnnalsGibbs.ClaudeTBAGapC12
import AnnalsGibbs.ClaudeTBAGapC18
import AnnalsGibbs.ClaudeTBAScatL

/-!
Reading edition, §5.4. At b = 0 the holomorphic identity for the odd part
determines W pointwise by taking the normal derivative of G from inside the strip.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Ang Lim

variable {α : ℝ} {J : ℕ}

/-- The last row has positive labels u, v, so the reduced denominator s = u + v exceeds one. -/
theorem WE_width (hC : Complete α J) : 0 < 1 / per α J ∧ 1 / per α J < 1 := by
  have hs := per_pos α J
  have hu : (1 : ℝ) ≤ (row α J).u := by exact_mod_cast u_pos α J hC.one_le
  have hv : (1 : ℝ) ≤ (row α J).v := by exact_mod_cast v_pos α J
  refine ⟨one_div_pos.mpr hs, (div_lt_one hs).mpr ?_⟩
  unfold per
  linarith

/-- In the strip, ∂ᵧG = -Im(D)/2. At b = 0 the formula for D gives a kernel
with parameter y/π, which remains regular at y = π/s. -/
theorem WE_zero_normal (hC : Complete α J) (z x : ℝ) {y : ℝ}
    (hy : |y| < π * (1 / per α J)) :
    deriv (GP (per α J) (WE α J 0 z) x) y =
      π / 2 * (Real.tanh (z / 2) * KK (y / π) x) := by
  have hw : |(wL (x, y)).im| < π / per α J := by
    rw [← mul_div_assoc, mul_one] at hy
    simpa [wL] using hy
  have hd := GP_grad (per_pos α J) hy (WE_int hC.isLen 0 z) x
  change _ = 1 / 2 * oddP α J 0 z (wL (x, y)) at hd
  have he : wL (x, y) / 2 = ((x / 2 : ℝ) : ℂ) + (y / 2 : ℝ) * Complex.I := by
    unfold wL
    push_cast
    ring
  rw [oddP_zero hC z hw, he,
      show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl] at hd
  have hi := congrArg Complex.im hd
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re,
    Complex.im_ofReal_mul, mul_assoc, neg_mul, Complex.neg_im, tanh_im] at hi
  unfold KK
  rw [show π * (y / π) = y by field_simp]
  rw [show 2 * (x / 2) = x by ring, show 2 * (y / 2) = y by ring] at hi
  have hform (u v : ℝ) : π / 2 * (Real.tanh (z / 2) * (u / (2 * π * v))) =
      1 / 2 * (1 / 2 * (Real.tanh (z / 2) * (u / v))) := by
    rw [mul_comm (2 * π), div_mul_eq_div_div]
    field_simp
  rw [hform]
  linarith

/-- W at b = 0 as a multiple of the kernel K_{1/s}. The equality holds even at x = 0. -/
theorem WE_zero_KK (hC : Complete α J) (z : ℝ) :
    WE α J 0 z = fun x => -Real.tanh (z / 2) * KK (1 / per α J) x := by
  funext x
  have hs := per_pos α J
  have hw := WE_width hC
  have hi := WE_int hC.isLen 0 z
  obtain ⟨hc, M, hM⟩ := WE_reg α J 0 z
  let a := π * (1 / per α J)
  have ha : 0 < a := by unfold a; positivity
  have hleft := (GP_edge hs hc hi hM x).1
  have he : a / π = 1 / per α J := mul_div_cancel_left₀ _ Real.pi_ne_zero
  have hcont : ContinuousAt (fun y : ℝ => π / 2 * (Real.tanh (z / 2) * KK (y / π) x)) a := by
    have hd : Real.cosh x + Real.cos (π * (a / π)) ≠ 0 := by
      rw [he]
      exact (KK_den_pos hw.1 hw.2 x).ne'
    have hn : ContinuousAt (fun y => Real.sin (π * (y / π))) a := by fun_prop
    have hd' : ContinuousAt (fun y => 2 * π * (Real.cosh x + Real.cos (π * (y / π)))) a := by
      fun_prop
    exact continuousAt_const.mul (continuousAt_const.mul (hn.div hd'
      (mul_ne_zero (by positivity : (2 : ℝ) * π ≠ 0) hd)))
  have hright : HasDerivWithinAt (GP (per α J) (WE α J 0 z) x)
      (π / 2 * (Real.tanh (z / 2) * KK (1 / per α J) x)) (Iic a) a := by
    have hmem : Ioo (-a) a ∈ 𝓝[<] a := Ioo_mem_nhdsLT (by linarith)
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-a) a)
      (fun y hy => (GP_y hs (abs_lt.mpr hy) hi x).differentiableAt.differentiableWithinAt)
      (GP_cont hs hi hM x).continuousWithinAt hmem ?_
    have ht := hcont.tendsto
    rw [he] at ht
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hmem] with y hy
    exact (WE_zero_normal hC z x (abs_lt.mpr hy)).symm
  have heq := (uniqueDiffWithinAt_Iic a).eq_deriv _ hleft hright
  apply mul_left_cancel₀ (show π / 2 ≠ 0 by positivity)
  linear_combination -heq

/-- The explicit profile in §5.4. Only s occurs in the angle dependence. -/
theorem WE_zero_profile (hC : Complete α J) (z x : ℝ) :
    WE α J 0 z x = -Real.tanh (z / 2) *
      (Real.sin (π / per α J) / (2 * π * (Real.cosh x + Real.cos (π / per α J)))) := by
  rw [WE_zero_KK hC z]
  simp only [KK, ← mul_div_assoc, mul_one]

/-- The mass is -tanh(z/2)/s. -/
theorem WE_zero_integral (hC : Complete α J) (z : ℝ) :
    ∫ x, WE α J 0 z x = -Real.tanh (z / 2) / per α J := by
  obtain ⟨hp, hl⟩ := WE_width hC
  rw [WE_zero_KK hC z, integral_const_mul, integral_KK hp hl]
  ring

/-- The Fourier transform with the manuscript's positive exponential, including k = 0. -/
theorem WE_zero_ft (hC : Complete α J) (z k : ℝ) :
    ft (WE α J 0 z) k = ((-Real.tanh (z / 2) * Sh (1 / per α J) k : ℝ) : ℂ) := by
  obtain ⟨hp, hl⟩ := WE_width hC
  rw [WE_zero_KK hC z, ft_smul, ft_KK (by rwa [abs_of_pos hp]), Complex.ofReal_mul]

#print axioms WE_zero_normal
#print axioms WE_zero_KK
#print axioms WE_zero_profile
#print axioms WE_zero_integral
#print axioms WE_zero_ft

end XXZ.AnnalsGibbs.TBA.Plane

