import XXZ.PhaseFourGAngleWeights

/-! Step 69 §3. Evaluate the sum of reciprocal squares from the Mathlib
Mittag-Leffler expansion of cotangent. Remove both neighboring poles before
differentiating, so the derivative series is uniformly bounded on (0,1). -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

private def partialFraction (n : ℕ) (x : ℝ) : ℝ :=
  1 / (x + (n+1:ℝ)) - 1 / ((n+2:ℝ) - x)

private def derivativeTerm (n : ℕ) (x : ℝ) : ℝ :=
  -(1 / (x + (n+1:ℝ))^2 + 1 / ((n+2:ℝ)-x)^2)

private def derivativeBound (n : ℕ) : ℝ := 2 / (n+1:ℝ)^2

private theorem derivativeBound_sum : Summable derivativeBound := by
  unfold derivativeBound
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < (2:ℕ) by decide))
  simpa [div_eq_mul_inv] using h.mul_left 2

private theorem partialFraction_deriv (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (partialFraction n) (derivativeTerm n x) x := by
  have ha : 0 < x + (n+1:ℝ) := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hb : 0 < (n+2:ℝ) - x := by linarith [hx.2, Nat.cast_nonneg (α := ℝ) n]
  have h1 := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).add_const (n+1:ℝ)) ha.ne'
  have h2 := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).const_sub (n+2:ℝ)) hb.ne'
  convert h1.sub h2 using 1
  · rfl
  · unfold derivativeTerm
    ring

private theorem derivativeTerm_bound (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖derivativeTerm n x‖ ≤ derivativeBound n := by
  have h : (0:ℝ) < n+1 := by positivity
  have ha : (n+1:ℝ) ≤ x+(n+1:ℝ) := le_add_of_nonneg_left hx.1.le
  have hb : (n+1:ℝ) ≤ (n+2:ℝ)-x := by linarith [hx.2]
  rw [derivativeTerm, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), derivativeBound,
    show (2:ℝ) / (n+1:ℝ)^2 = 1/(n+1:ℝ)^2 + 1/(n+1:ℝ)^2 by ring]
  exact add_le_add
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h.le ha _))
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h.le hb _))

private theorem partialFraction_half : Summable (fun n => partialFraction n (1/2)) := by
  have he (n : ℕ) : partialFraction n (1/2) = 0 := by
    rw [partialFraction, show (1:ℝ)/2+(n+1) = n+2-1/2 by ring, sub_self]
  simp only [he, summable_zero]

private theorem partialFraction_sum {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∑' n, partialFraction n x = π*cot (π*x) - 1/x + 1/(1-x) := by
  have hg := summable_of_summable_hasDerivAt_of_isPreconnected
    (g := partialFraction) (g' := derivativeTerm) derivativeBound_sum isOpen_Ioo isPreconnected_Ioo
    partialFraction_deriv derivativeTerm_bound (show (1:ℝ)/2 ∈ Ioo 0 1 by norm_num)
    partialFraction_half hx
  have hc : (x:ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n,hn⟩
    have h : (n:ℝ) = x := by simpa using congrArg Complex.re hn
    have h1 : 0 < n := by exact_mod_cast (h.symm ▸ hx.1 : (0:ℝ) < n)
    have h2 : n < 1 := by exact_mod_cast (h.symm ▸ hx.2 : (n:ℝ) < 1)
    omega
  let f (n : ℕ) := 1/(x - (n+1:ℝ)) + 1/(x + (n+1:ℝ))
  have hf : Summable f := by
    apply Complex.summable_ofReal.mp
    simpa only [f, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast] using summable_cotTerm hc
  have hcot : π*cot (π*x) - 1/x = ∑' n, f n := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_tsum, f, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_cot]
    exact cot_series_rep' hc
  let F := fun n : ℕ => 1 / ((n+1:ℝ)-x)
  have ht : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n+1:ℝ)-x) atTop atTop :=
      tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by linarith [hx.2])
        tendsto_natCast_atTop_atTop
    unfold F
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h
  have he (n : ℕ) : f n = partialFraction n x + (F (n+1) - F n) := by
    unfold f F partialFraction
    push_cast
    rw [show (n:ℝ) + 1 + 1 = n+2 by ring, ← neg_sub (n+1:ℝ) x, div_neg]
    ring
  rw [hcot, tsum_telescope hf hg ht he, show F 0 = 1/(1-x) by simp [F]]
  ring

private theorem cot_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => π*cot (π*y) - 1/y + 1/(1-y))
      (-(π^2 / sin (π*x)^2) + 1/x^2 + 1/(1-x)^2) x := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)
  have h := (hasDerivAt_id' x).const_mul π
  have hcot : HasDerivAt (fun y => π*cot (π*y)) (-(π^2 / sin (π*x)^2)) x := by
    simp only [cot_eq_cos_div_sin]
    convert (h.cos.fun_div h.sin hs.ne').const_mul π using 1
    · ring_nf
      field_simp
      nlinarith [sin_sq_add_cos_sq (π*x)]
  have h1 := (hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx.1.ne'
  have h2 := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).const_sub 1)
    (sub_pos.mpr hx.2).ne'
  convert (hcot.sub h1).add h2 using 1
  ring

theorem reciprocal_squares {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (∑' n : ℕ, (1 / (x+(n+1:ℝ))^2 + 1 / ((n+2:ℝ)-x)^2)) =
      π^2 / sin (π*x)^2 - 1/x^2 - 1/(1-x)^2 := by
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := partialFraction) (g' := derivativeTerm) derivativeBound_sum isOpen_Ioo isPreconnected_Ioo
    partialFraction_deriv derivativeTerm_bound (show (1:ℝ)/2 ∈ Ioo 0 1 by norm_num)
    partialFraction_half hx
  have he : (fun y => ∑' n, partialFraction n y) =ᶠ[𝓝 x]
      (fun y => π*cot (π*y) - 1/y + 1/(1-y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact partialFraction_sum hy
  have h' := h.unique ((cot_deriv hx).congr_of_eventuallyEq he)
  simp only [derivativeTerm, tsum_neg] at h'
  linarith only [h']

end XXZ.Step70.Angles
