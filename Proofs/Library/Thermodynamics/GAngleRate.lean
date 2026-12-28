import XXZ.PhaseFourGAngleFormula

/-! Uniform two-sided estimates for the jump in Step 70 (3). -/
noncomputable section
open Set Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Angles

private def invSquare (n : ℕ) : ℝ := 1 / (n+1:ℝ)^2

private theorem invSquare_sum : Summable invSquare := by
  unfold invSquare
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < (2:ℕ) by decide))

private def C : ℝ := ∑' n, invSquare n

private theorem C_pos : 0 < C :=
  invSquare_sum.tsum_pos (fun n => by unfold invSquare; positivity) 0 (by norm_num [invSquare])

theorem J_series {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ => 4*x^2 / ((n+1:ℝ)^2-x^2)) (J x) := by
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
  have hx' := hx.1
  have hj : J x = (-2*x)*(∑' n, f n) := by
    rw [J_eq hx', ← hcot]
    field_simp
    ring
  rw [hj]
  apply (hf.hasSum.mul_left (-2*x)).congr_fun
  intro n
  have hn : x < (n+1:ℝ) := by linarith [hx.2, Nat.cast_nonneg (α := ℝ) n]
  have hn' : x - (n+1:ℝ) ≠ 0 := (sub_neg.mpr hn).ne
  have hn'' : 0 < (n+1:ℝ)^2 - x^2 := sub_pos.mpr (pow_lt_pow_left₀ hn hx'.le (by decide))
  unfold f
  field_simp
  ring

private theorem J_bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    4*x^2 ≤ J x ∧ J x ≤ 8*x^2*C := by
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have hh (n : ℕ) : x^2 ≤ (n+1:ℝ)^2/2 := by
    have h0 : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (by positivity)
    nlinarith [hx.1,hx.2]
  have hp (n : ℕ) : 0 < (n+1:ℝ)^2 - x^2 := by
    linarith [hh n,show 0 < (n+1:ℝ)^2 by positivity]
  have h := (J_series hx').summable
  rw [← (J_series hx').tsum_eq]
  constructor
  · have hlow := h.sum_le_tsum {0} (fun n _ => div_nonneg (by positivity) (hp n).le)
    rw [sum_singleton] at hlow
    apply le_trans _ hlow
    rw [le_div_iff₀ (hp 0)]
    norm_num
    nlinarith [sq_nonneg (x^2)]
  · unfold C
    rw [← tsum_mul_left]
    refine h.tsum_le_tsum ?_ (invSquare_sum.mul_left (8*x^2))
    intro n
    rw [invSquare,← mul_div_assoc,mul_one,div_le_div_iff₀ (hp n) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (hh n) (sq_nonneg x)]

private theorem squareSeries_bounds {v s : ℕ} (hs : 0 < s) (hvs : v ≤ s) :
    1/(4*(s:ℝ)^2) ≤ squareSeries v s ∧ squareSeries v s ≤ C / (s:ℝ)^2 := by
  have h := summable_square (v := v) hs
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  constructor
  · have hl := h.sum_le_tsum {0} (fun _ _ => sq_nonneg _)
    rw [sum_singleton,frac,div_pow,one_pow,Nat.cast_zero,zero_add,one_mul] at hl
    apply le_trans _ hl
    apply one_div_le_one_div_of_le (by positivity)
    have hv : (v:ℝ) ≤ s := by exact_mod_cast hvs
    nlinarith [Nat.cast_nonneg (α := ℝ) v]
  · unfold squareSeries C
    rw [← tsum_div_const]
    refine h.tsum_le_tsum ?_ (invSquare_sum.div_const _)
    intro n
    rw [frac,div_pow,one_pow,invSquare,div_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity))

/-- Constants in the Θ(s⁻³) estimate do not depend on the numerator. -/
theorem jump_bounds :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ u v s : ℕ, 0 < u → 0 < v → u+v = s →
      c/(s:ℝ)^3 ≤ jump u v ∧ jump u v ≤ K/(s:ℝ)^3 := by
  refine ⟨4,32*C^2,by norm_num,by have := C_pos; positivity,?_⟩
  intro u v s hu hv he
  have hs : 0 < s := by omega
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hx : 1/(s:ℝ) ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ s by omega))⟩
  obtain ⟨h1,h2⟩ := J_bounds hx
  obtain ⟨h3,h4⟩ := squareSeries_bounds hs (show u ≤ s by omega)
  obtain ⟨h5,h6⟩ := squareSeries_bounds hs (show v ≤ s by omega)
  rw [jump_series hu hv,← Nat.cast_add,he]
  constructor
  · calc
      _ = 2 * (s:ℝ) * (4*(1/(s:ℝ))^2) * (1/(4*(s:ℝ)^2) + 1/(4*(s:ℝ)^2)) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
        (add_le_add h3 h5) (by positivity) (mul_nonneg (by positivity) (J_pos hx).le)
  · calc
      _ ≤ 2 * (s:ℝ) * (8*(1/(s:ℝ))^2*C) * (C/(s:ℝ)^2 + C/(s:ℝ)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) (add_le_add h4 h6)
          ((show (0:ℝ) ≤ 1/(4*(s:ℝ)^2) + 1/(4*(s:ℝ)^2) by positivity).trans (add_le_add h3 h5))
          (by have := C_pos; positivity)
      _ = _ := by field_simp; ring

end XXZ.Step70.Angles
