import XXZ.ArithmeticGeometry

namespace XXZ.Arithmetic

/-- On the real axis the polynomial inequality in the definition of S₀
cannot hold outside the closed unit interval, since there its difference
from equality is the positive square (x² - 1)². -/
theorem real_mem_S₀ {z : ℂ} (h : z.im = 0) : z ∈ S₀ ↔ ‖z‖ ≤ 1 := by
  refine ⟨fun hz => ?_, fun h₁ => Or.inl h₁⟩
  rcases hz with h₁ | h₂
  · exact h₁
  by_contra! hgt
  have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
  have hs : 1 < z.re ^ 2 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs] at hgt
    have hs := pow_lt_pow_left₀ hgt zero_le_one (by decide : 2 ≠ 0)
    rwa [one_pow, sq_abs] at hs
  rw [hz, show (2 : ℂ) * (z.re : ℂ) ^ 2 - 1 = Complex.ofReal (2 * z.re ^ 2 - 1) by
      push_cast; rfl,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 2 * z.re ^ 2 - 1),
    show 4 = 2 * 2 by decide, pow_mul, sq_abs] at h₂
  nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]

end XXZ.Arithmetic
