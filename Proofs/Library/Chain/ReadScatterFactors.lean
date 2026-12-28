import ReadScatterBase

/-! The elementary quotients, including every real centre. -/
noncomputable section
open Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Scatter
open Raw Scat

theorem phiR_nontrivial : ∃ a, phiR a ≠ 0 := ⟨1, by norm_num [phiR]⟩

theorem phiT_nontrivial : ∃ a, phiT a ≠ 0 :=
  ⟨π, by rw [phiT, Complex.sin_pi_div_two]; exact one_ne_zero⟩

theorem phiH_nontrivial : ∃ a, phiH a ≠ 0 := by
  refine ⟨2, ?_⟩
  rw [phiH, div_self (by norm_num : (2 : ℂ) ≠ 0), ← Complex.ofReal_one, ← Complex.ofReal_sinh]
  exact_mod_cast (Real.sinh_ne_zero.2 one_ne_zero)

theorem line (n : ℤ) (x : ℝ) : ∃ F, Single phiR 1 0 n F x := by
  have hd : Differentiable ℂ phiR := by unfold phiR; fun_prop
  by_cases hn : n = 0
  · subst n; exact ⟨_, zero_length hd phiR_nontrivial ..⟩
  have H : ∀ k : ℤ, k ≠ 0 → shift phiR 1 0 k x ≠ 0 := by
    intro k hk h
    have hi := congrArg Complex.im h
    simp [shift, phiR] at hi
    exact hk hi
  exact ⟨_, regular hd (H n hn) (H (-n) (neg_ne_zero.2 hn))⟩

theorem circle {t : ℝ} (ht : 0 < t) (n : ℤ) (x : ℝ) : ∃ F, Single phiT t 0 n F x := by
  have hd : Differentiable ℂ phiT := by unfold phiT; fun_prop
  by_cases hn : n = 0
  · subst n; exact ⟨_, zero_length hd phiT_nontrivial ..⟩
  have H : ∀ k : ℤ, k ≠ 0 → shift phiT t 0 k x ≠ 0 := by
    intro k hk h
    obtain ⟨l, hl⟩ := Complex.sin_eq_zero_iff.1 h
    have hi := congrArg Complex.im hl
    simp [Complex.mul_im, hk, ht.ne'] at hi
  exact ⟨_, regular hd (H n hn) (H (-n) (neg_ne_zero.2 hn))⟩

theorem sin_shift {t : ℝ} (m n : ℤ) (hs : Real.sin (m * π + n * t) = 0) :
    Real.sin (n * t) = 0 := by
  rw [show n * t = (m * π + n * t) - m * π by ring, Real.sin_sub, hs, Real.sin_int_mul_pi]
  ring

/-- sin(nt) = 0 includes both the zero angle and the angle π when φ ∈ πℤ. -/
theorem plane_constant (t φ : ℝ) (n : ℤ) (hs : Real.sin (n * t) = 0) (x : ℝ) :
    (∀ z, shift phiH t φ (-n) z ≠ 0 →
      shift phiH t φ n z / shift phiH t φ (-n) z = Real.cos (n * t)) ∧
    logDeriv (fun _ : ℂ => (Real.cos (n * t) : ℂ)) x = 0 ∧
    Single phiH t φ n (fun _ => Real.cos (n * t)) x := by
  have hc : Real.cos (n * t) ≠ 0 := by
    intro h
    have H := Real.sin_sq_add_cos_sq (n * t)
    rw [hs, h] at H
    norm_num at H
  refine cancel_constant (by unfold phiH; fun_prop) phiH_nontrivial (by exact_mod_cast hc) ?_ x
  intro z
  unfold shift phiH
  rw [show (z + φ * Complex.I + n * (t * Complex.I)) / 2 =
      (z + φ * Complex.I + ((-n : ℤ) : ℂ) * (t * Complex.I)) / 2 +
        ((n * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, hs]
  simp [mul_comm]

/-- The zero angle in §7.1, including x = 0. -/
theorem plane_zero (t : ℝ) (m n k : ℤ) (h : m * π + n * t = k * (2 * π)) (x : ℝ) :
    Single phiH t (m * π) n (fun _ => Real.cos (n * t)) x ∧
    rawA phiH t n (m * π) x = 0 := by
  have hs : Real.sin (m * π + n * t) = 0 := by
    rw [h, show k * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
  obtain ⟨_, hd, H⟩ := plane_constant t (m * π) n (sin_shift m n hs) x
  exact ⟨H, by rw [← H.kernel, hd, mul_zero]⟩

theorem plane (t : ℝ) (m n : ℤ) (x : ℝ) : ∃ F, Single phiH t (m * π) n F x := by
  by_cases hs : Real.sin (n * t) = 0
  · exact ⟨_, (plane_constant t (m * π) n hs x).2.2⟩
  have H : ∀ j : ℤ, Real.sin (j * t) ≠ 0 → shift phiH t (m * π) j x ≠ 0 := by
    intro j hj h
    unfold shift phiH at h
    have hzero := (Complex.sin_mul_I _).trans (congrArg (· * Complex.I) h)
    rw [zero_mul] at hzero
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hzero
    have hr := congrArg Complex.re hk
    simp [Complex.mul_re, Complex.mul_im] at hr
    apply hj
    apply sin_shift m j
    rw [show m * π + j * t = ((-2 * k : ℤ) : ℝ) * π by push_cast; linarith,
      Real.sin_int_mul_pi]
  refine ⟨_, regular (by unfold phiH; fun_prop) (H n hs) (H (-n) ?_)⟩
  simpa using hs

#print axioms phiR_nontrivial
#print axioms phiT_nontrivial
#print axioms phiH_nontrivial
#print axioms line
#print axioms circle
#print axioms sin_shift
#print axioms plane_constant
#print axioms plane_zero
#print axioms plane
end XXZ.AnnalsGibbs.TBA.Scatter
end
