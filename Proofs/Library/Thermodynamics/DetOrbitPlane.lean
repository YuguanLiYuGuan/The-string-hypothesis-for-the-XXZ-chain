import XXZ.PhaseFourDetOrbitConvolution

/-! Pass the ordinary complex plane bounds on f and its
antiholomorphic derivative to the logarithmic coordinate. -/
noncomputable section
open Complex Polynomial
open scoped Real ComplexConjugate
namespace XXZ.Step65.Orbits.Annulus
variable {a : ℕ} {q B H : ℝ} {f : ℂ → ℂ}

theorem area_linear (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    I*A z-A (I*z) = conj z*(I*A 1-A I) := by
  have hz : z = z.re • (1:ℂ) + z.im • I := by
    simp only [real_smul,mul_one,re_add_im]
  have hi : I*z = (-z.im) • (1:ℂ) + z.re • I := by
    apply Complex.ext <;> simp [mul_re,mul_im]
  have hc : conj z = (z.re : ℂ) - (z.im:ℂ)*I := by
    apply Complex.ext <;> simp
  rw [hi,hc,show A z = A (z.re • (1:ℂ)+z.im • I) from congrArg A hz,
    map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [real_smul,ofReal_neg]
  linear_combination ((z.im:ℂ)*A 1)*I_sq

theorem area_log (hf : ContDiff ℝ 1 f) (z : ℂ) :
    area (f ∘ exp) z = conj (exp z) * area f (exp z) := by
  have h := ((hf.differentiable one_ne_zero) (exp z)).hasFDerivAt.comp z
    ((hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ)
  unfold area
  rw [h.fderiv]
  change I*((fderiv ℝ f (exp z)) ((1:ℂ)*exp z)) -
    fderiv ℝ f (exp z) (I*exp z) = _
  rw [one_mul]
  exact area_linear _ _

structure Plane (a : ℕ) (q B H : ℝ) (f : ℂ → ℂ) : Prop where
  regular : ContDiff ℝ 1 f
  pos : 0 < q
  le_one : q ≤ 1
  error : 0 ≤ B
  growth : 0 ≤ H
  small : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ H ∧ ‖area f z‖ ≤ B
  large : ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖f z‖ ≤ H*‖z‖^((a:ℝ)-q) ∧ ‖z‖*‖area f z‖ ≤ B*‖z‖^((a:ℝ)-q)

theorem Plane.bounds (h : Plane a q B H f) : Bounds a q B H (f ∘ exp) := by
  refine ⟨h.regular.comp (by fun_prop),fun z => congrArg f (exp_periodic z),
    h.pos,h.le_one,h.error,h.growth,?_,?_⟩
  · intro x hx t
    have ht : ‖exp (x+t*I)‖ ≤ 1 := by simpa [norm_exp] using hx
    obtain ⟨h₁,h₂⟩ := h.small _ ht
    refine ⟨h₁,?_⟩
    rw [area_log h.regular,norm_mul,norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans h₂
  intro x hx t
  have ht : ‖exp (x+t*I)‖ = Real.exp x := by simp [norm_exp]
  have hs := h.large (exp (x+t*I)) (by rw [ht];exact Real.one_le_exp_iff.mpr hx)
  rw [Function.comp_apply,area_log h.regular,norm_mul,norm_conj,mul_comm ((a:ℝ)-q) x,Real.exp_mul]
  simpa only [ht] using hs

theorem Plane.approx (hf : Plane a q B H f) :
    ∃ P : ℂ[X], P.degree < a ∧
      ∀ (R G : ℂ[X]) {E : ℝ}, (∀ z : ℂ, ‖z‖ = 1 → ‖G.eval z-f z*R.eval z‖ ≤ E) →
        ∀ k, ‖(G-P*R).coeff k‖ ≤ E + (∑ j ∈ R.support, ‖R.coeff j‖)*(B/q) := by
  refine ⟨trunc a (f ∘ exp),degree_trunc a _,fun R G _ h k => hf.bounds.approx R G ?_ k⟩
  intro t
  exact h _ (by simp [norm_exp])

end XXZ.Step65.Orbits.Annulus
