import AnnalsGibbs.ClaudeTBAMainA
import AnnalsGibbs.ClaudeTBAFourier
import AnnalsGibbs.ClaudeTBAAxCmp

/-!
Statement file for the kernels (4.1) (eq:axisK, thermal/06_hyperbolic.tex:5-15), Δ ≥ 1.

The paper defines s and a_j by their Fourier multipliers and then gives the explicit formulas, which are the definitions of
`ClaudeTBAMainA`.  Here the explicit kernels are shown to have these multipliers and to satisfy (I - 𝒦)a = e₁ s
(thermal/06_hyperbolic.tex:47).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main

/-- (4.1) (eq:axisK, thermal/06_hyperbolic.tex:5-15) at Δ = 1.  With f̂(k) = ∫ e^{ikx} f(x) dx, k real, the kernels
s(x) = 1/(4 cosh(πx/2)) and a_j(x) = j/(π(x²+j²)) have ŝ(k) = 1/(2 cosh k) and â_j(k) = e^{-j|k|}. -/
theorem eq_4_1_isotropic (k : ℝ) :
    ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (sLin x : ℂ) = ((1 / (2 * Real.cosh k) : ℝ) : ℂ) ∧
    ∀ j : ℕ, 1 ≤ j → ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (aLin j x : ℂ) = ((Real.exp (-(j * |k|)) : ℝ) : ℂ) :=
  fourier_line k

/-- The character e^{ikx} of the circle ℝ/2πℤ. -/
theorem fourier_real (k : ℤ) (x : ℝ) : fourier k (x : AddCircle (2 * π)) = Complex.exp (k * x * Complex.I) := ek_coe k x

/-- (4.1) (eq:axisK, thermal/06_hyperbolic.tex:5-15) for Δ > 1.  With f̂(k) = ∫ e^{ikx} f(x) dx over the circle of length 2π,
k an integer, ŝ(k) = 1/(2 cosh tk) and â_j(k) = e^{-jt|k|}. -/
theorem eq_4_1_easyAxis {t : ℝ} (ht : 0 < t) (k : ℤ) :
    ∫ x : AddCircle (2 * π), fourier k x * (sCir t x : ℂ) = ((1 / (2 * Real.cosh (t * k)) : ℝ) : ℂ) ∧
    ∀ j : ℕ, 1 ≤ j → ∫ x : AddCircle (2 * π), fourier k x * (aCir t j x : ℂ) =
      ((Real.exp (-(j * t * |(k:ℝ)|)) : ℝ) : ℂ) := by
  rw [sCir_eq]
  exact fourier_circle ht k

theorem green_of {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
    [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] (M : Model X volume)
    {j : ℕ} (hj : 1 ≤ j) (x : X) : M.a j x = (if j = 1 then M.S.s x else 0) + halfK M.S.s M.a j x := by
  have h : ∀ i, 1 ≤ i → Axis.LX volume (M.a i) := fun i hi => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact (Axis.ker_a M n).lx
  rw [halfK_eq, Axis.KOp_eq M h hj, Axis.Kf_a M hj]
  have := src_eq M.S.s 1 j x
  simp only [one_mul] at this
  rw [this]; ring

/-- (I - 𝒦)a = e₁ s (thermal/06_hyperbolic.tex:47) at Δ = 1: a_1 = s + s*a_2 and a_j = s*(a_{j-1} + a_{j+1}) for j ≥ 2. -/
theorem green_isotropic {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    aLin j x = (if j = 1 then sLin x else 0) + halfK sLin aLin j x := by
  rw [sLin_eq]
  exact green_of lineModel hj x

/-- (I - 𝒦)a = e₁ s (thermal/06_hyperbolic.tex:47) for Δ > 1. -/
theorem green_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {j : ℕ} (hj : 1 ≤ j) (x : AddCircle (2 * π)) :
    aCir t j x = (if j = 1 then sCir t x else 0) + halfK (sCir t) (aCir t) j x := by
  subst ht
  rw [sCir_eq]
  exact green_of (circleModel Δ hΔ) hj x

#print axioms eq_4_1_isotropic
#print axioms eq_4_1_easyAxis
#print axioms green_isotropic
#print axioms green_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
