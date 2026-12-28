import Bridge.SixState
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
For the Jensen estimate in Theorem 6.3(3), count available positions by zeros of
an analytic function. On the real axis it equals 2i Im(A · conj(B)).
A common zero gives a zero of this function
regardless of the limiting value of the quotient.

We use Mathlib v4.36.0 (Apache 2.0), in particular `DifferentiableAt.conj_conj`
and `Complex.norm_mul_sin_arg`.
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Star.lean#L117
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L71
-/

noncomputable section
open Set Filter Metric
open scoped Topology ComplexConjugate
set_option autoImplicit false

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six

def crossPhase (A B : ℂ → ℂ) (z : ℂ) : ℂ :=
  A z * conj (B (conj z)) - conj (A (conj z)) * B z

variable {A B : ℂ → ℂ} {R : ℝ}

private theorem conj_mem_disc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    conj z ∈ closedBall (0 : ℂ) R := by
  simpa only [mem_closedBall, dist_zero_right, Complex.norm_conj] using hz

private theorem reflected_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) (closedBall 0 R) := by
  intro z hz
  have hd := Complex.analyticAt_iff_eventually_differentiableAt.mp (hf _ (conj_mem_disc hz))
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually hd] with w hw
  have h := hw.conj_conj
  rw [Complex.conj_conj] at h
  exact h

theorem cross_analytic (hA : AnalyticOnNhd ℂ A (closedBall 0 R))
    (hB : AnalyticOnNhd ℂ B (closedBall 0 R)) :
    AnalyticOnNhd ℂ (crossPhase A B) (closedBall 0 R) :=
  (hA.mul (reflected_analytic hB)).sub ((reflected_analytic hA).mul hB)

theorem cross_upper {L : ℕ} {C : ℝ} (hL : 0 < L)
    (hA : ∀ z ∈ closedBall (0 : ℂ) R, ‖A z‖ ≤ Real.exp (C * L))
    (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖B z‖ ≤ Real.exp (C * L)) :
    ∀ z ∈ closedBall (0 : ℂ) R, ‖crossPhase A B z‖ ≤ Real.exp ((2 * C + 1) * L) := by
  intro z hz
  have hc := conj_mem_disc hz
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have h2 : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  refine (add_le_add (mul_le_mul (hA z hz) (hB _ hc) (norm_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul (hA _ hc) (hB z hz) (norm_nonneg _) (Real.exp_pos _).le)).trans ?_
  rw [← two_mul, show (2 * C + 1) * (L : ℝ) = L + (C * L + C * L) by ring,
    Real.exp_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The quotient is only used in the punctured neighbourhood of the physical
point x. The local coordinate may tend to any real point y. -/
theorem cross_zero {Ψ φ : ℂ → ℂ} {x y : ℝ} (hx : Avail Ψ x)
    (hφ : Tendsto φ (𝓝[≠] (x : ℂ)) (𝓝 (y : ℂ)))
    (he : Ψ =ᶠ[𝓝[≠] (x : ℂ)] fun z => A (φ z) / B (φ z))
    (hA : ContinuousAt A y) (hB : ContinuousAt B y) : crossPhase A B y = 0 := by
  unfold crossPhase
  rw [Complex.conj_ofReal]
  by_cases hb : B y = 0
  · simp [hb]
  obtain ⟨u, _, hu⟩ := hx
  have e : A y / B y = -(u : ℂ) := tendsto_nhds_unique
    ((hA.tendsto.comp hφ).div (hB.tendsto.comp hφ) hb) (hu.congr' he)
  rw [(div_eq_iff hb).mp e, map_mul, map_neg, Complex.conj_ofReal]
  ring

theorem cross_zero_id {Ψ : ℂ → ℂ} {x : ℝ} (hx : Avail Ψ x)
    (he : Ψ =ᶠ[𝓝[≠] (x : ℂ)] fun z => A z / B z)
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) : crossPhase A B x = 0 :=
  cross_zero (φ := id) hx (tendsto_id.mono_left nhdsWithin_le_nhds) he hA hB

private theorem cross_norm_im (A B : ℂ → ℂ) (x : ℝ) :
    ‖crossPhase A B x‖ = 2 * |(A x / B x).im| * ‖B x‖ ^ 2 := by
  let u := A x / B x
  have h : crossPhase A B x = (u - conj u) * (B x * conj (B x)) := by
    unfold crossPhase
    rw [Complex.conj_ofReal]
    by_cases hb : B x = 0
    · simp [hb]
    have e : A x = u * B x := (div_mul_cancel₀ _ hb).symm
    rw [e, map_mul]
    ring
  have hi : u - conj u = 2 * (u.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [h, hi, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, mul_one, ← sq]
  simp [u]

private theorem div_norm_sq (a b : ℂ) : ‖a / b‖ * ‖b‖ ^ 2 = ‖a * b‖ := by
  by_cases hb : b = 0
  · simp [hb]
  rw [sq, ← mul_assoc, ← norm_mul, div_mul_cancel₀ _ hb, norm_mul]

/-- The sine factor measures the departure of the quotient from the real axis. -/
theorem cross_sin (A B : ℂ → ℂ) (x : ℝ) :
    ‖crossPhase A B x‖ = 2 * ‖A x * B x‖ * |Real.sin (Complex.arg (A x / B x))| := by
  rw [cross_norm_im, ← Complex.norm_mul_sin_arg, abs_mul, abs_of_nonneg (norm_nonneg _),
    ← div_norm_sq (A x) (B x)]
  ring

/-- At a purely imaginary quotient the two products add in norm. -/
theorem cross_peak (A B : ℂ → ℂ) (x : ℝ) (h : (A x / B x).re = 0) :
    ‖crossPhase A B x‖ = 2 * ‖A x * B x‖ := by
  rw [cross_norm_im, Complex.abs_im_eq_norm.mpr h, mul_assoc, div_norm_sq]

#print axioms cross_analytic
#print axioms cross_upper
#print axioms cross_zero
#print axioms cross_zero_id
#print axioms cross_sin
#print axioms cross_peak

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
