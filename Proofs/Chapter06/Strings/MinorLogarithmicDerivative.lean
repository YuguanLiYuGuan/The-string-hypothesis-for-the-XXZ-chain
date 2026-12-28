import StringsIX.RatDifferentPlucker

/-!
# The logarithmic derivative in the proof of Lemma 6.5

Use the Plücker identity and its derivative before division. The quotient
formula applies at every point where the minor in the denominator is nonzero.
-/

open Complex Filter
open scoped Topology
open XXZ.AnnalsGibbs.Distinct

namespace XXZ.StringHypothesis.Minors

/-- Divide both minors by W and factor out N = exp(b f₋). Both coefficient
derivatives include the derivative of W, even if one coefficient vanishes. -/
theorem logarithmic_derivative_of_minor
    {W Wb A Ab B Bb F Fb X N f g : ℂ}
    (hW : W ≠ 0) (hN : N ≠ 0)
    (h : W * F = A * (N * X) + B * N)
    (hb : Wb * F + W * Fb = (Ab + f * A) * (N * X) + (Bb + g * B) * N)
    (hF : F ≠ 0) :
    let cp := A / W
    let cm := B / W
    let dcp := (Ab * W - A * Wb) / W ^ 2
    let dcm := (Bb * W - B * Wb) / W ^ 2
    cp * X + cm ≠ 0 ∧
    Fb / F = ((dcp + f * cp) * X + dcm + g * cm) / (cp * X + cm) := by
  dsimp only
  have h0 : F = N * (A / W * X + B / W) := by
    rw [(scalar_split hW h hb).1]
    ring
  have h1 : Fb = N * (((Ab * W - A * Wb) / W ^ 2 + f * (A / W)) * X +
      (Bb * W - B * Wb) / W ^ 2 + g * (B / W)) := by
    rw [(scalar_split hW h hb).2]
    field_simp
    ring
  rw [h0] at hF
  refine ⟨right_ne_zero_of_mul hF, ?_⟩
  rw [h0, h1, mul_div_mul_left _ _ hN]

/-- The quotient identity on a punctured neighbourhood. The zeros of F_{0,d}
are allowed to accumulate at zero. The letters cp, cm denote c_d⁺, c_d⁻. -/
theorem impurity_logarithmic_derivative {η b : ℂ} {I : Impurity η}
    {f g : ℂ → ℂ} (h : I.Plucker f g b) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), I.F 0 d z ≠ 0 →
      let W := I.F (-1) 1 z
      let Wb := I.Fb (-1) 1 z
      let cp := I.F (-1) d z / W
      let cm := I.F 1 d z / W
      let dcp := (I.Fb (-1) d z * W - I.F (-1) d z * Wb) / W ^ 2
      let dcm := (I.Fb 1 d z * W - I.F 1 d z * Wb) / W ^ 2
      let X := exponential f g b z
      cp * X + cm ≠ 0 ∧
      I.Fb 0 d z / I.F 0 d z =
        ((dcp + f z * cp) * X + dcm + g z * cm) / (cp * X + cm) := by
  filter_upwards [h.at_b d hd, h.derivative d hd,
    I.nonzero (show (-1:ℤ) < 1 by decide) (by decide) (by decide)] with z hv ht hw
  rw [exponential_mul f g] at hv ht
  exact logarithmic_derivative_of_minor hw (exp_ne_zero _) hv ht

end XXZ.StringHypothesis.Minors
