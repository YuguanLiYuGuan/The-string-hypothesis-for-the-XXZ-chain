import Bridge.SixFixed
import Bridge.SixIntervals

/-!
Theorem 6.1, first part, on the line and on the circle of centres (`strong_line`, `strong_circle`), from statements for single
compact intervals which avoid 0 and, on the circle, π.  The second part and Theorem 6.2 are in `SixRates`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Lim

variable {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)} {r : ℕ} {h : ℕ → ℝ}

section Line
variable {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)} {Pos : ∀ L, Ω L → ι → ℝ → Prop} [Countable ι]

/-- Theorem 6.1, first part, for centres on ℝ (Δ ≤ 1). -/
theorem strong_line (e : Ends) (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP volume len hgt ρ)) (hD : Dn volume len ρ)
    (hh : Tendsto h atTop atTop)
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR e \ {0} → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece volume len hgt ρ T (Ioo x₁ x₂) (r * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len ℝ (n L ω), Strong P r volume len hgt ρ (halfR e) w Pos h S :=
  strong_of_pieces hr hw hD (halfR_null e) (exhausts_line e hD) hh fun _ ⟨x₁, x₂, h1, h2, h3⟩ => h3 ▸ hP x₁ x₂ h1 h2

end Line

section Circle
variable {ρ : ι → Circ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (Circ × Z)} {Pos : ∀ L, Ω L → ι → Circ → Prop}

/-- Theorem 6.1, first part, for centres on ℝ/2πℤ (Δ > 1). -/
theorem strong_circle [Countable ι] (e : Ends) (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP volume len hgt ρ))
    (hD : Dn volume len ρ) (hh : Tendsto h atTop atTop)
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) → (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e →
      ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∃ S,
        OnPiece volume len hgt ρ T ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (r * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len Circ (n L ω), Strong P r volume len hgt ρ (halfC e) w Pos h S :=
  strong_of_pieces hr hw hD (halfC_null e) (exhausts_circle e hD) hh
    fun _ ⟨x₁, x₂, h1, h2, h3, h4⟩ => h4 ▸ hP x₁ x₂ h1 h2 h3

end Circle

#print axioms strong_line
#print axioms strong_circle
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
