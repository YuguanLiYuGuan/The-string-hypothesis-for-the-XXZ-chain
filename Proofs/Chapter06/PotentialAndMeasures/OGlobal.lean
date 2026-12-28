import AFYOpen

/-! Weak convergence in probability on the line, circle, or their physical
positive halves. The circle uses the quotient, including the seam.
Mathlib v4.36.0 (Apache 2.0), MeasureTheory/Measure/FiniteMeasure. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Topology XXZ.StringsIX.GridIX
open scoped Topology Real
set_option autoImplicit false
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {R : Regime} {e : Bdry}

def WeakCentres (R : Regime) (e : Bdry) (P : ∀ n, Measure (Ω n))
    (μ : Sigma Ω → FiniteMeasure ℝ) (ν : FiniteMeasure ℝ) : Prop :=
  match e with
  | .periodic _ =>
    if R.p.re = 0 then Tendsto μ (Raw.likely P) (𝓝 ν)
    else
      let q := fun x : ℝ => (x : AddCircle (2 * π))
      Tendsto (fun p => (μ p).map q) (Raw.likely P) (𝓝 (ν.map q))
  | .opened _ _ _ =>
    if R.p.re = 0 then
      Tendsto (fun p => onCentres (isOpen_Ioi (a := (0:ℝ))) (μ p)) (Raw.likely P)
        (𝓝 (onCentres isOpen_Ioi ν))
    else
      Tendsto (fun p => onCentres (isOpen_Ioo (a := (0:ℝ)) (b := π)) (μ p)) (Raw.likely P)
        (𝓝 (onCentres isOpen_Ioo ν))

def centreDomains (R : Regime) : Prop :=
  (R.p.re = 0 ∧ R.Xo = Ioi 0) ∨ (R.p.re = 2 * π ∧ R.Xo = Ioo 0 π)

theorem centreDomains_rational : centreDomains rational := Or.inl ⟨rfl, rfl⟩

theorem centreDomains_hyperbolic (α : ℝ) : centreDomains (hyperbolic α) :=
  Or.inl ⟨by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp, rfl⟩

theorem centreDomains_trigonometric (Δ : ℝ) : centreDomains (trigonometric Δ) :=
  Or.inr ⟨rfl, rfl⟩

theorem weakCentres_of_tests (hd : centreDomains R)
    {μ : Sigma Ω → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hμ : ∀ p, ∀ᵐ x ∂(μ p : Measure ℝ), x ∈ R.centres e)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ R.centres e)
    (ht : ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) →
      (∀ x, g (x + R.p.re) = g x) → Tendsto (fun p => ∫ x, g x ∂(μ p : Measure ℝ))
      (Raw.likely P) (𝓝 (∫ x, g x ∂(ν : Measure ℝ)))) :
    WeakCentres R e P μ ν := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hn : 2 * π ≠ 0 := by positivity
  cases e with
  | periodic φ =>
    rcases hd with ⟨hp, -⟩ | ⟨hp, -⟩
    · rw [WeakCentres, ite_eq_left hp, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      exact ht g g.continuous ⟨‖g‖, fun x => g.norm_coe_le_norm x⟩ (fun x => by rw [hp, add_zero])
    · rw [WeakCentres, ite_eq_right (show R.p.re ≠ 0 by rw [hp]; exact hn)]
      apply FiniteMeasure.tendsto_of_forall_integral_tendsto
      intro g
      let q := fun x : ℝ => (x : AddCircle (2 * π))
      have he (η : FiniteMeasure ℝ) : (∫ y, g y ∂(η.map q : Measure (AddCircle (2 * π)))) =
          ∫ x, g (q x) ∂(η : Measure ℝ) :=
        integral_map (AddCircle.continuous_mk' _).aemeasurable g.continuous.aestronglyMeasurable
      rw [he]
      refine (ht (fun x => g (q x)) (g.continuous.comp (AddCircle.continuous_mk' _))
        ⟨‖g‖, fun x => g.norm_coe_le_norm _⟩ ?_).congr fun p => (he _).symm
      intro x
      rw [hp]
      exact congrArg g (AddCircle.coe_add_period _ x)
  | opened gm gp rev =>
    simp only [Regime.centres] at hμ hν
    rcases hd with ⟨hp, hx⟩ | ⟨hp, hx⟩
    · rw [WeakCentres, ite_eq_left hp]
      let : MeasurableSpace (OnePoint ℝ) := borel _
      have : BorelSpace (OnePoint ℝ) := ⟨rfl⟩
      rw [hx] at hμ hν
      apply weak_onCentres isOpen_Ioi (fun x : ℝ => (x : OnePoint ℝ)) positive_line_embedding hμ hν
      intro f
      exact ht _ (f.continuous.comp OnePoint.continuous_coe)
        ⟨‖f‖, fun x => f.norm_coe_le_norm _⟩ (fun x => by rw [hp, add_zero])
    · rw [WeakCentres, ite_eq_right (show R.p.re ≠ 0 by rw [hp]; exact hn)]
      rw [hx] at hμ hν
      apply weak_onCentres isOpen_Ioo (fun x : ℝ => (x : AddCircle (2 * π))) positive_circle_embedding hμ hν
      intro f
      exact ht _ (f.continuous.comp (AddCircle.continuous_mk' _))
        ⟨‖f‖, fun x => f.norm_coe_le_norm _⟩ (fun x => by simp only [hp, AddCircle.coe_add_period])

#print axioms centreDomains_rational
#print axioms centreDomains_hyperbolic
#print axioms centreDomains_trigonometric
#print axioms weakCentres_of_tests
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
