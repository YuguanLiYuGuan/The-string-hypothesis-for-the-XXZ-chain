import AFCSpectrum
import AFCColumn

/-! Proposition 3.9 (iii). The characteristic polynomial of the actual column W. -/

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC
open Steps Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open AxisPair StringsIX.QtmClose.Expansion

/-- Obtain multiplicity and strict dominance for every parameter in the neighbourhood
where the bounds on traces hold. -/
theorem dominant {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J] [DecidableEq J]
    {M : E → Matrix J J ℂ} {Λ : E → ℂ} {U : Set E} {γ : ℝ} {L₀ : ℕ} {g : ℕ → E → ℂ}
    (H : LogTrace M Λ U γ L₀ g) {l : E} (hl : l ∈ U) :
    (M l).charpoly.rootMultiplicity (Λ l) = 1 ∧
      ∀ x : ℂ, (M l).charpoly.IsRoot x → x ≠ Λ l → ‖x‖ < ‖Λ l‖ := by
  apply spectrum_of_trace _ _ (H.line.2 l hl)
  have h : Tendsto (fun L : ℕ => 1/2 * Real.exp (-(γ * L))) atTop (𝓝 0) := by
    have h₁ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop H.rate)).const_mul (1/2)
    rw [mul_zero] at h₁
    exact h₁
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop L₀] with L hL
  simpa only [neg_mul] using H.gap L hL l hl

/-- Configuration I, including the empty list of pairs. -/
theorem thermal_spectrum {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
    (z : ℝ) (n : ℕ) :
    let B := colM W (fun _ : Fin n => 1) z (fun _ => 0) 0
    let r : ℂ := 2 * Real.cosh (z/2)
    B.charpoly.rootMultiplicity r = 1 ∧
      ∀ x : ℂ, B.charpoly.IsRoot x → x ≠ r → ‖x‖ < ‖r‖ := by
  obtain ⟨⟨h0, -⟩, ⟨U, γ, L₀, g, H⟩, -⟩ := lead_thermal hW hw z n
  have h := dominant H H.zero
  have he : (fun i : Fin n => 2 * W.s W.η * (0 : Variables n) i) = 0 := by funext i; simp
  rw [h0, he] at h
  exact h

/-- Configuration II. The premise is proved in all three regimes by lead_isotropic,
lead_easyAxis and lead_sinh. -/
theorem test_spectrum {W : Q.Weights} {z : ℝ} {u : ℂ} {n m : ℕ}
    {A : PairLine W n m z u} (hA : Leading A) :
    let B := colM W (Extra.size n m) z (Extra.center n u) 0
    let r : ℂ := 2 * Real.cosh (z/2)
    B.charpoly.rootMultiplicity r = 1 ∧
      ∀ x : ℂ, B.charpoly.IsRoot x → x ≠ r → ‖x‖ < ‖r‖ := by
  obtain ⟨U, γ, L₀, g, H⟩ := hA.gap
  have h := dominant H H.zero
  rw [hA.zero] at h
  exact h

#print axioms dominant
#print axioms thermal_spectrum
#print axioms test_spectrum
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
