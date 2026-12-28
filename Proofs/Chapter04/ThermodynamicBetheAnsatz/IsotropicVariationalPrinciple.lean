import AnnalsGibbs.ClaudeTBAMainB

/-!
Statement file for Proposition 4.3 (thermal/06_hyperbolic.tex:114-122) and for the field z ≤ 0 with prescribed density
(thermal/01_statement.tex:124-127, 147-153), Δ ≥ 1.  The kernels and the equations are those of `ClaudeTBAMainA`, the
competitors and the functionals S, e, ν, P those of `ClaudeTBAMainB`.

l z b and T z b denote the solutions of (4.2)-(4.4) for the field z and the parameter b.  By Lemma 4.1 they exist and are
unique.  P is the function (4.8).  Its equality with the pressure p of the chain (Section 4.2) is not used.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main

section Reduction
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant]
  {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} {l T : ℝ → ℝ → ℕ → X → ℝ}
  (h : VariationalStatement volume s a g l T) (hF : FieldStatement volume s a g l T)
include h hF

/-- Proposition 4.3 from the library's statements. -/
theorem variational_of {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    Competes s (hole (l z b) (T z b)) (T z b) ∧
    (∀ H' T', Competes s H' T' →
      (Summable fun j : ℕ => ∫ x, T' (j+1) x * H2 ((T' (j+1) x - H' (j+1) x) / T' (j+1) x)) ∧
      entropyS H' T' - b * energyE a g H' T' + z * (densityN H' T' - 1 / 2) ≤ pressureP s a g b (l z b) ∧
      (entropyS H' T' - b * energyE a g H' T' + z * (densityN H' T' - 1 / 2) = pressureP s a g b (l z b) ↔
        ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j)) ∧
    HasDerivAt (fun b => pressureP s a g b (l z b)) (-energyE a g (hole (l z b) (T z b)) (T z b)) b ∧
    HasDerivAt (fun z => pressureP s a g b (l z b)) (densityN (hole (l z b) (T z b)) (T z b) - 1 / 2) z := by
  simp only [pressureP_eq, entropyS_eq, H2_eq]
  exact ⟨competes_iff.2 (h.admissible z b), fun H' T' hc => ⟨(h.finite H' T' (competes_iff.1 hc)).2,
    h.le z hz b H' T' (competes_iff.1 hc), h.eq_iff z hz b H' T' (competes_iff.1 hc)⟩,
    h.deriv_b z b, hF.deriv_z z hz b⟩

/-- The field with prescribed density, from the library's statements. -/
theorem field_of (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1 / 2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP s a g b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP s a g b (l z b)) (ν - 1 / 2) z →
      HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T z b (j+1) x - hole (l z b) (T z b) (j+1) x)) ν ∧
      HasDerivAt (fun b => pressureP s a g b (l z b)) (-energyE a g (hole (l z b) (T z b)) (T z b)) b ∧
      pressureP s a g b (l z b) = entropyS (hole (l z b) (T z b)) (T z b) -
        b * energyE a g (hole (l z b) (T z b)) (T z b) + z * (ν - 1 / 2) := by
  simp only [pressureP_eq, entropyS_eq]
  refine ⟨hF.field b ν h0 h1, fun z hz hd => ?_⟩
  obtain ⟨c, -, -, h3⟩ := (mass_of h (competes_iff.2 (h.admissible z b))).2.2.2
  have h4 : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (hF.deriv_z z hz b).unique hd
    linarith
  have h5 := hF.pressure z hz b
  rw [h4] at h5
  exact ⟨by rw [← h4]; exact h3.summable.hasSum, h.deriv_b z b, h5⟩

end Reduction

/-- **Proposition 4.3** (prop:varaxis, thermal/06_hyperbolic.tex:114-122) at Δ = 1.  Let z ≤ 0 and b be real.  The
equilibrium densities are competitors.  For every competitor H', T' with ρ' = T' - H' the entropy
S' = Σ_j ∫T'_jH₂(ρ'_j/T'_j) is a convergent series and (4.9) S' - b e' + z(ν' - 1/2) ≤ P holds, with equality if and
only if H', T' are the equilibrium densities.  At equilibrium e = -P_b and ν - 1/2 = P_z. -/
theorem prop_4_3_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    Competes sLin (hole (l z b) (T z b)) (T z b) ∧
    (∀ H' T', Competes sLin H' T' →
      (Summable fun j : ℕ => ∫ x, T' (j+1) x * H2 ((T' (j+1) x - H' (j+1) x) / T' (j+1) x)) ∧
      entropyS H' T' - b * energyE aLin 1 H' T' + z * (densityN H' T' - 1 / 2) ≤ pressureP sLin aLin 1 b (l z b) ∧
      (entropyS H' T' - b * energyE aLin 1 H' T' + z * (densityN H' T' - 1 / 2) = pressureP sLin aLin 1 b (l z b) ↔
        ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j)) ∧
    HasDerivAt (fun b => pressureP sLin aLin 1 b (l z b)) (-energyE aLin 1 (hole (l z b) (T z b)) (T z b)) b ∧
    HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (densityN (hole (l z b) (T z b)) (T z b) - 1 / 2) z :=
  variational_of (variational_line hl hT) (field_line hl hT) hz b

/-- **Proposition 4.3** (prop:varaxis, thermal/06_hyperbolic.tex:114-122) for Δ > 1, t = arcosh Δ and g = sinh t; the
assertions are those of `prop_4_3_isotropic`. -/
theorem prop_4_3_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ)
    {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b)) {z : ℝ} (hz : z ≤ 0) (b : ℝ) :
    Competes (sCir t) (hole (l z b) (T z b)) (T z b) ∧
    (∀ H' T', Competes (sCir t) H' T' →
      (Summable fun j : ℕ => ∫ x, T' (j+1) x * H2 ((T' (j+1) x - H' (j+1) x) / T' (j+1) x)) ∧
      entropyS H' T' - b * energyE (aCir t) (Real.sinh t) H' T' + z * (densityN H' T' - 1 / 2) ≤
        pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) ∧
      (entropyS H' T' - b * energyE (aCir t) (Real.sinh t) H' T' + z * (densityN H' T' - 1 / 2) =
          pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) ↔
        ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j)) ∧
    HasDerivAt (fun b => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b))
      (-energyE (aCir t) (Real.sinh t) (hole (l z b) (T z b)) (T z b)) b ∧
    HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b))
      (densityN (hole (l z b) (T z b)) (T z b) - 1 / 2) z :=
  variational_of (variational_circle hΔ ht hl hT) (field_circle hΔ ht hl hT) hz b

/-- The field with prescribed density (Theorem A, thermal/01_statement.tex:124-127, and (1.7), 147-153) at Δ = 1, for the
function P of (4.8) in place of the pressure p.  For every real b and 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with
P_z(b,z) = ν - 1/2.  The equilibrium densities at this field satisfy Σ_j j∫ρ_j = ν, e = -P_b and
P = S - be + z(ν - 1/2), where S = Σ_j ∫T_jH₂(ρ_j/T_j) and e = 4π Σ_j ∫a_jρ_j. -/
theorem field_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1 / 2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z →
      HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T z b (j+1) x - hole (l z b) (T z b) (j+1) x)) ν ∧
      HasDerivAt (fun b => pressureP sLin aLin 1 b (l z b)) (-energyE aLin 1 (hole (l z b) (T z b)) (T z b)) b ∧
      pressureP sLin aLin 1 b (l z b) = entropyS (hole (l z b) (T z b)) (T z b) -
        b * energyE aLin 1 (hole (l z b) (T z b)) (T z b) + z * (ν - 1 / 2) :=
  field_of (variational_line hl hT) (field_line hl hT) b h0 h1

/-- The field with prescribed density (Theorem A, thermal/01_statement.tex:124-127, and (1.7), 147-153) for Δ > 1,
t = arcosh Δ and g = sinh t; the assertions are those of `field_isotropic`, with e = 4πg Σ_j ∫a_jρ_j. -/
theorem field_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b)) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1 / 2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (ν - 1 / 2) z →
      HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T z b (j+1) x - hole (l z b) (T z b) (j+1) x)) ν ∧
      HasDerivAt (fun b => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b))
        (-energyE (aCir t) (Real.sinh t) (hole (l z b) (T z b)) (T z b)) b ∧
      pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) = entropyS (hole (l z b) (T z b)) (T z b) -
        b * energyE (aCir t) (Real.sinh t) (hole (l z b) (T z b)) (T z b) + z * (ν - 1 / 2) :=
  field_of (variational_circle hΔ ht hl hT) (field_circle hΔ ht hl hT) b h0 h1

#print axioms prop_4_3_isotropic
#print axioms prop_4_3_easyAxis
#print axioms field_isotropic
#print axioms field_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
