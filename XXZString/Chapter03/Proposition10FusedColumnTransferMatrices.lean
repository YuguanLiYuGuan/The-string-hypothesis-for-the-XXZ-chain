import XXZProofs.ColumnNotation
import Batteries.Tactic.Alias

/-!
# Proposition 3.10. Fused column transfer matrices

For either configuration, the fused column transfer matrices preserve the dominant eigenline
of W for all auxiliary dimensions D ≥ 1 and spectral parameters v. Removing the explicit site
factors gives functions entire in v and analytic in the displacements on a common
neighbourhood of zero. Their unreduced eigenvalues obey the T-system and a three-term
recurrence. For the hyperbolic sine weight the Laurent powers of exp(v/2) range from −2M′ to
2M′, with extreme coefficients independent of the displacements.

Paper: thermal/05_column.tex:191-266 (prop:columnfusion).
Equation labels: eq:columnnormal, eq:red, eq:plucker, eq:threeterm, eq:vac.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.FusedColumnTransferMatrices

/-- For any number of temperature pairs and physical weights with ϕ(η) ≠ 0, one neighbourhood of
zero suffices for the fusion identities and joint analyticity of all reduced eigenvalues. -/
alias fusion_for_temperature_pairs := XXZ.Source.Gibbs.TBA.Bridge.Steps.fusion_thermal_joint

/-- For the linear weight, a test pair of dimension m+1 with m ≥ 1 and Re u ≠ 0 gives the fusion
identities and joint analyticity on the specified eigenline. -/
alias fusion_with_linear_weight := XXZ.Source.Gibbs.TBA.Bridge.Steps.fusion_extra_line_joint

/-- For the sine weight take t > 0, m ≥ 1 and sin(Re u/2) ≠ 0. The specified test eigenline yields
reduced functions analytic on a common neighbourhood for all D. -/
alias fusion_with_sine_weight := XXZ.Source.Gibbs.TBA.Bridge.Steps.fusion_extra_circle_joint

/-- At an admissible complex centre u with Re u ≠ 0 the test eigenline exists. For every D ≥ 1 the
fused eigenvalue has period 2πi and a Laurent expansion with fixed extreme coefficients,
including at irrational t/π. -/
alias fusion_with_hyperbolic_sine_weight := XXZ.Source.Gibbs.TBA.Bridge.Steps.column_sinh_test

/-- For fixed i ≤ j ≤ k, the Plücker relations at the two endpoints ℓ and ℓ+1 propagate together.
Only adjacent entries between j and ℓ need to be units. -/
alias plucker_for_consecutive_endpoints := XXZ.Source.Gibbs.Distinct.ThreeTerm.consecutive

/-- For d i j = dᵢⱼ the four-index Plücker identity follows by induction.
Adjacent entries must be units only between j and ℓ. The proof works over a
commutative ring and does not require a two-dimensional vector representation. -/
theorem plucker_from_three_term_recurrence :
    ∀ {R : Type} [CommRing R] {d : ℤ → ℤ → R} {i j k ℓ : ℤ},
    XXZ.Source.Column.ThreeTerm d → i ≤ j → j ≤ k → k ≤ ℓ →
    (∀ p, j ≤ p → p < ℓ → IsUnit (d p (p + 1))) →
    d i k * d j ℓ = d i ℓ * d j k + d k ℓ * d i j :=
  @XXZ.Source.Gibbs.Distinct.ThreeTerm.plucker

/-! The pair at site i has auxiliary dimension m i + 1 and centre ζ i.
The displacement vector is lam. Write 𝔱 D lam v for the eigenvalue at v.
The implementation uses k, c, T, y for m, ζ, 𝔱, v, respectively.
The shift index j in (3.27) was called v in the proof. -/

open XXZ.Source.Column (Weights Frame ColFusion)

/-- Equation (3.27). Use the four indices (0,j,D,D+j) at v+(D+j)η. -/
theorem fused_column_t_system :
    ∀ {W : Weights} {z : ℝ} {ι J : Type} [Fintype ι] [DecidableEq J]
      {m : ι → ℕ} {ζ : ι → ℂ} {U : Set (ι → ℂ)} {B : (ι → ℂ) → Frame J}
      {𝔱 reduced : ℕ → (ι → ℂ) → ℂ → ℂ} {tr : (ι → ℂ) → ℂ → ℂ} {Λ : (ι → ℂ) → ℂ},
    ColFusion W z m ζ U B 𝔱 reduced tr Λ →
    ∀ lam ∈ U, ∀ D j : ℕ, 1 ≤ j → j < D → ∀ v : ℂ,
      𝔱 D lam (v + j * W.η) * 𝔱 D lam (v - j * W.η) =
      𝔱 (D + j) lam v * 𝔱 (D - j) lam v +
      𝔱 j lam (v + D * W.η) * 𝔱 j lam (v - D * W.η) :=
  @XXZ.Source.Gibbs.TBA.Bridge.Steps.ColFusion.plucker

/-- Equation (3.28). Use (0,1,2,D+1) to reverse the shifts. This includes D = 1. -/
theorem fused_column_three_term_recurrence :
    ∀ {W : Weights} {z : ℝ} {ι J : Type} [Fintype ι] [DecidableEq J]
      {m : ι → ℕ} {ζ : ι → ℂ} {U : Set (ι → ℂ)} {B : (ι → ℂ) → Frame J}
      {𝔱 reduced : ℕ → (ι → ℂ) → ℂ → ℂ} {tr : (ι → ℂ) → ℂ → ℂ} {Λ : (ι → ℂ) → ℂ},
    ColFusion W z m ζ U B 𝔱 reduced tr Λ →
    ∀ lam ∈ U, ∀ D : ℕ, 1 ≤ D → ∀ v : ℂ,
      𝔱 D lam (v - W.η) * 𝔱 2 lam (v + ((D : ℂ) - 1) * W.η) =
      𝔱 (D + 1) lam v * 𝔱 1 lam (v + ((D : ℂ) - 2) * W.η) +
      𝔱 (D - 1) lam (v - 2 * W.η) * 𝔱 1 lam (v + D * W.η) :=
  @XXZ.Source.Gibbs.TBA.Bridge.Steps.ColFusion.three

end XXZ.StringHypothesis.Chapter03.FusedColumnTransferMatrices
end
