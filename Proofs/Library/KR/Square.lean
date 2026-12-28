/-
XXZ application of the Krein–Rutman theorem. See KR/README.md for the original proofs.
-/
module

public import KR.Compact

@[expose] public section

open Filter Set Topology

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {C : ProperCone ℝ E} {T : E →L[ℝ] E}

/-- When the square of a cone-preserving operator is compact, the quasi-compact
Krein–Rutman theorem applies to the operator itself with `n = 2` and `K = T ^ 2`.
Both the eigenvector and the eigenfunctional correspond to the positive radius of `T`. -/
theorem exists_eigenvector_dual_of_compact_sq
    (hC : (C : ConvexCone ℝ E).Salient)
    (hCE : Dense (Submodule.span ℝ (C : Set E) : Set E))
    (hT₂ : IsCompactOperator (T ^ 2 : E →L[ℝ] E)) (hT : MapsTo T C C) (hr : 0 < gelfandRadius T) :
    (∃ x ∈ C, Module.End.HasEigenvector (T : Module.End ℝ E) (gelfandRadius T) x) ∧
    (∃ ℓ : StrongDual ℝ E, ℓ ≠ 0 ∧ (∀ x ∈ C, 0 ≤ ℓ x) ∧ ℓ.comp T = gelfandRadius T • ℓ) ∧
    (gelfandRadius T ∈ spectrum ℝ T ∧ ∀ᶠ z in 𝓝[≠] gelfandRadius T, z ∉ spectrum ℝ T) ∧
    spectralRadius ℝ T = ENNReal.ofReal (gelfandRadius T) := by
  have hgap : gelfandRadius (T ^ 2 - T ^ 2) < gelfandRadius T ^ 2 := by
    rw [sub_self, gelfandRadius_zero]
    exact pow_pos hr 2
  exact ⟨exists_mem_hasEigenvector_gelfandRadius_of_gelfandRadius_pow_sub_lt
      hC hCE hT₂ two_ne_zero hgap hT,
    exists_dual_comp_eq_gelfandRadius_smul_of_gelfandRadius_pow_sub_lt
      hC hCE hT₂ two_ne_zero hgap hT,
    gelfandRadius_mem_spectrum_of_gelfandRadius_pow_sub_lt
      hC hCE hT₂ two_ne_zero hgap hT,
    spectralRadius_eq_gelfandRadius_of_gelfandRadius_pow_sub_lt
      hC hCE hT₂ two_ne_zero hgap hT⟩

end ProperCone
