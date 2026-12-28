import InsRank

noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Review
open Filter
open scoped Topology

/-- On a compact set the prefactor, decay rate and neighbourhood radius
can be chosen uniformly if the bounds hold locally with fixed constants. -/
theorem compact_uniform {X : Type} [TopologicalSpace X] (F : X → ℝ → ℝ → ℝ → Prop)
    (mono : ∀ (x : X) {K γ ε A c r : ℝ}, 1 ≤ K → 0 < c → 0 < r → K ≤ A →
      c ≤ γ → r ≤ ε → F x K γ ε → F x A c r)
    (loc : ∀ x, ∃ K γ ε : ℝ, 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧ ∀ᶠ y in 𝓝 x, F y K γ ε)
    {S : Set X} (hS : IsCompact S) :
    ∃ K γ ε : ℝ, 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧ ∀ x ∈ S, F x K γ ε := by
  refine hS.induction_on (p := fun T =>
    ∃ K γ ε : ℝ, 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧ ∀ x ∈ T, F x K γ ε) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, 1, le_rfl, zero_lt_one, zero_lt_one, fun _ hx => False.elim hx⟩
  · rintro T U hTU ⟨K, γ, ε, hK, hγ, hε, hU⟩
    exact ⟨K, γ, ε, hK, hγ, hε, fun x hx => hU x (hTU hx)⟩
  · rintro T U ⟨K, γ, ε, hK, hγ, hε, hT⟩ ⟨A, c, r, hA, hc, hr, hU⟩
    have h₁ := lt_min hγ hc
    have h₂ := lt_min hε hr
    refine ⟨max K A, min γ c, min ε r, hK.trans (le_max_left _ _), h₁, h₂, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact mono x hK h₁ h₂ (le_max_left _ _) (min_le_left _ _) (min_le_left _ _) (hT x hx)
    · exact mono x hA h₁ h₂ (le_max_right _ _) (min_le_right _ _) (min_le_right _ _) (hU x hx)
  · intro x _
    obtain ⟨K, γ, ε, hK, hγ, hε, h⟩ := loc x
    exact ⟨{y | F y K γ ε}, mem_nhdsWithin_of_mem_nhds h,
      K, γ, ε, hK, hγ, hε, fun _ hy => hy⟩

#print axioms compact_uniform
end XXZ.AnnalsGibbs.Original.Insertion.Review
end
