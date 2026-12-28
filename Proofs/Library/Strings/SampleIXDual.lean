import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Choose nodes once for a whole space of target linear forms. The
functionals at the permitted nodes need not separate the entire vector
space. For example the space may contain functions supported far away
from the parameter under consideration. -/
noncomputable section
namespace XXZ.StringsIX.SampleIX
open Set Module
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 270000

variable {𝕜 V X : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    {L : X → Dual 𝕜 V} {K : Dual 𝕜 V} {S : Set X}

/-- A condition on the common kernel of the observations, with no
restriction on the cardinality of the set of admissible points. -/
theorem span_of_vanishes (h : ∀ v, (∀ x ∈ S, L x v = 0) → K v = 0) :
    K ∈ Submodule.span 𝕜 (L '' S) := by
  rw [Set.image_eq_range]
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro v hv
  apply h
  intro x hx
  exact (Submodule.mem_iInf _).mp hv (⟨x,hx⟩ : S)

/-- Select one original node for each member of a basis for the span
of all the observations. The empty family is allowed. -/
theorem basis_nodes (L : X → Dual 𝕜 V) (S : Set X) :
    ∃ s : Finset X, (↑s : Set X) ⊆ S ∧ s.card ≤ finrank 𝕜 V ∧
      Submodule.span 𝕜 (L '' (s : Set X)) = Submodule.span 𝕜 (L '' S) := by
  classical
  obtain ⟨t,ht,hc,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn 𝕜 (L '' S)
  obtain ⟨s,hs,hi,hl⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn S t
    (show SurjOn L S (t : Set (Dual 𝕜 V)) from ht)
  refine ⟨s,hs,?_,?_⟩
  · rw [← Finset.card_image_of_injOn hi,hl,hc]
    simpa only [Subspace.dual_finrank_eq] using (Submodule.span 𝕜 (L '' S)).finrank_le
  rwa [← Finset.coe_image,hl]

/-- Common sampling for all linear forms annihilating the same common
kernel. No linear independence of functions restricted to S is needed. -/
theorem sample_forms (L : X → Dual 𝕜 V) (S : Set X) :
    ∃ s : Finset X, (∀ x ∈ s, x ∈ S) ∧ s.card ≤ finrank 𝕜 V ∧
      ∀ K : Dual 𝕜 V, (∀ v, (∀ x ∈ S, L x v = 0) → K v = 0) →
        ∃ c : X → 𝕜, ∀ v, K v = ∑ x ∈ s, c x * L x v := by
  obtain ⟨s,hs,hc,he⟩ := basis_nodes L S
  refine ⟨s,fun _ hx => hs hx,hc,?_⟩
  intro K hK
  have h := span_of_vanishes hK
  rw [← he] at h
  obtain ⟨c,hc'⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' 𝕜).mp h
  refine ⟨c,fun v => ?_⟩
  rw [← hc',LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]

/-- Several observations of one function, or several targets for each
sample, can share both the nodes and the choice of coefficient arrays. -/
theorem sample_family {ι : Type*} (L : X → Dual 𝕜 V) (S : Set X)
    (K : ι → Dual 𝕜 V)
    (h : ∀ i v, (∀ x ∈ S, L x v = 0) → K i v = 0) :
    ∃ (s : Finset X) (c : ι → X → 𝕜), (∀ x ∈ s, x ∈ S) ∧ s.card ≤ finrank 𝕜 V ∧
      ∀ i v, K i v = ∑ x ∈ s, c i x * L x v := by
  obtain ⟨s,hs,hc,hK⟩ := sample_forms L S
  choose c he using fun i => hK (K i) (h i)
  exact ⟨s,c,hs,hc,he⟩

#print axioms XXZ.StringsIX.SampleIX.span_of_vanishes
#print axioms XXZ.StringsIX.SampleIX.basis_nodes
#print axioms XXZ.StringsIX.SampleIX.sample_forms
#print axioms XXZ.StringsIX.SampleIX.sample_family
end XXZ.StringsIX.SampleIX
end
