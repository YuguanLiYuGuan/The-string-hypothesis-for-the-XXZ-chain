import Mathlib
import XXZ.Equations
import XXZ.Projection
import XXZ.Staggered

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace XXZ

theorem finite_physicalEP (L M : ℕ) : {z : ℂ | IsPhysicalEP L M z}.Finite := by
  have h := finite_projection_of_no_real (anisotropyVar (L:=L) (M:=M))
    (physicalEquations L M) (fun r x hr hx =>
      no_real_physical_EP L M r ((physicalEP_iff_polynomial_solution L M r).mpr ⟨x,hr,hx⟩))
  exact h.subset (fun z hz => (physicalEP_iff_polynomial_solution L M z).mp hz)

/-- The radius may depend on both L and M. -/
theorem exists_radius_physicalEP (L M : ℕ) :
    ∃ R : ℝ, ∀ z : ℂ, IsPhysicalEP L M z → ‖z‖ < R := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp (finite_physicalEP L M).isBounded
  exact ⟨r,fun z hz => by simpa using hr hz⟩

def allHalfFillingEP (n : ℕ) : Finset ℂ := (finite_physicalEP (2*n) n).toFinset

@[simp] theorem mem_allHalfFillingEP (n : ℕ) (z : ℂ) :
    z ∈ allHalfFillingEP n ↔ IsPhysicalEP (2*n) n z := Set.Finite.mem_toFinset _

/-- Characterization using the actual finite EP sets, including the nonempty tail
    needed to normalize them as probability measures. -/
theorem halfFillingLimitLaw_iff (μ : ProbabilityMeasure ℂ) :
    IsHalfFillingLimitLaw μ ↔ (∀ᶠ n in atTop,(allHalfFillingEP n).Nonempty) ∧
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => (∑ z ∈ allHalfFillingEP n, f z) / ((allHalfFillingEP n).card : ℝ))
        atTop (𝓝 (∫ z, f z ∂(μ : Measure ℂ))) := by
  have he n : (allHalfFillingEP n : Set ℂ) = halfFillingEP n := by
    ext z
    exact mem_allHalfFillingEP _ _
  constructor
  · rintro ⟨A,hA,hn,hf⟩
    have h : A = allHalfFillingEP := funext fun n => Finset.coe_injective ((hA n).trans (he n).symm)
    subst A
    exact ⟨hn,hf⟩
  · rintro ⟨hn,hf⟩
    exact ⟨_,he,hn,hf⟩

theorem halfFilling_lowerLimit_neg_iff (d : ℂ) :
    -d ∈ lowerLimit halfFillingEP ↔ d ∈ lowerLimit halfFillingEP := by
  have dir (a : ℂ) (h : a ∈ lowerLimit halfFillingEP) : -a ∈ lowerLimit halfFillingEP := by
    intro ε hε
    filter_upwards [h ε hε] with n hn
    obtain ⟨z,hz,hd⟩ := hn
    exact ⟨-z,(isPhysicalEP_neg_iff _ _ _).mpr hz,by simpa using hd⟩
  exact ⟨fun h => by simpa using dir (-d) h,dir d⟩

theorem halfFillingLimitLaw_neg {μ : ProbabilityMeasure ℂ} (hμ : IsHalfFillingLimitLaw μ)
    (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, f (-z) ∂(μ : Measure ℂ)) = ∫ z, f z ∂(μ : Measure ℂ) := by
  obtain ⟨_,hf⟩ := (halfFillingLimitLaw_iff μ).mp hμ
  let g := f.compContinuous ⟨Neg.neg, continuous_neg⟩
  have he (n : ℕ) : (∑ z ∈ allHalfFillingEP n, g z) = ∑ z ∈ allHalfFillingEP n, f z := by
    apply Finset.sum_equiv (Equiv.neg ℂ)
    · intro z
      simpa only [mem_allHalfFillingEP, Equiv.neg_apply] using (isPhysicalEP_neg_iff (2*n) n z).symm
    · intro z _
      rfl
  have hg := hf g
  simp_rw [he] at hg
  exact tendsto_nhds_unique hg (hf f)

end XXZ
