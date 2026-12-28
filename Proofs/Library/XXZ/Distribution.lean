import Mathlib
import XXZ.Finite
import XXZ.Geometry
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter Set MeasureTheory
open scoped Topology

namespace XXZ

/-- Finite physical EPs are invariant under complex conjugation. -/
theorem openXXZ_conj {L M : ℕ} (d : ℂ) (v : Sector L M → ℂ) (s : Sector L M) :
    openXXZ (star d) (fun t => star (v t)) s = star (openXXZ d v s) := by
  classical
  unfold openXXZ
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases hop s j with
  | none => simp [bondContribution, mul_comm]
  | some t => simp [bondContribution, mul_comm]

theorem isPhysicalEP_conj_iff (L M : ℕ) (d : ℂ) :
    IsPhysicalEP L M (star d) ↔ IsPhysicalEP L M d := by
  have direction (a : ℂ) : IsPhysicalEP L M a → IsPhysicalEP L M (star a) := by
    rintro ⟨e,v,w,hv,he,hw⟩
    refine ⟨star e,(fun s => star (v s)),(fun s => star (w s)),?_,?_,?_⟩
    · intro h
      apply hv
      funext s
      simpa using congrArg star (congrFun h s)
    · funext s
      rw [openXXZ_conj,he]
      simp [Pi.smul_apply, mul_comm]
    · funext s
      rw [openXXZ_conj,hw]
      simp [Pi.smul_apply, mul_comm]
  exact ⟨fun h => by simpa using direction (star d) h, direction d⟩

/-- n is the number of down spins; the open chain has 2n sites. -/
def halfFillingEP (n : ℕ) : Set ℂ := {d | IsPhysicalEP (2*n) n d}

theorem halfFilling_lowerLimit_conj_iff (d : ℂ) :
    star d ∈ lowerLimit halfFillingEP ↔ d ∈ lowerLimit halfFillingEP := by
  have direction (a : ℂ) (h : a ∈ lowerLimit halfFillingEP) :
      star a ∈ lowerLimit halfFillingEP := by
    intro ε hε
    filter_upwards [h ε hε] with n hn
    obtain ⟨z,hz,hd⟩ := hn
    exact ⟨star z,(isPhysicalEP_conj_iff _ _ _).mpr hz, by simpa using hd⟩
  exact ⟨fun h => by simpa using direction (star d) h, direction d⟩

/-- Weak convergence for *all distinct physical EP parameters*. The finite sets
    must equal the Jordan-chain locus, at each size, and eventually be nonempty. -/
def IsHalfFillingLimitLaw (μ : ProbabilityMeasure ℂ) : Prop :=
  ∃ A : ℕ → Finset ℂ, (∀ n, (A n : Set ℂ) = halfFillingEP n) ∧
    (∀ᶠ n in atTop, (A n).Nonempty) ∧
    ∀ f : BoundedContinuousFunction ℂ ℝ, Tendsto (fun n => (∑ z ∈ A n, f z) / ((A n).card : ℝ))
      atTop (𝓝 (∫ z, f z ∂(μ : Measure ℂ)))

theorem halfFillingLimitLaw_unique {μ ν : ProbabilityMeasure ℂ}
    (hμ : IsHalfFillingLimitLaw μ) (hν : IsHalfFillingLimitLaw ν) : μ = ν := by
  obtain ⟨A,hA,_,hm⟩ := hμ
  obtain ⟨B,hB,_,hn⟩ := hν
  have e : A = B := funext fun n => Finset.coe_injective ((hA n).trans (hB n).symm)
  subst B
  apply Subtype.ext
  change (μ : Measure ℂ) = (ν : Measure ℂ)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun f => tendsto_nhds_unique (hm f) (hn f)

theorem halfFillingLimitLaw_conj {μ : ProbabilityMeasure ℂ} (hμ : IsHalfFillingLimitLaw μ)
    (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, f (star z) ∂(μ : Measure ℂ)) = ∫ z, f z ∂(μ : Measure ℂ) := by
  obtain ⟨A,hA,_,hm⟩ := hμ
  let g := f.compContinuous ⟨star, continuous_star⟩
  have he (n : ℕ) : (∑ z ∈ A n, g z) = ∑ z ∈ A n, f z := by
    apply Finset.sum_equiv (Complex.conjAe.toRingEquiv.toEquiv)
    · intro z
      change z ∈ (A n : Set ℂ) ↔ star z ∈ (A n : Set ℂ)
      rw [hA n]
      exact (isPhysicalEP_conj_iff _ _ _).symm
    · intro z _
      rfl
  have hg := hm g
  simp_rw [he] at hg
  exact tendsto_nhds_unique hg (hm f)

end XXZ
