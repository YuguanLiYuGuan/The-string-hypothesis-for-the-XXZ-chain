import XXZ.PhaseThreeResidueBasis
import XXZ.PhaseThreeKoszulKernel

/-! Lifting a residue basis, first for the leading forms. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap
variable {σ ι : Type} [Fintype ι]
local notation "A" => MvPolynomial σ ℂ

def combine (q : σ → A) (b : ι → A) : (ι → A) →ₗ[ℂ] (A) where
  toFun v := ∑ i, aeval q (v i) * b i
  map_add' u v := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' u v := by simp [Finset.smul_sum,smul_mul_assoc]

theorem combine_smul (q : σ → A) (b : ι → A) (i : σ) (v : ι → A) :
    combine q b ((X i : A) • v) = q i * combine q b v := by
  simp [combine,mul_assoc,Finset.mul_sum]

theorem combine_zero (q : σ → A) (b : ι → A) (h : LinearIndependent ℂ (modIdeal q ∘ b))
    (v : ι → A) (hv : combine q b v = 0) (i : ι) : constantCoeff (v i) = 0 := by
  have hq : (fun i => modIdeal q (q i)) = 0 := by
    funext j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have hc := congrArg (modIdeal q) hv
  change modIdeal q (∑ j, aeval q (v j) * b j) = modIdeal q 0 at hc
  simp only [map_sum,map_mul,comp_aeval_apply,hq,aeval_zero,map_zero,
    ← Algebra.smul_def] at hc
  exact Fintype.linearIndependent_iff.mp h (fun j => constantCoeff (v j)) hc i

variable [Fintype σ]

theorem combine_independent (q : σ → A) [Module.Finite (ring q) (A)]
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0)
    (b : ι → A) (h : LinearIndependent ℂ (modIdeal q ∘ b))
    (hb : ⊤ ≤ Submodule.span (ring q) (Set.range b)) :
    LinearIndependent (ring q) b := by
  have hi := independent q
  have hm (t : ι → ring q) :
      combine q b (fun i => hi.aevalEquiv.symm (t i)) = ∑ i, t i • b i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hi.algebraMap_aevalEquiv,AlgEquiv.apply_symm_apply]
    exact (Algebra.smul_def _ _).symm
  have hs : Function.Surjective (combine q b) := by
    intro p
    obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun (ring q)).mp
      (hb (show p ∈ ⊤ from trivial))
    exact ⟨_,(hm t).trans ht⟩
  have hΦ := Koszul.injective q hv (combine q b) hs (combine_smul q b) (combine_zero q b h)
  rw [Fintype.linearIndependent_iff]
  intro t ht i
  have he := congrFun (hΦ ((hm t).trans (ht.trans (map_zero _).symm))) i
  exact hi.aevalEquiv.symm.injective (he.trans (map_zero _).symm)

end XXZ.Step37.WeightedMap
