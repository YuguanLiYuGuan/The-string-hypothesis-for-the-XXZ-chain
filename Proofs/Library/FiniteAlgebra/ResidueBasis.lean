import XXZ.FcFiltered
import XXZ.FcLift
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A homogeneous basis for the quotient by the leading forms. -/
noncomputable section
open MvPolynomial Finsupp Submodule
namespace XXZ.Step37.WeightedMap
variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

abbrev modIdeal (q : σ → A) :=
  Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range q))

set_option maxHeartbeats 650000 in
theorem residue_basis (q : σ → A) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → A),
      (∀ i, ∃ k, IsWeightedHomogeneous w (b i) k) ∧
      LinearIndependent ℂ (modIdeal q ∘ b) ∧
      span ℂ (Set.range (modIdeal q ∘ b)) = ⊤ := by
  classical
  obtain ⟨N,hN⟩ := cutoff w q hv
  let Z := {d : σ →₀ ℕ // weight w d ≤ N}
  have : Finite Z := box_finite w hw _
  let v (d : Z) : A := monomial d.val 1
  obtain ⟨ι,a,ha,hsp,hli⟩ := exists_linearIndependent' ℂ (modIdeal q ∘ v)
  have : Finite ι := Finite.of_injective _ ha
  refine ⟨ι,Fintype.ofFinite ι,v ∘ a,fun i => ⟨_,isWeightedHomogeneous_monomial _ _ _ rfl⟩,
    hli,hsp.trans ?_⟩
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  change modIdeal q p ∈ _
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d _
  by_cases h : weight w d ≤ N
  · have he : monomial d (p.coeff d) = p.coeff d • v ⟨d,h⟩ := by simp [v,smul_monomial]
    rw [he,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := modIdeal q ∘ v) (⟨d,h⟩ : Z)))
  · have he : modIdeal q (monomial d (p.coeff d)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hN _ (le_of_not_ge h) _ (isWeightedHomogeneous_monomial _ _ _ rfl))
    rw [he]
    exact zero_mem _

theorem residue_decompose (q : σ → A) {ι : Type} [Fintype ι] (b : ι → A)
    (hsp : span ℂ (Set.range (modIdeal q ∘ b)) = ⊤)
    (p : A) : ∃ (u : ι → ℂ) (a : σ → A),
      p = (∑ i, u i • b i) + ∑ i, a i * q i := by
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show modIdeal q p ∈ span ℂ (Set.range (modIdeal q ∘ b)) by rw [hsp];trivial)
  have hh : p - (∑ i, u i • b i) ∈ Ideal.span (Set.range q) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change modIdeal q _ = 0
    simp only [map_sub,map_sum,map_smul,sub_eq_zero]
    exact hu.symm
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hh
  exact ⟨u,a,by rw [ha,add_sub_cancel]⟩

end XXZ.Step37.WeightedMap
