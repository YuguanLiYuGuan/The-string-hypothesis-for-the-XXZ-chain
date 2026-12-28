import StringsIX.SelectCompact

/-! §2, lines 237–243. Orthogonality on a spectral line and joint
compactness for the whole sector. No reality of the approximating
Baxter coefficients is assumed. -/
namespace XXZ.Annals55.RegularLimit
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Complex Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000

variable {L M : ℕ}

/-- A common scalar in the adjoint identity is allowed to depend on the
spectral evaluation. Only the values on the chosen spectral line matter. -/
theorem orthogonal {X I : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : X → E → E) (a : X → ℂ) (f : I → X → ℂ) (v : I → E)
    (hT : ∀ u x y, ⟪T u x,y⟫_ℂ = a u * ⟪x,T u y⟫_ℂ)
    (he : ∀ i u, T u (v i) = f i u • v i)
    (hn : ∀ i, ‖v i‖ = 1) (hf : Function.Injective f) :
    Orthonormal ℂ v := by
  refine ⟨hn,?_⟩
  intro i j hij
  obtain ⟨u,hu⟩ := Function.ne_iff.mp (hf.ne hij)
  have h₁ := hT u (v j) (v j)
  rw [he,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hn] at h₁
  simp at h₁
  have h₂ := hT u (v i) (v j)
  rw [he,he,inner_smul_left,inner_smul_right,← mul_assoc,← h₁] at h₂
  by_contra hne
  exact hu ((starRingEnd ℂ).injective (mul_right_cancel₀ hne h₂))

theorem compact (v : ℕ → Sector L M → EuclideanSpace ℂ (Sector L M))
    (c : ℕ → Coeff L M) (hv : ∀ n, Orthonormal ℂ (v n))
    (hc : ∀ n i, c n i ≠ 0) :
    ∃ (σ : ℕ → ℕ) (V : Frame L M) (q : Coeff L M), StrictMono σ ∧
      (∀ i, Tendsto (fun n => v (σ n) i) atTop (𝓝 (V i))) ∧
      ∀ i, Tendsto (fun n => normalize (c (σ n) i)) atTop (𝓝 (q i)) ∧ ‖q i‖ = 1 := by
  let z : ℕ → Coeff L M := fun n i => normalize (c n i)
  have hz (n i) : ‖z n i‖ = 1 := by
    change ‖(‖c n i‖:ℂ)⁻¹ • c n i‖ = 1
    rw [norm_smul,norm_inv,norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hc n i))]
  have h₁ (n) : v n ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => ((hv n).1 i).le
  have h₂ (n) : z n ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hz n i).le
  obtain ⟨w,_,σ,hσ,hw⟩ := ((isCompact_closedBall (0 : Sector L M →
    EuclideanSpace ℂ (Sector L M)) 1).prod (isCompact_closedBall (0 : Coeff L M) 1)).tendsto_subseq
      (x:=fun n => (v n,z n)) (fun n => ⟨h₁ n,h₂ n⟩)
  have h₃ (i : Sector L M) : Tendsto (fun n => v (σ n) i) atTop (𝓝 (w.1 i)) :=
    tendsto_pi_nhds.mp hw.fst_nhds i
  have ho : Orthonormal ℂ w.1 := by
    rw [orthonormal_iff_ite]
    intro i j
    refine tendsto_nhds_unique_of_eventuallyEq ((h₃ i).inner (𝕜:=ℂ) (h₃ j)) tendsto_const_nhds ?_
    exact Eventually.of_forall fun n => orthonormal_iff_ite.mp (hv (σ n)) i j
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  refine ⟨σ,OrthonormalBasis.mk ho hs.ge,w.2,hσ,?_,fun i => ?_⟩
  · rw [OrthonormalBasis.coe_mk]
    exact h₃
  have h₄ : Tendsto (fun n => z (σ n) i) atTop (𝓝 (w.2 i)) := tendsto_pi_nhds.mp hw.snd_nhds i
  exact ⟨h₄,tendsto_nhds_unique_of_eventuallyEq h₄.norm tendsto_const_nhds
    (Eventually.of_forall fun n => hz (σ n) i)⟩

#print axioms orthogonal
#print axioms compact

end XXZ.Annals55.RegularLimit

