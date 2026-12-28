import AnnalsGibbs.TVIIIReverse

/-! Given the normalized recurrence, restore the scalar normalization of
the fused transfer matrices. The witness for both equalities is the same
rescaling of the physical matrices, including at levels zero and one. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
set_option maxHeartbeats 550000

variable (e : Ends) {v : ℂ} {L D : ℕ}

theorem reflection_of_hierarchy (hv : v.re ≠ 0) (h : e.Hierarchy L D v) :
    e.Reflection L D v := by
  let T := fun i m => (e.edge L v i)⁻¹ • (e.scale L v i m • e.fused L v i m)
  have he (i m : ℕ) : e.edge L v i • T i m = e.scale L v i m • e.fused L v i m :=
    smul_inv_smul₀ (e.edge_ne hv L i) _
  refine ⟨T,fun i _ m _ => he i m,?_⟩
  intro i hi m hm
  have hs := h i hi m hm
  unfold Step at hs
  apply smul_right_injective _ (e.edge_ne hv L i)
  dsimp only
  rw [he,smul_comm (e.edge L v i),smul_sub,← mul_smul_comm,
    he i (m+1),smul_comm (e.edge L v i) (e.quantum L v (i+m) * e.zeta v i m),he i m,
    mul_smul_comm,
    e.scale_succ L v i (m+1),e.determinant,← Nat.add_assoc,
    ← smul_smul,← smul_smul,hs]
  simp only [smul_sub,smul_smul,e.scale_succ]
  ac_rfl

theorem symmetric_of_hierarchy (hv : v.re ≠ 0) (h : e.Hierarchy L D v) :
    e.SymmetricFusion L D v := by
  obtain ⟨T,he,hs⟩ := e.reflection_of_hierarchy hv h
  refine ⟨T,?_,hs⟩
  intro i hi m hm
  apply smul_right_injective _ (e.coeff_ne hv i)
  dsimp only
  rw [smul_smul,← edge,he i hi m hm,e.fused_eq,smul_smul,smul_smul,e.scale_identity hv]

theorem symmetric_of_step (hv : v.re ≠ 0) (L D : ℕ) (h : ∀ i m, e.Step L v i m) :
    e.SymmetricFusion L D v :=
  e.symmetric_of_hierarchy hv (fun i _ m _ => h i m)

#print axioms reflection_of_hierarchy
#print axioms symmetric_of_hierarchy
#print axioms symmetric_of_step
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
