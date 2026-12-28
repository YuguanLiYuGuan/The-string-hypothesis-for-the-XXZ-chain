import AnnalsGibbs.TVIIIReflect
import AnnalsGibbs.OVIIIRecover
import AnnalsGibbs.OVIIIWeights

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

open Matrix

theorem right_matrix (hv : v.re ≠ 0) (L i m : ℕ) :
    e.lower L v (i+m+1) • e.fused L v i (m+2) =
      e.fused L v i (m+1) * e.basic L (e.u v (i+m+1)) -
        e.upper L v (i+m+1) • e.fused L v i m := by
  apply Matrix.mulVec_injective
  funext w x
  rw [smul_mulVec,sub_mulVec,← mulVec_mulVec,smul_mulVec,
      e.basic_marked hv,mulVec_smul,e.fused_marked,e.fused_marked,e.fused_marked]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  let a := List.finRange L
  have h := (e.recover_product v i (m+1) a w x).symm.trans
    (e.split_sum hv i m a (List.nodup_finRange _) w x)
  apply mul_left_cancel₀ (e.nonzeroX hv i (m+1))
  have hs := e.coeff_small hv i m L
  rw [Nat.add_assoc i m 1] at hs ⊢
  rw [mul_sub,← mul_assoc (e.lower _ _ _) (e.prefactor _ _ _) _,
    ← mul_assoc _ (e.lower _ _ _ * _) _,e.coeff_big hv]
  unfold endsProduct at hs ⊢
  unfold a at h
  linear_combination -(e.prefactor v i (m+1) *
    (e.b e.minus (e.u v (i+(m+1))) * e.b e.plus (e.u v (i+(m+1)+1)))) * h +
    e.marked v i m (List.finRange L) w x * hs

theorem full_step (hv : v.re ≠ 0) (L i m : ℕ) : e.Step L v i m :=
  e.step_of_right hv L i (e.right_matrix hv L i) m

theorem all_fusion (hv : v.re ≠ 0) (L D : ℕ) : e.SymmetricFusion L D v :=
  e.symmetric_of_step hv L D (e.full_step hv L)

#print axioms right_matrix
#print axioms full_step
#print axioms all_fusion

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
