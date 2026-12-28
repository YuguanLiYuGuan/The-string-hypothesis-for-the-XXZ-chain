import StringsIX.ReturnIXResult

/-! Matrix diagonal in the selected orthonormal basis. No diagonalization
assumption on the summands of the derivative of the transfer matrix. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 970000
variable (c : Model) {n i d l : ℕ}
open AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Gibbs.Bond Q.Generic WithLp
open scoped InnerProductSpace

variable (V : c.Basis) (i : c.Site)
def element : c.Mat →ₗ[ℂ] ℂ where
  toFun T := star (V i).ofLp ⬝ᵥ T *ᵥ (V i).ofLp
  map_add' X Y := by simp only [Matrix.add_mulVec,dotProduct_add]
  map_smul' k X := by simp only [Matrix.smul_mulVec,dotProduct_smul,RingHom.id_apply]

theorem element_one : c.element V i (1:c.Mat) = 1 := by
  have h := (orthonormal_iff_ite.mp V.orthonormal) i i
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  simpa [element] using h

theorem element_eigen {T : c.Mat} {z : ℂ} (h : T *ᵥ (V i).ofLp = z • (V i).ofLp) :
    c.element V i T = z := by
  change star (V i).ofLp ⬝ᵥ T *ᵥ (V i).ofLp = z
  rw [h,dotProduct_smul]
  have h₁ := c.element_one V i
  change star (V i).ofLp ⬝ᵥ (1:c.Mat) *ᵥ (V i).ofLp = 1 at h₁
  rw [one_mulVec] at h₁
  rw [h₁,smul_eq_mul,mul_one]

theorem projected_action (T : c.Full) (j : c.Site) :
    (T *ᵥ (liftVector (spinBasis V i)).ofLp) (c.wordAt j) =
    (c.sectorPart T *ᵥ (V i).ofLp) j := by
  simp only [mulVec,dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : Bits c.L => Bethe.numberDown w = c.N),
      add_comm,Finset.sum_eq_zero (fun k _ => by simp [liftVector,k.property]),zero_add]
  rw [← Equiv.sum_comp (sectorEquiv c.L c.N)]
  change (∑ k : c.Site, T (c.wordAt j) (c.wordAt k) * liftVector (spinBasis V i) (c.wordAt k)) = _
  simp only [c.lifted_value,sectorPart_apply]

theorem element_full (T : c.Full) :
    c.element V i (c.sectorPart T) =
    ⟪liftVector (spinBasis V i), Inversion.Reorder.op T (liftVector (spinBasis V i))⟫_ℂ := by
  symm
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  let v := liftVector (spinBasis V i)
  change star v.ofLp ⬝ᵥ T *ᵥ v.ofLp = _
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype (fun w : Bits c.L => Bethe.numberDown w = c.N),
      add_comm, Finset.sum_eq_zero (fun k _ => by simp [v,liftVector,k.property]),zero_add]
  rw [← Equiv.sum_comp (sectorEquiv c.L c.N)]
  change (∑ k : c.Site, star (liftVector (spinBasis V i) (c.wordAt k)) *
    (T *ᵥ (liftVector (spinBasis V i)).ofLp) (c.wordAt k)) =
    ∑ k, star (V i k) * (c.sectorPart T *ᵥ (V i).ofLp) k
  simp only [c.lifted_value, c.projected_action]

theorem estimate_full (T : c.Full) :
    ‖c.element V i (c.sectorPart T)‖ ≤
      ‖Inversion.Reorder.op T (liftVector (spinBasis V i))‖ := by
  rw [c.element_full]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [lift_unit,one_mul])

#print axioms element_one
#print axioms element_eigen
#print axioms projected_action
#print axioms element_full
#print axioms estimate_full
end XXZ.StringsIX.Resonance.Model
end
