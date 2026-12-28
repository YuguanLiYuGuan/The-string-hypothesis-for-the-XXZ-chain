import StringsIX.FlipIXState
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The conjugations act on genuine sectors. The same basis labels are
retained, even when the spin reversal changes the particle number. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

open XXZ.StringsIX.Resonance.Model Bethe WithLp
variable {k : ℕ} {ι : Type} [Fintype ι]

def F (n : ℕ) : Physical n := (invertPerm n).permMatrix ℂ

theorem reversal_apply (X : Physical n) : reversal n X = F n * X * F n := by
  unfold F Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem F_sq (n : ℕ) : F n * F n = 1 := by
  simpa only [Matrix.mul_one,map_one] using (reversal_apply (1:Physical n)).symm

theorem F_self (n : ℕ) : star (F n) = F n := by
  change ((invertPerm n).permMatrix ℂ)ᴴ = _
  rw [conjTranspose_permMatrix]
  rfl

theorem F_unitary (n : ℕ) : F n ∈ unitary (Physical n) :=
  ⟨by rw [F_self,F_sq],by rw [F_self,F_sq]⟩

theorem F_action (w : Bits n → ℂ) : F n *ᵥ w = w ∘ invertPerm n :=
  Matrix.permMatrix_mulVec _

theorem V_action (w : Bits n → ℂ) (x : Bits n) : (V n *ᵥ w) x = sign x * w x := by
  rw [V,Matrix.mulVec_diagonal]

theorem sign_abs (x : Bits n) : ‖sign x‖ = 1 := by
  have he := congrArg norm (sign_sq x)
  rw [norm_mul,norm_one] at he
  nlinarith [norm_nonneg (sign x)]

def reverseIndex (hm : m+k=n) : SectorWords n m ≃ SectorWords n k :=
  Equiv.subtypeEquiv (invertPerm n) fun x => by
    change numberDown x = m ↔ numberDown (invertBits x) = k
    have := reversed_count x
    omega

def reverseIsometry (hm : m+k=n) :
    EuclideanSpace ℂ (SectorWords n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SectorWords n k) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (reverseIndex hm)

def signIsometry (n m : ℕ) :
    EuclideanSpace ℂ (SectorWords n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SectorWords n m) where
  toFun v := toLp 2 fun x => sign x.val * v x
  invFun v := toLp 2 fun x => sign x.val * v x
  left_inv v := by ext x; simp only [←mul_assoc,sign_sq,one_mul]
  right_inv v := by ext x; simp only [←mul_assoc,sign_sq,one_mul]
  map_add' v w := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    simp [sign_abs]

theorem reversal_lift (hm : m+k=n) (v : EuclideanSpace ℂ (SectorWords n m)) :
    (liftVector (reverseIsometry hm v)).ofLp = F n *ᵥ (liftVector v).ofLp := by
  rw [F_action]
  funext x
  change liftVector (reverseIsometry hm v) x = liftVector v (invertBits x)
  have hx := reversed_count x
  by_cases h : numberDown x = k
  · have hx' : numberDown (invertBits x) = m := by omega
    simp only [liftVector,ofLp_toLp,dite_eq_left h,dite_eq_left hx']
    rfl
  rw [liftVector,ofLp_toLp,dite_eq_right h,liftVector,ofLp_toLp,dite_eq_right (by omega)]

theorem alternating_lift (v : EuclideanSpace ℂ (SectorWords n m)) :
    (liftVector (signIsometry n m v)).ofLp = V n *ᵥ (liftVector v).ofLp := by
  funext x
  rw [V_action]
  by_cases h : numberDown x = m
  · simp only [liftVector,ofLp_toLp,dite_eq_left h]
    rfl
  simp [liftVector,h]

theorem rotate_eigen {U X : Physical n} (hu : U * U = 1) {w : Bits n → ℂ} {e : ℂ}
    (h : X *ᵥ w = e • w) :
    (U * X * U) *ᵥ (U *ᵥ w) = e • (U *ᵥ w) := by
  rw [Matrix.mulVec_mulVec,mul_assoc,hu,Matrix.mul_one,← Matrix.mulVec_mulVec,h,
    Matrix.mulVec_smul]

def reverseBasis (hm : m+k=n) (B : SectorBasis ι n m) : SectorBasis ι n k :=
  B.map (reverseIsometry hm)

def signBasis (B : SectorBasis ι n m) : SectorBasis ι n m :=
  B.map (signIsometry n m)

theorem reversal_eigen (hm : m+k=n) {B : SectorBasis ι n m} {i : ι}
    {X : Physical n} {e : ℂ} (h : X *ᵥ (liftVector (B i)).ofLp = e • (liftVector (B i)).ofLp) :
    reversal n X *ᵥ (liftVector (reverseBasis hm B i)).ofLp =
      e • (liftVector (reverseBasis hm B i)).ofLp := by
  rw [reverseBasis,OrthonormalBasis.map_apply,reversal_lift,reversal_apply]
  exact rotate_eigen (F_sq n) h

theorem alternating_eigen {B : SectorBasis ι n m} {i : ι}
    {X : Physical n} {e : ℂ} (h : X *ᵥ (liftVector (B i)).ofLp = e • (liftVector (B i)).ofLp) :
    alternating n X *ᵥ (liftVector (signBasis B i)).ofLp =
      e • (liftVector (signBasis B i)).ofLp := by
  rw [signBasis,OrthonormalBasis.map_apply,alternating_lift,alternating_apply]
  exact rotate_eigen (V_sq n) h

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_apply
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.F_sq
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.F_self
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.F_unitary
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.F_action
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.V_action
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.sign_abs
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_lift
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_lift
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.rotate_eigen
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_eigen
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_eigen
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
