import XXZ.FcRank

/-! Finite-chain review §6.2. At a real anisotropy the coefficient algebra
is closed under conjugate transpose and is commutative. The normalized
adjoint of a common right eigenvector then acts on the left. -/

noncomputable section
open Polynomial Matrix
open scoped ComplexOrder
namespace XXZ.Step37
open Step33

private theorem fc_eval_real_star (x : ℝ) (p : ℚ[X]) :
    star (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ) p) =
      eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, star_add, hp, hq]
  | monomial k a =>
    rw [coe_eval₂RingHom, eval₂_monomial]
    simp

private theorem fc_coeff_selfadjoint (n : ℕ) (x : ℝ) (j : ℕ) :
    ((transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ)))ᴴ =
      (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ)) := by
  apply Matrix.ext
  intro i k
  have h : transferCoeff n j k i = transferCoeff n j i k :=
    congrArg (fun M => M i k) (grm_transferCoeff_transpose n j)
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, fc_eval_real_star, h, Matrix.map_apply]

theorem fc_conjTranspose_mem (n : ℕ) (x : ℝ) {B : Matrix (Word n) (Word n) ℂ}
    (h : B ∈ fcAlgebra n (x:ℂ)) : Bᴴ ∈ fcAlgebra n (x:ℂ) := by
  unfold fcAlgebra at h
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    rw [fc_coeff_selfadjoint]
    exact Algebra.subset_adjoin ⟨j,rfl⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, conjTranspose_smul, conjTranspose_one]
    exact (fcAlgebra n x).smul_mem (fcAlgebra n x).one_mem _
  | add z w _ _ h₁ h₂ =>
    rw [conjTranspose_add]
    exact (fcAlgebra n x).add_mem h₁ h₂
  | mul z w _ _ h₁ h₂ =>
    rw [conjTranspose_mul]
    exact (fcAlgebra n x).mul_mem h₂ h₁

theorem fc_normal (n : ℕ) (x : ℝ) {B : Matrix (Word n) (Word n) ℂ}
    (h : B ∈ fcAlgebra n (x:ℂ)) : B * Bᴴ = Bᴴ * B := by
  refine cmt_adjoin_commute ℂ _ ?_ _ h _ (fc_conjTranspose_mem n x h)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← Matrix.map_mul, ← Matrix.map_mul, (coeffCommute_all n i j).eq]

theorem fc_common_left (n : ℕ) (x : ℝ) {κ : Type*}
    (B : κ → Matrix (Word n) (Word n) ℂ) (hB : ∀ j, B j ∈ fcAlgebra n (x:ℂ))
    (r : Word n → ℂ) (b : κ → ℂ) (hr : r ≠ 0)
    (he : ∀ j, B j *ᵥ r = b j • r) :
    ∃ l : Word n → ℂ, l ⬝ᵥ r = 1 ∧ ∀ j, l ᵥ* B j = b j • l := by
  have hnorm : star r ⬝ᵥ r ≠ 0 := mt dotProduct_star_self_eq_zero.mp hr
  refine ⟨(star r ⬝ᵥ r)⁻¹ • star r, ?_, fun j => ?_⟩
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hnorm]
  let A := B j - b j • (1 : Matrix (Word n) (Word n) ℂ)
  have ha : A ∈ fcAlgebra n x := (fcAlgebra n x).sub_mem (hB j)
    ((fcAlgebra n x).smul_mem (fcAlgebra n x).one_mem _)
  have ha0 : A *ᵥ r = 0 := by
    unfold A
    rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
  have hz : Aᴴ *ᵥ r = 0 := by
    rw [← Matrix.self_mul_conjTranspose_mulVec_eq_zero, fc_normal n x ha,
      ← Matrix.mulVec_mulVec, ha0, Matrix.mulVec_zero]
  have hz' := congrArg star hz
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_zero] at hz'
  unfold A at hz'
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hz'
  rw [Matrix.smul_vecMul, hz', smul_comm]

end XXZ.Step37
