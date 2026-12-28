import XXZ.Paper93BHS
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The diagonal and characteristic polynomial in complex Schur triangularization.
Use a unit eigenvector as the first column and apply induction to the compression.
Reference for the block argument: N. Hu, The Schur decomposition,
https://math.ucla.edu/~njhu/notes/nla/eig/schur/ . -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Paper93B.HS
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

private theorem first_column (M : Matrix ι ι ℂ) (i : ι) :
    ∃ U : Matrix ι ι ℂ, U * Uᴴ = 1 ∧ ∀ j, j ≠ i → (Uᴴ * M * U) j i = 0 := by
  let : Nonempty ι := ⟨i⟩
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue M.toEuclideanLin
  obtain ⟨v,hv,hn⟩ := hμ.exists_hasEigenvector
  let w := (‖v‖:ℂ)⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have he : M.toEuclideanLin w = μ • w := by
    unfold w
    rw [map_smul,Module.End.mem_eigenspace_iff.mp hv,smul_comm]
  have ho : Orthonormal ℂ (({i} : Set ι).domRestrict (fun _ => w)) := by
    refine ⟨fun _ => hw, ?_⟩
    exact fun j k h => (h (Subsingleton.elim j k)).elim
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  let e := EuclideanSpace.basisFun ι ℂ
  let U := e.toBasis.toMatrix b.toBasis
  have hu : U * Uᴴ = 1 := e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hi : ∀ a, U a i = w a := by
    intro a
    simp only [U,e,Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_toBasis,PiLp.basisFun_repr,hb i (Set.mem_singleton i)]
  have hmi (j : ι) : (M * U) j i = μ * U j i := by
    simp only [Matrix.mul_apply,hi]
    exact congrArg (fun x : EuclideanSpace ℂ ι => x j) he
  refine ⟨U,hu,fun j hj => ?_⟩
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [hmi]
  have hji : (Uᴴ * U) j i = 0 := by rw [mul_eq_one_comm.mp hu,Matrix.one_apply_ne hj]
  rw [Matrix.mul_apply] at hji
  rw [show (0:ℂ) = μ * (∑ a, Uᴴ j a * U a i) by rw [hji,mul_zero], Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem conjugated {M U : Matrix ι ι ℂ} (hu : U*Uᴴ = 1)
    (h : HasDiagonal (Uᴴ*M*U)) : HasDiagonal M := by
  obtain ⟨V,hv,hd⟩ := h
  have he : (Uᴴ*M*U).charpoly = M.charpoly := by
    rw [charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  refine ⟨U*V,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V,hv,Matrix.one_mul,hu]
  rw [← he,hd,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem block {D : Matrix ι ι ℂ} (h : HasDiagonal D)
    (A : Matrix (Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 1) ι ℂ) :
    HasDiagonal (fromBlocks A B 0 D) := by
  obtain ⟨V,hv,hd⟩ := h
  have ha : A.IsUpperTriangular := by intro i j hij; exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ hij)).elim
  refine ⟨fromBlocks 1 0 0 V,?_,?_⟩
  · simp [fromBlocks_conjTranspose,fromBlocks_multiply,hv]
  rw [charpoly_fromBlocks_zero₂₁, charpoly_of_isUpperTriangular A ha, hd, Fintype.prod_sum_type]
  simp only [fromBlocks_conjTranspose,conjTranspose_zero,conjTranspose_one,fromBlocks_multiply,
    Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    fromBlocks_apply₁₁,fromBlocks_apply₂₂]

private theorem reindexed {M : Matrix ι ι ℂ} (e : ι ≃ τ)
    (h : HasDiagonal (M.submatrix e.symm e.symm)) : HasDiagonal M := by
  obtain ⟨V,hv,hd⟩ := h
  refine ⟨V.submatrix e e,?_,?_⟩
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,hv,submatrix_one_equiv]
  have hc : (M.submatrix e.symm e.symm).charpoly = M.charpoly := charpoly_reindex e M
  rw [← hc,hd,← Equiv.prod_comp e]
  refine prod_congr rfl fun i _ => ?_
  have hm : M = (M.submatrix e.symm e.symm).submatrix e e := by ext; simp
  have he : (V.submatrix e e)ᴴ * M * V.submatrix e e =
      (Vᴴ * M.submatrix e.symm e.symm * V).submatrix e e := by
    rw [conjTranspose_submatrix,←submatrix_mul_equiv _ V e e e,
      ←submatrix_mul_equiv _ _ e e e,←hm]
  rw [he]
  rfl

private theorem all_sizes (n : ℕ) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ M : Matrix ι ι ℂ, HasDiagonal M := by
  induction n with
  | zero =>
    intro ι _ _ h M
    let : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    refine ⟨1,by simp,?_⟩
    simp [Matrix.charpoly]
  | succ n ih =>
    intro ι _ _ h M
    let e : ι ≃ Fin 1 ⊕ Fin n := Fintype.equivOfCardEq (by simp [h,add_comm])
    apply reindexed e
    obtain ⟨U,hu,hf⟩ := first_column (M.submatrix e.symm e.symm) (Sum.inl 0)
    apply conjugated hu
    let D := Uᴴ * M.submatrix e.symm e.symm * U
    have hz : D.toBlocks₂₁ = 0 := by
      ext i j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      exact hf _ (by simp)
    have he := D.fromBlocks_toBlocks
    rw [hz] at he
    change HasDiagonal D
    rw [← he]
    exact block (ih (Fintype.card_fin n) D.toBlocks₂₂) _ _

theorem schur (M : Matrix ι ι ℂ) : HasDiagonal M :=
  all_sizes (Fintype.card ι) rfl M

end XXZ.Paper93B.HS
