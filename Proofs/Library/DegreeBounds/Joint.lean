import Mathlib
import XXZ.Step37Defs

/-! Step 37. Simultaneous orthogonal diagonalization of a commuting family of real symmetric
matrices.

* `exists_joint_orthogonal`: for real symmetric matrices `A j` that commute pairwise there are an
  orthogonal matrix `U` and functions `β j` with `A j * U = U * diagonal (β j)` for all `j`.

The proof uses the decomposition of `EuclideanSpace ℝ ι` into the joint eigenspaces of the
operators `Matrix.toEuclideanLin (A j)` (`Mathlib.Analysis.InnerProductSpace.JointEigenspace`) and
an orthonormal basis subordinate to that decomposition. The columns of `U` are the basis
vectors. -/
noncomputable section
open Finset Real Polynomial
open scoped Function
namespace XXZ.Step37

/-- A commuting family of symmetric operators on `EuclideanSpace ℝ ι` has an orthonormal basis,
indexed by `ι`, of joint eigenvectors. -/
theorem jnt_exists_basis {ι κ : Type*} [Fintype ι]
    (T : κ → Module.End ℝ (EuclideanSpace ℝ ι)) (hT : ∀ j, (T j).IsSymmetric)
    (hC : ∀ i j, T i * T j = T j * T i) :
    ∃ (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (β : κ → ι → ℝ),
      ∀ j l, T j (b l) = β j l • b l := by
  classical
  have hC' : Pairwise (Commute on T) := fun i j _ => hC i j
  -- the joint eigenspaces, indexed by all tuples of real numbers
  let V : (κ → ℝ) → Submodule ℝ (EuclideanSpace ℝ ι) :=
    fun α => ⨅ j, Module.End.eigenspace (T j) (α j)
  have horth : OrthogonalFamily ℝ (fun α => V α) fun α => (V α).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  have htop : ⨆ α, V α = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hC'
  -- only finitely many of them are nonzero; restrict the family to those
  have hfin : Set.Finite {α | V α ≠ ⊥} := Submodule.finite_ne_bot_of_iSupIndep horth.independent
  have : Fintype {α : κ → ℝ // V α ≠ ⊥} := hfin.fintype
  let V' : {α : κ → ℝ // V α ≠ ⊥} → Submodule ℝ (EuclideanSpace ℝ ι) := fun a => V a.1
  have horth' : OrthogonalFamily ℝ (fun a => V' a) fun a => (V' a).subtypeₗᵢ :=
    horth.comp Subtype.val_injective
  have hint' : DirectSum.IsInternal V' := by
    rw [horth'.isInternal_iff, Submodule.orthogonal_eq_bot_iff]
    show ⨆ a : {α : κ → ℝ // V α ≠ ⊥}, V a.1 = ⊤
    rw [iSup_ne_bot_subtype, htop]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨(hint'.subordinateOrthonormalBasis hn horth').reindex e,
    fun j l => (hint'.subordinateOrthonormalBasisIndex hn (e.symm l) horth').1 j, ?_⟩
  intro j l
  have hmem : (hint'.subordinateOrthonormalBasis hn horth') (e.symm l) ∈
      ⨅ j, Module.End.eigenspace (T j)
        ((hint'.subordinateOrthonormalBasisIndex hn (e.symm l) horth').1 j) :=
    hint'.subordinateOrthonormalBasis_subordinate hn (e.symm l) horth'
  rw [OrthonormalBasis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hmem j)

/-- The matrix whose columns are the vectors of an orthonormal basis of `EuclideanSpace ℝ ι` is
orthogonal. -/
theorem jnt_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    (Matrix.of fun s l => (b l).ofLp s : Matrix ι ι ℝ).transpose *
      (Matrix.of fun s l => (b l).ofLp s : Matrix ι ι ℝ) = 1 := by
  ext l l'
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal l l',
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.transpose_apply, Matrix.of_apply, dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem exists_joint_orthogonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : κ → Matrix ι ι ℝ) (hs : ∀ j, (A j).transpose = A j) (hc : ∀ i j, A i * A j = A j * A i) :
    ∃ (U : Matrix ι ι ℝ) (β : κ → ι → ℝ),
      U.transpose * U = 1 ∧ ∀ j, A j * U = U * Matrix.diagonal (β j) := by
  have hT : ∀ j, (Matrix.toEuclideanLin (A j)).IsSymmetric := fun j =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr (hs j))
  have hC : ∀ i j, (Matrix.toEuclideanLin (A i) : Module.End ℝ (EuclideanSpace ℝ ι)) *
      Matrix.toEuclideanLin (A j) = Matrix.toEuclideanLin (A j) * Matrix.toEuclideanLin (A i) := by
    intro i j
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, hc i j]
  obtain ⟨b, β, hb⟩ := jnt_exists_basis (fun j => Matrix.toEuclideanLin (A j)) hT hC
  refine ⟨Matrix.of fun s l => (b l).ofLp s, β, jnt_transpose_mul_self b, ?_⟩
  intro j
  ext s l
  have h := congrArg (fun v : EuclideanSpace ℝ ι => v.ofLp s) (hb j l)
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [mul_comm]
  exact h

/-- `exists_joint_orthogonal` with the orthogonality of `U` on both sides and the spectral form
`A j = U * diagonal (β j) * Uᵀ`. -/
theorem jnt_exists_joint_orthogonal_full {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : κ → Matrix ι ι ℝ) (hs : ∀ j, (A j).transpose = A j) (hc : ∀ i j, A i * A j = A j * A i) :
    ∃ (U : Matrix ι ι ℝ) (β : κ → ι → ℝ),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
        (∀ j, A j * U = U * Matrix.diagonal (β j)) ∧
        ∀ j, A j = U * Matrix.diagonal (β j) * U.transpose := by
  obtain ⟨U, β, hU, hA⟩ := exists_joint_orthogonal A hs hc
  have hU' : U * U.transpose = 1 := mul_eq_one_comm.mp hU
  refine ⟨U, β, hU, hU', hA, fun j => ?_⟩
  rw [← hA j, Matrix.mul_assoc, hU', Matrix.mul_one]

end XXZ.Step37
