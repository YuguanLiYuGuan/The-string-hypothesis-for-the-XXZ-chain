import XXZ.Paper93BOHerm

/-! Section 3.1. At arbitrary real ordered sites the limiting coefficient
matrices have a common unitary eigenbasis. The list of eigenvalue tuples
is exhaustive but may have repetitions at this stage.

We adapt Step37.jnt_exists_basis to the complex space. The decomposition
is LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute from
Mathlib/Analysis/InnerProductSpace/JointEigenspace.lean. The subordinate
orthonormal basis and the change of basis are from PiL2.lean in the
same directory (leanprover-community/mathlib4 v4.36.0, Apache-2.0). -/
noncomputable section
open Matrix Filter
open scoped Topology ComplexConjugate Function
namespace XXZ.Paper93B.Positive
open Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site
variable {n m d : ℕ} {P : Formula n} {θ : FcSite n}
set_option maxHeartbeats 900000

private theorem joint_basis {ι κ : Type} [Fintype ι]
    (T : κ → Module.End ℂ (EuclideanSpace ℂ ι)) (hT : ∀ j, (T j).IsSymmetric)
    (hc : Pairwise (Commute on T)) :
    ∃ (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (x : ι → κ → ℂ),
      ∀ j i, T j (b i) = x i j • b i := by
  classical
  let V (χ : κ → ℂ) := ⨅ j, Module.End.eigenspace (T j) (χ j)
  have ho : OrthogonalFamily ℂ (fun χ => V χ) fun χ => (V χ).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  have ht : ⨆ χ, V χ = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hc
  let S := {χ : κ → ℂ // V χ ≠ ⊥}
  have hf : Set.Finite {χ | V χ ≠ ⊥} := Submodule.finite_ne_bot_of_iSupIndep ho.independent
  let : Fintype S := hf.fintype
  let W (a : S) := V a.val
  have ho' : OrthogonalFamily ℂ (fun a => W a) fun a => (W a).subtypeₗᵢ :=
    ho.comp Subtype.val_injective
  have hi : DirectSum.IsInternal W := by
    rw [ho'.isInternal_iff,Submodule.orthogonal_eq_bot_iff]
    show ⨆ a : {χ : κ → ℂ // V χ ≠ ⊥}, V a.val = ⊤
    rw [iSup_ne_bot_subtype,ht]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  let e := (Fintype.equivFin ι).symm
  refine ⟨(hi.subordinateOrthonormalBasis hn ho').reindex e,
    fun i => (hi.subordinateOrthonormalBasisIndex hn (e.symm i) ho').val,?_⟩
  intro j i
  have hh := hi.subordinateOrthonormalBasis_subordinate hn (e.symm i) ho'
  rw [OrthonormalBasis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hh j)

theorem unitary_frame {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℂ) (hh : ∀ j, (A j).IsHermitian)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (W : Matrix ι ι ℂ) (x : ι → κ → ℂ), Wᴴ * W = 1 ∧
      ∀ j, A j * W = W * diagonal (fun i => x i j) := by
  let T : κ → Module.End ℂ (EuclideanSpace ℂ ι) := fun j => Matrix.toEuclideanLin (A j)
  have hT (j) : (T j).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hh j)
  have hC : Pairwise (Commute on T) := by
    intro i j _
    change T i * T j = T j * T i
    unfold T
    rw [Module.End.mul_eq_comp,Module.End.mul_eq_comp,← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same,(hc i j).eq]
  obtain ⟨b,x,hb⟩ := joint_basis T hT hC
  let W := Matrix.of fun s i => (b i).ofLp s
  refine ⟨W,x,?_,?_⟩
  · have he : W = (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b := by
      ext s i
      rw [Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      rfl
    rw [he,OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self]
  intro j
  ext s i
  have h := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp s) (hb j i)
  simp only [T,Matrix.ofLp_toLpLin,Matrix.toLin'_apply,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_diagonal,Matrix.mul_apply,mul_comm (W s i)]
  exact h

private theorem diagonal_line {A : Index n → FcMat n} {W : FcMat n}
    {x : Word n → Index n → ℂ} (hu : IsUnit W.det)
    (ha : ∀ j, A j * W = W * diagonal (fun i => x i j)) (i : Word n) :
    H.IsLine A (x i) := by
  have hi := Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det W).mpr hu)
  refine ⟨W.col i,hi.ne_zero i,fun j => ?_⟩
  funext k
  have h := congrArg (fun M : FcMat n => M k i) (ha j)
  simp only [mul_diagonal] at h
  exact h.trans (mul_comm _ _)

/-- The same W diagonalizes all coefficients of Q and U. No assumption
on the multiplicities of the simultaneous eigenvalues is made. -/
theorem frame (hr : UnscaledRead P) (hel : H.Defined P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hθ : Step61.Site.Station.realSites θ) :
    ∃ (W : FcMat n) (x : Word n → Index n → ℂ),
      Wᴴ * W = 1 ∧ IsUnit W.det ∧
      (∀ j, H.extended P m θ j (angle d m) * W = W * diagonal (fun i => x i j)) ∧
      (∀ i j, conj (x i j) = x i j) ∧
      ∀ χ, H.IsLine (fun j => H.extended P m θ j (angle d m)) χ ↔ ∃ i, x i = χ := by
  let A := fun j => H.extended P m θ j (angle d m)
  obtain ⟨W,x,hW,ha⟩ := unitary_frame A (hermitian hr hel hm hd h0 h1 hθ)
    ((commutes_near hr hel hm hd h0 h1).self_of_nhds θ)
  have hu := Matrix.isUnit_det_of_left_inverse hW
  have hl := diagonal_line hu ha
  refine ⟨W,x,hW,hu,ha,fun i => line_real hr hel hm hd h0 h1 hθ (hl i),fun χ => ?_⟩
  constructor
  · rintro ⟨v,hv,hA⟩
    obtain ⟨i,hi⟩ := HR.diagonal_member hu ha hv hA
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,rfl⟩
    exact hl i

end XXZ.Paper93B.Positive
