import AnnalsGibbs.OpEqCommute
import AnnalsGibbs.OpBasisAdjoint
import XXZ.Paper93BOHermFrame

/-! The commuting family contains the adjoint of each of its members.
Use the common unitary diagonalization already proved for Hermitian
matrices, first on zA + (zA)ᴴ, then recover A using z=1,i. -/
noncomputable section
open Matrix Complex Filter WithLp
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open

variable {J K : Type} [Fintype J] [DecidableEq J]

theorem joint_hermitian_basis (A : K → Matrix J J ℂ) (ha : ∀ i, (A i).IsHermitian)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (B : OrthonormalBasis J ℂ (EuclideanSpace ℂ J)) (τ : J → K → ℂ),
      ∀ i j, A i *ᵥ (B j).ofLp = τ j i • (B j).ofLp := by
  obtain ⟨W,τ,hW,hτ⟩ := XXZ.Paper93B.Positive.unitary_frame A ha hc
  let v : J → EuclideanSpace ℂ J := fun j => toLp 2 (W.col j)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change (Wᴴ * W) i j = _
    rw [hW,Matrix.one_apply]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  refine ⟨OrthonormalBasis.mk ho hs.ge,τ,fun i j => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  funext k
  have h := congrArg (fun X : Matrix J J ℂ => X k j) (hτ i)
  rw [Matrix.mul_diagonal,mul_comm (W k j)] at h
  exact h

theorem joint_adjoint_basis (A : K → Matrix J J ℂ)
    (hc : ∀ i j, Commute (A i) (A j))
    (ha : ∀ i, ∃ j c, (A i)ᴴ = (c : ℂ) • A j) :
    ∃ (B : OrthonormalBasis J ℂ (EuclideanSpace ℂ J)) (τ : J → K → ℂ),
      ∀ i j, A i *ᵥ (B j).ofLp = τ j i • (B j).ofLp := by
  let H := fun x : K × ℂ => x.2 • A x.1 + (x.2 • A x.1)ᴴ
  have hh (x) : (H x).IsHermitian := Matrix.isHermitian_add_transpose_self _
  have comm (x y) : Commute (H x) (H y) := by
    obtain ⟨i,c,hi⟩ := ha x.1
    obtain ⟨j,d,hj⟩ := ha y.1
    simp only [H,conjTranspose_smul,hi,hj,smul_smul]
    exact Commute.add_left
      ((Commute.add_right ((hc x.1 y.1).smul_right _) ((hc x.1 j).smul_right _)).smul_left _)
      ((Commute.add_right ((hc i y.1).smul_right _) ((hc i j).smul_right _)).smul_left _)
  obtain ⟨B,f,hf⟩ := joint_hermitian_basis H hh comm
  refine ⟨B,fun j i => (f j (i,1) - I * f j (i,I))/2,fun i j => ?_⟩
  apply smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0)
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ two_ne_zero,sub_smul,mul_smul,← hf,← hf]
  simp only [H,conjTranspose_smul,← starRingEnd_apply,conj_I,map_one,
    one_smul,add_mulVec,smul_mulVec]
  rw [smul_add,smul_smul,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,neg_smul,one_smul]
  module

omit [DecidableEq J] in
/-- At fixed model parameters the joint eigenvalue is analytic in u.
No division by the root product or by a matrix eigenvalue is needed. -/
theorem analytic_joint_eigenvalue {T : ℂ → Matrix J J ℂ} {τ : ℂ → ℂ} {w : J → ℂ}
    (hw : w ≠ 0) (hv : ∀ u, T u *ᵥ w = τ u • w)
    (ha : ∀ u i j, AnalyticAt ℂ (fun z => T z i j) u) :
    ∀ u, AnalyticAt ℂ τ u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  have h : τ = fun z => (T z *ᵥ w) i / w i := by
    funext z
    rw [hv,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi]
  intro u
  rw [h]
  apply AnalyticAt.div _ analyticAt_const hi
  simp only [mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum _ fun j _ => (ha u i j).mul analyticAt_const

variable {L : ℕ} {l : List (Fin L)} {η p q : ℂ}

/-- One orthonormal basis works for every complex spectral parameter.
There is no simplicity hypothesis on the spectrum. -/
theorem orthonormal_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (he : conj η = -η) (hp : conj p = -p) (hq : conj q = -q) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ),
      ∀ u i, transfer M l η 0 p q u *ᵥ (B i).ofLp = τ i u • (B i).ofLp := by
  apply joint_adjoint_basis _ (transfer_commute M hl hall η 0 p q)
  intro u
  refine ⟨conj u - η,1,?_⟩
  rw [one_smul,← adjoint hl he hp hq M u,conjTranspose_conjTranspose]

#print axioms joint_hermitian_basis
#print axioms joint_adjoint_basis
#print axioms analytic_joint_eigenvalue
#print axioms orthonormal_basis
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
