import StringsIX.SelectSeparate

/-! Compare diagonalizations in two different orthonormal bases.
Collisions are allowed, including persistent common eigenspaces. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Finset
open scoped InnerProductSpace Classical
variable {J : Type} [Fintype J]
  {B C : OrthonormalBasis J ℂ (EuclideanSpace ℂ J)}
  {A T : Matrix J J ℂ} {a f g : J → ℂ}
  {v : EuclideanSpace ℂ J} {z : ℂ}

theorem action_sum (h : ∀ i, A *ᵥ (B i).ofLp = f i • (B i).ofLp)
    (v : EuclideanSpace ℂ J) :
    A.toEuclideanLin v = ∑ i, ⟪B i,v⟫_ℂ • f i • B i := by
  have hu (i : J) : A.toEuclideanLin (B i) = f i • B i := ofLp_injective 2 (h i)
  conv_lhs => rw [← B.sum_repr' v,map_sum]
  simp only [map_smul,hu]

theorem line_support (h : ∀ i, A *ᵥ (B i).ofLp = f i • (B i).ofLp)
    (hv : A *ᵥ v.ofLp = z • v.ofLp) (i : J) (hi : ⟪B i,v⟫_ℂ ≠ 0) : f i = z := by
  have he : A.toEuclideanLin v = z • v := ofLp_injective 2 hv
  have hh := congrArg (fun y => ⟪B i,y⟫_ℂ) he
  rw [action_sum h v] at hh
  simp [orthonormal_iff_ite.mp B.orthonormal] at hh
  apply mul_right_cancel₀ hi
  linear_combination hh

theorem line_witness (B : OrthonormalBasis J ℂ (EuclideanSpace ℂ J)) (hv : v ≠ 0) :
    ∃ i, ⟪B i,v⟫_ℂ ≠ 0 := by
  by_contra! h
  apply hv
  rw [← B.sum_repr' v]
  simp [h]

theorem same_spectrum (h : ∀ i, A *ᵥ (B i).ofLp = f i • (B i).ofLp)
    (k : ∀ i, A *ᵥ (C i).ofLp = a i • (C i).ofLp) : distinct f = distinct a := by
  suffices he : univ.image f = univ.image a by rw [distinct,distinct,he]
  ext z
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := line_witness C (B.orthonormal.ne_zero i)
    exact ⟨j,line_support k (h i) j hj⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := line_witness B (C.orthonormal.ne_zero i)
  exact ⟨j,line_support h (k i) j hj⟩

theorem shared_line (h : ∀ i, A *ᵥ (B i).ofLp = f i • (B i).ofLp)
    (k : ∀ i, T *ᵥ (B i).ofLp = g i • (B i).ofLp)
    (hs : ∀ i j, f i = f j → g i = g j)
    (hne : v ≠ 0) (hv : A *ᵥ v.ofLp = z • v.ofLp) :
    ∃ w : ℂ, T *ᵥ v.ofLp = w • v.ofLp := by
  obtain ⟨j,hj⟩ := line_witness B hne
  suffices he : T.toEuclideanLin v = g j • v from ⟨_,congrArg (ofLp (p:=2)) he⟩
  rw [action_sum k v]
  conv_rhs => rw [← B.sum_repr' v,smul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : ⟪B i,v⟫_ℂ = 0
  · simp [hi]
  rw [hs i j ((line_support h hv i hi).trans (line_support h hv j hj).symm),smul_comm]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.line_support
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.same_spectrum
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.shared_line
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
