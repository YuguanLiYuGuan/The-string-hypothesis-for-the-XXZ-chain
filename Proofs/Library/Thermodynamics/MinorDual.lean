import XXZ.PhaseFourMinorSupplement
import XXZ.PhaseFourMinorInverse

/-! A left inverse for U extends to the completed matrix with at most
a polynomial loss. The inverse on the complement costs at most one. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {N m b : Type}

theorem Entry.star {S : Matrix m N ℂ} {K : ℝ} (hs : Entry S K) : Entry Sᴴ K := by
  intro i j
  rw [conjTranspose_apply,norm_star]
  exact hs j i

variable [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]

def loss (N b : Type) [Fintype N] [Fintype b] (K : ℝ) :=
  K + Fintype.card b*(Fintype.card N*(K*1)*1)

theorem dual (e : N ≃ m ⊕ b) (U : Matrix N m ℂ) (U' : Matrix N b ℂ)
    (hu : U'ᴴ*U=0) (ho : U'ᴴ*U'=1) {S : Matrix m N ℂ}
    (hs : S*U=1) {K : ℝ} (he : Entry S K) :
    ∃ T : Matrix m N ℂ, fromCols U U'*fromRows T U'ᴴ = 1 ∧ Entry T (loss N b K) := by
  let T := S-S*U'*U'ᴴ
  have hu' : Entry U' 1 := isometry_entries ho
  refine ⟨T, (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).mpr ?_, ?_⟩
  · have ht₁ : T*U=1 := by
      unfold T
      rw [Matrix.sub_mul,Matrix.mul_assoc (S*U'),hu,Matrix.mul_zero,sub_zero,hs]
    have ht₂ : T*U'=0 := by
      unfold T
      rw [Matrix.sub_mul,Matrix.mul_assoc (S*U'),ho,Matrix.mul_one,sub_self]
    rw [fromRows_mul_fromCols,hu,ho,ht₁,ht₂,fromBlocks_one]
  intro i j
  rw [show T = S-S*U'*U'ᴴ from rfl, Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (he i j) (((he.prod hu').prod hu'.star) i j))

theorem dual_rows (e : N ≃ m ⊕ b) (V : Matrix m N ℂ) (V' : Matrix b N ℂ)
    (hv : V*V'ᴴ=0) (ho : V'*V'ᴴ=1) {S : Matrix N m ℂ}
    (hs : V*S=1) {K : ℝ} (he : Entry S K) :
    ∃ T : Matrix N m ℂ, fromRows V V'*fromCols T V'ᴴ = 1 ∧ Entry T (loss N b K) := by
  have hv' : V'*Vᴴ=0 := by simpa using congrArg Matrix.conjTranspose hv
  have hs' : Sᴴ*Vᴴ=1 := by simpa using congrArg Matrix.conjTranspose hs
  obtain ⟨T,hT,ht⟩ := dual e (Vᴴ) (V'ᴴ) (by simpa) (by simpa) hs' he.star
  refine ⟨Tᴴ,?_,ht.star⟩
  have h := congrArg Matrix.conjTranspose hT
  rw [conjTranspose_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose,conjTranspose_one] at h
  exact (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).mp h

end XXZ.Step70.Volume
end

