import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic

/-! Sector comparison for the matrix elements used at the interpolation nodes.
The density below is the finite sum of orthogonal rank-one operators as in
AnnalsGibbs.ReorderPairSector, with arbitrary coordinate index. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Matrix Finset
open scoped ComplexOrder
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
variable {p : I → ℝ} {x : I → H → ℂ} {q : J → ℝ} {y : J → H → ℂ}

def rho (p : I → ℝ) (x : I → H → ℂ) : Matrix H H ℂ :=
  ∑ i, (p i : ℂ) • vecMulVec (x i) (star (x i))

theorem rank_one (u v : H → ℂ) :
    vecMulVec u (star u) *ᵥ v = (star u ⬝ᵥ v) • u := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum]
  exact mul_comm _ _

theorem energy (p : I → ℝ) (x : I → H → ℂ) (v : H → ℂ) :
    star v ⬝ᵥ (rho p x *ᵥ v) = ((↑(∑ i, p i * ‖star v ⬝ᵥ x i‖^2)):ℂ) := by
  simp only [rho,sum_mulVec,smul_mulVec,rank_one,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [star_dotProduct (v:=x i),Complex.star_def,mul_comm _ (star v ⬝ᵥ x i),
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

open scoped Classical in
theorem sector_weights {C : ℝ}
    (hy : ∀ j k, star (y j) ⬝ᵥ y k = if j=k then 1 else 0)
    (h : ((C:ℂ) • rho q y - rho p x).PosSemidef) (j : J) :
    ∑ i, p i * ‖star (y j) ⬝ᵥ x i‖^2 ≤ C*q j := by
  have h0 := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (y j))).1
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    energy,energy,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at h0
  have hs : ∑ k, q k * ‖star (y j) ⬝ᵥ y k‖^2 = q j := by
    rw [sum_eq_single j]
    · simp [hy]
    · intro k _ hk
      simp [hy,Ne.symm hk]
    · simp
  rw [hs] at h0
  exact sub_nonneg.mp h0

#print axioms rank_one
#print axioms energy
#print axioms sector_weights
end XXZ.StringsIX.Boundary
end
