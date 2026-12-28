import XXZ.Paper93BMSign
import XXZ.Paper93BBasics
import Mathlib.LinearAlgebra.Matrix.Block

/-! Determinants of coefficient columns with prescribed degrees.
Uses Matrix.det_permute' and Matrix.det_of_isUpperTriangular from
leanprover-community/mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
open Polynomial Matrix Equiv Finset
namespace XXZ.Paper93B.String
open Step60.Fusion Step61 Step61.Chart
variable {s n p k a b r N : ℕ} {R : ℂ[X]}
set_option maxHeartbeats 650000

def ladder {N : ℕ} (F : Fin N → ℂ[X]) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => (F j).coeff i.val

theorem monic_columns (F : Fin N → ℂ[X]) (σ : Perm (Fin N))
    (hm : ∀ j, (F j).Monic) (hd : ∀ j, (F j).natDegree = (σ j).val) :
    (ladder F).det = ((σ.sign : ℤ) : ℂ) := by
  let A := ladder (F ∘ σ.symm)
  have hdeg (i : Fin N) : (F (σ.symm i)).natDegree = i.val :=
    (hd _).trans (by simp)
  have h : A.IsUpperTriangular := by
    intro i j hji
    exact coeff_eq_zero_of_natDegree_lt ((hdeg j).trans_lt hji)
  have ht : A.det = 1 := by
    rw [det_of_isUpperTriangular h]
    apply prod_eq_one
    intro i _
    change (F (σ.symm i)).coeff i.val = 1
    rw [← hdeg i,coeff_natDegree,(hm _).leadingCoeff]
  have ha : ladder F = A.submatrix id σ := by
    ext i j
    simp [ladder,A]
  rw [ha,det_permute',ht,mul_one]

theorem block_columns (F : Fin (2*k+r) → ℂ[X]) (hm : ∀ j, (F j).Monic)
    (hlt : ∀ j, (F j).natDegree < 2*k+r)
    (hinj : Function.Injective (fun j => (F j).natDegree))
    (h₁ : ∀ i : Fin (2*k), (F (Fin.castAdd r i)).natDegree = a+(b+1)*i.val)
    (h₂ : StrictMono fun j : Fin r => (F (Fin.natAdd (2*k) j)).natDegree) :
    (ladder F).det = (-1 : ℂ)^(b*k) := by
  let g := fun j => (⟨(F j).natDegree,hlt j⟩ : Fin (2*k+r))
  have hi : Function.Injective g := fun _ _ heq => hinj (congrArg Fin.val heq)
  let σ : Perm (Fin (2*k+r)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  have hs : σ.sign = (-1 : ℤˣ)^(b*k) := sign_blocks σ (a:=a) h₁ h₂
  rw [monic_columns F σ hm (fun _ => rfl),hs]
  simp

end XXZ.Paper93B.String
