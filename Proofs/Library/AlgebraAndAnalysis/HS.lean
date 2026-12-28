import XXZ.PhaseFourSiteLightHS
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! 93B, proof of Lemma 5.4. We estimate the sum of absolute diagonal
entries in the same orthonormal basis for all the terms of (ctr:operator).
No normality or simplicity of the spectrum is used. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Paper93B.HS
open Step61.Site.Fusion.Spin.Pass
variable {ι τ γ : Type} [Fintype ι] [Fintype τ] [Fintype γ]

def total (U M : Matrix ι ι ℂ) := ∑ i, ‖(Uᴴ * M * U) i i‖

theorem add (U M N : Matrix ι ι ℂ) : total U (M+N) ≤ total U M + total U N := by
  rw [total,total,total,Matrix.mul_add,Matrix.add_mul,←sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le _ _

theorem sub (U M N : Matrix ι ι ℂ) : total U (M-N) ≤ total U M + total U N := by
  rw [total,total,total,Matrix.mul_sub,Matrix.sub_mul,←sum_add_distrib]
  exact sum_le_sum fun i _ => norm_sub_le _ _

theorem scale (U M : Matrix ι ι ℂ) (c : ℂ) : total U (c • M) = ‖c‖ * total U M := by
  simp only [total,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,norm_smul,mul_sum]

theorem square_scale (M : Matrix ι τ ℂ) (c : ℂ) : square (c • M) = ‖c‖^2 * square M := by
  simp only [square,Matrix.smul_apply,norm_smul,mul_pow,mul_sum]

theorem square_one [DecidableEq ι] : square (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  simp [square,Matrix.one_apply,apply_ite]

theorem cauchy (M : Matrix ι τ ℂ) (N : Matrix τ ι ℂ) :
    (∑ i, ‖(M*N) i i‖)^2 ≤ square M * square N := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun t : ι × τ => ‖M t.1 t.2‖)
    (fun t => ‖N t.2 t.1‖)
  simp only [Fintype.sum_prod_type] at h
  rw [square, square, sum_comm (f:=fun i j => ‖N i j‖^2)]
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun i _ => norm_nonneg ((M*N) i i)) ?_ 2) h
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_apply]
  simpa only [norm_mul] using norm_sum_le univ (fun j => M i j * N j i)

variable [DecidableEq ι] {U : Matrix ι ι ℂ}

theorem product_sq (h : U * Uᴴ = 1) (M : Matrix ι τ ℂ) (N : Matrix τ ι ℂ) :
    total U (M*N) ^ 2 ≤ square M * square N := by
  have e := cauchy (Uᴴ*M) (N*U)
  rw [square_left h,square_right h,←Matrix.mul_assoc,Matrix.mul_assoc Uᴴ M] at e
  exact e

theorem product (h : U * Uᴴ = 1) (M : Matrix ι τ ℂ) (N : Matrix τ ι ℂ) :
    2 * total U (M*N) ≤ square M + square N := by
  have e := diagonal_estimate (Uᴴ*M) (N*U)
  rw [square_left h,square_right h,←Matrix.mul_assoc,Matrix.mul_assoc Uᴴ M] at e
  exact e

theorem total_one (h : U * Uᴴ = 1) : total U 1 = Fintype.card ι := by
  simp [total,mul_eq_one_comm.mp h]

private theorem roots (f : γ → ℂ) :
    (∏ a, (X - C (f a))).roots = univ.val.map f := by
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
    roots_multiset_prod_X_sub_C (univ.val.map f)

/-- The diagonal statement of the complex Schur decomposition. -/
def HasDiagonal (M : Matrix ι ι ℂ) : Prop :=
  ∃ U : Matrix ι ι ℂ, U * Uᴴ = 1 ∧ M.charpoly = ∏ i, (X - C ((Uᴴ * M * U) i i))

theorem by_characteristic {M : Matrix ι ι ℂ} {Λ : γ → ℂ} (h : HasDiagonal M)
    (hc : M.charpoly = ∏ a, (X - C (Λ a))) :
    ∃ U : Matrix ι ι ℂ, U * Uᴴ = 1 ∧ (∑ a, ‖Λ a‖) = total U M ∧
      Fintype.card γ = Fintype.card ι := by
  obtain ⟨V,hV,hD⟩ := h
  have he := congrArg Polynomial.roots (hc.symm.trans hD)
  rw [roots,roots] at he
  refine ⟨V,hV,?_,?_⟩
  · simpa only [Multiset.map_map,Function.comp_def,Finset.sum_eq_multiset_sum,total] using
      congrArg (fun m : Multiset ℂ => (m.map (‖·‖)).sum) he
  simpa using congrArg Multiset.card he

end XXZ.Paper93B.HS
