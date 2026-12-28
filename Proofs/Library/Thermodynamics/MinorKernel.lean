import XXZ.PhaseFourMinorGram
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A normal vector to fewer columns than ambient coordinates. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {N m : Type} [Fintype m] [Fintype N]

theorem col_norm (v : N → ℂ) :
    ∑ i, star (v i) * v i = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [←Complex.normSq_eq_norm_sq,Complex.star_def,mul_comm,Complex.mul_conj]

theorem perpendicular (A : Matrix N m ℂ) (h : Fintype.card m < Fintype.card N) :
    ∃ v : N → ℂ, Aᴴ *ᵥ v = 0 ∧ ∑ i, star (v i)*v i = 1 := by
  classical
  have hn : ¬Function.Injective (Aᴴ).mulVecLin := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi] at hh
    exact not_le.mpr h hh
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp hn
  let w := x-y
  have hw : Aᴴ *ᵥ w = 0 := by
    change (Aᴴ).mulVecLin (x-y) = 0
    rw [map_sub,hxy,sub_self]
  let r := ∑ i, ‖w i‖^2
  have hr : 0 < r := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hwi : w i ≠ 0 := sub_ne_zero.mpr hi
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,by positivity⟩
  let c := ((Real.sqrt r : ℝ):ℂ)⁻¹
  refine ⟨c • w,?_,?_⟩
  · rw [Matrix.mulVec_smul,hw,smul_zero]
  rw [col_norm]
  have he : (∑ i, ‖(c • w) i‖^2) = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,←mul_sum]
    change ‖c‖^2*r=1
    simp only [c,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt hr.le,inv_mul_cancel₀ hr.ne']
  rw [he,Complex.ofReal_one]

end XXZ.Step70.Volume
end

