import XXZ.PhaseFourMinorLower
import Mathlib.Analysis.Complex.Basic

/-! Triangular solution of the spacing, centre and interpolation equations
of Step 68, §4.2. The block dimensions may depend on n. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {I J K : Type} {p q r : ℝ}

def triCost (I J : Type) [Fintype I] [Fintype J] (p q r : ℝ) :=
  p + q + (Fintype.card I:ℝ) * ((Fintype.card J:ℝ) * (q*r)*p)

theorem Entry.weaken {X : Matrix I J ℂ} (h : Entry X p) (h₀ : p ≤ q) :
    Entry X q := fun i j => (h i j).trans h₀

theorem lower_solve [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A A' : Matrix I I ℂ} {D D' : Matrix J J ℂ} {B : Matrix J I ℂ}
    (ha : A'*A=1) (hd : D'*D=1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : Entry A' p) (hv : Entry D' q) (hb : Entry B r) :
    ∃ F, F * fromBlocks A 0 B D = 1 ∧ Entry F (triCost I J p q r) := by
  refine ⟨fromBlocks A' 0 (-(D'*B*A')) D',?_,?_⟩
  · simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,ha,hd,zero_add,add_zero,
      Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_one,neg_add_cancel,fromBlocks_one]
  have h₁ := (hv.prod hb).prod hu
  unfold triCost
  set v : ℝ := (Fintype.card I:ℝ) * ((Fintype.card J:ℝ)*(q*r)*p)
  have hx : 0 ≤ v := by unfold v;positivity
  rintro (i | i) (j | j)
  · exact (hu i j).trans (by linarith)
  · change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero];positivity
  · change ‖(-(D'*B*A')) i j‖ ≤ _
    rw [Matrix.neg_apply,norm_neg]
    exact (h₁ i j).trans (le_add_of_nonneg_left (by positivity))
  · exact (hv i j).trans (by linarith)

theorem spacing [Fintype I] [DecidableEq I] :
    (-(1:Matrix I I ℂ))*(-1) = 1 ∧ Entry (-(1:Matrix I I ℂ)) 1 := by
  refine ⟨by simp,?_⟩
  intro i j
  simp only [Matrix.neg_apply,norm_neg,Matrix.one_apply]
  split <;> simp

theorem phase [Fintype I] [DecidableEq I] (l : I → ℂ) (hp : 0 < p)
    (hl : ∀ i, p ≤ ‖l i‖) :
    diagonal (fun i => (l i)⁻¹) * diagonal l = 1 ∧ Entry (diagonal (fun i => (l i)⁻¹)) p⁻¹ := by
  have hz (i) : l i ≠ 0 := norm_pos_iff.mp (hp.trans_le (hl i))
  refine ⟨?_,?_⟩
  · simp [diagonal_mul_diagonal,hz]
  intro i j
  simp only [diagonal_apply]
  split
  · rw [norm_inv];exact inv_anti₀ hp (hl _)
  · rw [norm_zero];positivity

end XXZ.Step70.Volume
end
