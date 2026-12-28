import XXZ.PhaseFourMinorTri

/-! Inverse of the difference block within each string (Step 70, (9)). -/
noncomputable section
open Matrix Finset
namespace XXZ.Step70.Volume
variable {I : Type} [DecidableEq I] [Fintype I] (d : I → ℕ)
abbrev Mark (d : I → ℕ) := Σ i, Fin (d i)

def precede : Matrix (Mark d) (Mark d) ℂ :=
  of fun x y => if x.1=y.1 ∧ x.2.val=y.2.val+1 then 1 else 0

def collect : Matrix (Mark d) (Mark d) ℂ :=
  of fun x y => if x.1=y.1 ∧ y.2.val≤x.2.val then 1 else 0

theorem recover_chain : collect d * (1-precede d) = 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext x y
  have h : (collect d * precede d) x y =
      if x.1=y.1 ∧ y.2.val<x.2.val then 1 else 0 := by
    rw [Matrix.mul_apply]
    split
    next h =>
      rcases x with ⟨i,x⟩
      rcases y with ⟨j,y⟩
      change i=j ∧ y.val < x.val at h
      obtain ⟨rfl,h⟩ := h
      let z : Mark d := ⟨i,⟨y.val+1,by omega⟩⟩
      rw [sum_eq_single_of_mem z (mem_univ _)]
      · simp [z,collect,precede,show y.val+1 ≤ x.val by omega]
      rintro ⟨k,t⟩ _ ht
      rw [precede,of_apply,ite_eq_right,mul_zero]
      rintro ⟨hki,he⟩
      change k=i at hki
      subst k
      exact ht (by unfold z;congr 1;exact Fin.ext he)
    next h =>
      refine sum_eq_zero fun z _ => ?_
      rw [collect,precede,of_apply,of_apply]
      split
      next hz =>
        rw [ite_eq_right, mul_zero]
        exact fun ht => h ⟨hz.1.trans ht.1, by omega⟩
      next => exact zero_mul _
  rw [Matrix.sub_apply,h,collect,of_apply,Matrix.one_apply]
  by_cases he : x=y
  · subst y; simp
  have hh : ¬(x.1=y.1 ∧ y.2.val=x.2.val) := by
    rcases x with ⟨i,x⟩;rcases y with ⟨j,y⟩
    rintro ⟨h₁,h₂⟩
    change i=j at h₁
    subst j
    exact he (by congr 1; exact Fin.ext h₂.symm)
  rw [ite_eq_right he]
  have hi : (x.1=y.1 ∧ y.2.val≤x.2.val) ↔ (x.1=y.1 ∧ y.2.val<x.2.val) :=
    ⟨fun h₁ => ⟨h₁.1,lt_of_le_of_ne h₁.2 (fun e => hh ⟨h₁.1,e⟩)⟩,
      fun h₁ => ⟨h₁.1,h₁.2.le⟩⟩
  simp only [hi, sub_self]

omit [Fintype I] in
theorem collect_bound : Entry (collect d) 1 := by
  intro i j
  rw [collect,of_apply]
  split <;> simp

end XXZ.Step70.Volume
end
