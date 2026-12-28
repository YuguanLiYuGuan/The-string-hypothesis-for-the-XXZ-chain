import XXZ.PhaseFourMinorCover
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Finite sums of sampled kernels, with separate row and column factors. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume.Series
variable {I J T : Type} {A B : Matrix I J ℂ} {r m : ℕ} {s t e f : ℝ}

theorem Decomp.add (ha : Decomp A r s t e) (hb : Decomp B m s t f) :
    Decomp (A+B) (r+m) s t (e+f) := by
  obtain ⟨U,V,hu,hv,h₁⟩ := ha
  obtain ⟨W,Z,hw,hz,h₂⟩ := hb
  apply permute (by simp) (fromCols U W) (fromRows V Z)
  · rintro i (j|j)
    · exact hu i j
    · exact hw i j
  · rintro (i|i) j
    · exact hv i j
    · exact hz i j
  rw [fromCols_mul_fromRows,add_sub_add_comm]
  intro i j
  rw [Matrix.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h₁ i j) (h₂ i j))

theorem Decomp.sum (S : Finset T) (F : T → Matrix I J ℂ)
    (h : ∀ i ∈ S, Decomp (F i) r s t e) :
    Decomp (∑ i ∈ S, F i) (S.card*r) s t (S.card * e) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul,Nat.cast_zero,zero_mul,Finset.sum_empty]
    refine ⟨0,0,?_,?_,?_⟩
    · intro i j;exact Fin.elim0 j
    · intro i;exact Fin.elim0 i
    · intro i j;simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,add_mul,one_mul,one_mul,add_comm (S.card*r),add_comm ((S.card:ℝ)*e)]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Decomp.left (ha : Decomp A r s t e) (b : I → ℂ) (h : ∀ i, ‖b i‖ ≤ 1) :
    Decomp (of (fun i j => b i * A i j)) r s t e := by
  obtain ⟨U,V,hu,hv,h₁⟩ := ha
  refine ⟨of (fun i k => b i * U i k),V,?_,hv,?_⟩
  · intro i j
    rw [of_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (hu i j)
  intro i j
  simp only [Matrix.sub_apply,of_apply,Matrix.mul_apply,mul_assoc,←Finset.mul_sum,←mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (h₁ i j)

end XXZ.Step70.Volume.Series
end

