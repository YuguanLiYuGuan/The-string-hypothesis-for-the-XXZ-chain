import XXZ.PhaseThreePrepend
import XXZ.PhaseThreeAltScalar

/-! Step 61 rank, §3. Construct the diagonal action in each group of
single nodes, with zero entries on the groups with fewer single nodes.
There is no need to symmetrize in a larger number of formal variables.
An exponent zero can occur only in the last column. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed.Alternant

theorem construct (a : ℕ) (d : Fin a → ℕ) (hd : ∀ i, d i = 0 → i.val+1 = a) :
    ∃ f : Func, Hom (∑ i, d i) f ∧ (∀ s : Finset ℝ, s.card + 2 ≤ a → f s = 0) ∧
      ∀ x : Fin a → ℝ, Function.Injective x → f (univ.image x) =
        factor x * (Matrix.of fun i j => x i ^ d j).det := by
  induction a with
  | zero =>
    refine ⟨fun _ => 1,by simpa using Hom.unit,fun s h => by omega,fun x _ => ?_⟩
    simp [factor]
  | succ a ih =>
    by_cases he : d 0 = 0
    · have h := hd _ he
      have : a = 0 := by simpa using h.symm
      subst a
      refine ⟨fun _ => 1,by simpa [he] using Hom.unit,fun s h => by omega,fun x _ => ?_⟩
      simp [factor,pair,he]
    obtain ⟨f,hf,hz,ha⟩ := ih (fun i => d i.succ)
      (fun i hi => Nat.succ.inj (hd i.succ hi))
    rw [Fin.sum_univ_succ]
    refine ⟨prepend (d 0) f,hf.pre _ (Nat.pos_of_ne_zero he),?_,?_⟩
    · intro s hs
      refine sum_eq_zero fun y hy => ?_
      have := card_pos.mpr ⟨y,hy⟩
      rw [hz _ (by rw [card_erase_of_mem hy];omega),mul_zero]
    intro x hx
    rw [prepend,sum_image hx.injOn,Matrix.det_succ_column_zero,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [erase_fin hx,ha _ (hx.comp Fin.succAbove_right_injective)]
    let A := Matrix.of (fun r c : Fin (a+1) => x r ^ d c)
    change x i ^ d 0 * weight _ (x i) * (factor (x ∘ i.succAbove) *
        (A.submatrix i.succAbove Fin.succ).det) =
      _ * ((-1:ℝ)^i.val * (x i ^ d 0) * (A.submatrix i.succAbove Fin.succ).det)
    rw [← mul_assoc (factor x),← mul_assoc (factor x),mul_comm (factor x),factor_rec hx]
    ring
end XXZ.Step61.Fixed.Alternant

