import AFOElimRun

/-! The error after n simultaneous updates is bounded by the row sums
of runR^n. The comparison matrix is the one in ClaudeTBAGapB14. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
  [IsOrderedAddMonoid E] [NormedSpace ℝ E] [CompleteSpace E]
  {α : ℝ} {Λ : ℕ∞} {J r t j ℓ : ℕ} (R : Rows E J)

theorem diff_half {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1/2) (x y : E) :
    ‖A x - A y‖ ≤ 1/2 * ‖x-y‖ := by
  rw [← map_sub]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

variable (hL : IsLen α Λ) (hr : 1 ≤ r) (ht : r + ℓ - 1 = t)
  (hΛ : (t:ℕ∞) ≤ Λ) (hs : ∀ j, r ≤ j → j < t → ¬ (row α j).sw)
  (hq : ∀ j, r ≤ j → j ≤ t → ‖R.q j‖ ≤ mr α j)
  (hP : ‖R.P (J-t) t‖ ≤ if (row α t).sw then 1/2 else 0)
include hL hr ht hΛ hs hq hP

theorem sweep_diff (f : E) (x y : ℕ → E) (i : Fin ℓ) :
    ‖sweep R r t f x (r+i) - sweep R r t f y (r+i)‖ ≤
      ∑ k : Fin ℓ, runR α r ℓ i k * ‖x (r+k) - y (r+k)‖ := by
  have hi := i.isLt
  have ht' : ((r+ℓ-1:ℕ):ℕ∞) ≤ Λ := by rw [ht]; exact hΛ
  have hs' : ∀ j, r ≤ j → j+1 < r+ℓ → ¬ (row α j).sw := fun j hj hj' => hs j hj (by omega)
  let w := fun j => ‖x (r+j) - y (r+j)‖
  rw [runR_apply hL hr ht' hs' w i]
  unfold sweep
  rw [← map_sub, add_sub_add_comm]
  refine ((R.q (r+i)).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (hq _ (by omega) (by omega)) (norm_nonneg _)).trans ?_)
  have hm : 0 ≤ mr α (r+i) := by unfold mr; split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ hm
  conv_rhs => rw [add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hp : 1 ≤ (i:ℕ)
    · rw [ite_eq_right (show r + (i:ℕ) ≠ r by omega), ite_eq_right (show r + (i:ℕ) ≠ r by omega), ite_eq_left hp, show r + (i:ℕ) - 1 = r + ((i:ℕ)-1) by omega]
      exact diff_half (R.s_norm _) _ _
    · rw [ite_eq_right hp, ite_eq_left (show r + (i:ℕ) = r by omega), ite_eq_left (show r + (i:ℕ) = r by omega), sub_self, norm_zero]
  · by_cases hp : (i:ℕ) + 1 < ℓ
    · have hj : r + (i:ℕ) < t := by omega
      rw [ite_eq_left hp, ite_eq_left hj, ite_eq_left hj, ite_eq_right (hs _ (by omega) hj), add_zero, Nat.add_assoc]
      exact diff_half (R.s_norm _) _ _
    · have hj : r + (i:ℕ) = t := by omega
      rw [ite_eq_right hp, hj, ite_eq_right (lt_irrefl t), ite_eq_right (lt_irrefl t), zero_add]
      have hw : w i = ‖x t - y t‖ := by unfold w; rw [hj]
      rw [hw]
      by_cases hj' : (row α t).sw
      · rw [ite_eq_left hj'] at hP ⊢
        exact diff_half hP _ _
      · rw [ite_eq_right hj'] at hP ⊢
        rw [norm_le_zero_iff.1 hP]
        simp

theorem iterate_limit (f : E) {H : ℕ → E}
    (hH : ∀ j, r ≤ j → j ≤ t → H j = sweep R r t f H j) (i : Fin ℓ) :
    Tendsto (fun n => iterateRun R r t f n (r+i)) atTop (𝓝 (H (r+i))) := by
  have ht' : ((r+ℓ-1:ℕ):ℕ∞) ≤ Λ := by rw [ht]; exact hΛ
  have hs' : ∀ j, r ≤ j → j+1 < r+ℓ → ¬ (row α j).sw := fun j hj hj' => hs j hj (by omega)
  let M := ∑ k : Fin ℓ, ‖H (r+k)‖
  have hest : ∀ n : ℕ, ∀ j : Fin ℓ, ‖iterateRun R r t f n (r+j) - H (r+j)‖ ≤
      (∑ k, (runR α r ℓ ^ n) j k) * M := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [iterateRun, zero_sub, norm_neg, row_pow_zero, one_mul]
      exact Finset.single_le_sum (f := fun k : Fin ℓ => ‖H (r+k)‖) (fun k _ => norm_nonneg _) (Finset.mem_univ j)
    | succ n ih =>
      intro j
      have hj := j.isLt
      rw [iterateRun, hH (r+j) (by omega) (by omega), row_pow_succ, Finset.sum_mul]
      refine (sweep_diff R hL hr ht hΛ hs hq hP f _ H j).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih k) (runR_nonneg hL hr ht' hs' j k)
  have htend := (run_neumann hL hr ht' hs' i).1.tendsto_atTop_zero.mul_const M
  rw [zero_mul] at htend
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hest n i) htend

#print axioms diff_half
#print axioms sweep_diff
#print axioms iterate_limit
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end
