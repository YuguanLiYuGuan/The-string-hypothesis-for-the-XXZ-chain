import XXZ.PhaseThreeNearLocal

/-! Step 64, local §2, the second inequality in (3). A lower bound
for the root-to-node distances is a separate input. -/

noncomputable section
open Finset
namespace XXZ.Arithmetic.Near

def count (n : ℕ) (S : Finset ℝ) (r : ℝ) : ℕ :=
  ((zeros n).filter (fun z => ∃ x ∈ S, ‖(x:ℂ)-z‖ < r)).card

private theorem sum_kernel_le (S : Finset ℝ) (z : ℂ) {r K : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hK : 0 ≤ K)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r ≤ |x-y|)
    (hd : ∀ x ∈ S, Real.exp (-K) ≤ ‖(x:ℂ)-z‖) :
    (∑ x ∈ S, kernel x r z) ≤ if ∃ x ∈ S, ‖(x:ℂ)-z‖ < r then K else 0 := by
  have hzero (x : ℝ) (hx : r ≤ ‖(x:ℂ)-z‖) : kernel x r z = 0 := by
    rw [kernel,Real.posLog_eq_zero_iff,abs_of_nonneg (by positivity),
      div_le_iff₀ (hr.trans_le hx),one_mul]
    exact hx
  split
  · rename_i h
    obtain ⟨x,hx,h⟩ := h
    rw [sum_eq_single_of_mem x hx]
    · have hd' := hd x hx
      have hp := (Real.exp_pos _).trans_le hd'
      rw [kernel,Real.posLog_apply,Real.log_div hr.ne' hp.ne']
      apply max_le hK
      have ht := Real.log_le_log (Real.exp_pos _) hd'
      rw [Real.log_exp] at ht
      linarith [Real.log_nonpos hr.le hr']
    · intro y hy hne
      apply hzero
      have ha := hs x hx y hy hne.symm
      have hb := norm_add_le ((x:ℂ)-z) (z-(y:ℂ))
      rw [sub_add_sub_cancel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        norm_sub_rev z] at hb
      linarith
  · rename_i h
    exact le_of_eq (sum_eq_zero fun x hx => hzero x (le_of_not_gt fun h' => h ⟨x,hx,h'⟩))

/-- The sum of the disk averages is bounded by K times the total
multiplicity of the nearby roots, divided by W. -/
theorem sum_le_count (n : ℕ) (S : Finset ℝ) {r K : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hK : 0 ≤ K)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r ≤ |x-y|)
    (hd : ∀ z ∈ zeros n, ∀ x ∈ S, Real.exp (-K) ≤ ‖(x:ℂ)-z‖) :
    (∑ x ∈ S, I n x r) ≤ K * count n S r / W n := by
  unfold I count
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by unfold W Step33.dimR; positivity)
  generalize zeros n = s at hd ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have ht := sum_kernel_le S z hr hr' hK hs (hd z (Multiset.mem_cons_self _ _))
    have hi := ih (fun w hw => hd w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons,Multiset.sum_cons,sum_add_distrib]
    by_cases h : ∃ x ∈ S, ‖(x:ℂ)-z‖ < r
    · rw [ite_eq_left h] at ht
      simp only [Multiset.filter_cons,h,ite_true,Multiset.card_add,Multiset.card_singleton,Nat.cast_add,Nat.cast_one]
      linarith
    · rw [ite_eq_right h] at ht
      simp only [Multiset.filter_cons,h,ite_false,Multiset.zero_add]
      linarith

end XXZ.Arithmetic.Near
