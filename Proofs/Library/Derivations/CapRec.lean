import AnnalsGibbs.ClaudeTBAGapB14

/-! Lemma 4.7. The comparison functions of the run starting at r solve
the linear equations with fixed input at r and the final diagonal term.
Only the identities of the kernels and the two first-row formulas are used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
    {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw)
include h0 h hr1 hrj h2 hr

/-- On a run A_j = d_{j-1}. The intermediate factor in the two
cosh ratios cancels, including when r=1 and the source is a point mass. -/
theorem cap_prev (hlt : r < j) :
    capT α b z r j = cvE (kM (row α j).d (row α j).A) (capT α b z r (j-1)) := by
  cases j with
  | zero => omega
  | succ j =>
    have hL := isLen_len h0 h
    have hj : r ≤ j := by omega
    have hj' : 1 ≤ j := hr1.trans hj
    have hn : (j:ℕ∞) < len α := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) h2
    have hi := (hL.adm (by omega) h2).inv (j+1) le_rfl
    have hd := hL.d_pos j hj' hn
    have hs := hr j hj (Nat.lt_succ_self j)
    have hA : (row α (j+1)).A = (row α j).d := by
      rw [row_succ h, Step.next_A]
      exact max_eq_right (not_lt.1 fun hh => hs ⟨hd,hh⟩)
    have hdc : (row α (j+1)).d < (row α j).d := by
      rw [← hA]
      have := hi.c_pos
      unfold Step.d
      linarith
    have hda := (run_range h0 h hr1 hj hn.le).2
    rw [Nat.add_sub_cancel,cvE_kM_congr rfl hA]
    unfold capT
    by_cases h1 : r = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact (cvE_capE hi.d_nonneg hdc hda).symm
    · rw [ite_eq_right h1, ite_eq_right h1]
      have e : cvE (kM (row α (j+1)).d (row α j).d) * cvE (kM (row α j).d (row α r).A) =
          cvE (kM (row α (j+1)).d (row α r).A) := by
        rw [← cvE_conv]
        exact repE.cv_congr (kM_comp hi.d_nonneg hdc hda)
      rw [← e]
      rfl

theorem cap_step (hd : 0 < (row α j).d) :
    capT α b z r j =
      (if r = j then inpT h0 b z j else cvE (sM (row α j).c) (capT α b z r (j-1))) +
      cvE (dM (row α j).c (row α j).d) (capT α b z r j) := by
  rcases hrj.eq_or_lt with e|hlt
  · subst r
    rw [ite_eq_left rfl]
    exact capT_step h0 h b z hr1 h2 hd
  have hi := ((isLen_len h0 h).adm (hr1.trans hlt.le) h2).inv j le_rfl
  have ek : cvE (kM (row α j).d (row α j).A) = cvE (sM (row α j).c) +
      cvE (dM (row α j).c (row α j).d) * cvE (kM (row α j).d (row α j).A) := by
    rw [← cvE_conv, ← cvE_add]
    exact repE.cv_congr (kM_row hi hd)
  rw [ite_eq_right hlt.ne,cap_prev h0 h b z hr1 hlt.le h2 hr hlt]
  nth_rewrite 1 [ek]
  rfl

theorem cap_end (hd : (row α j).d = 0) :
    capT α b z r j =
      (2:ℝ) • (if r = j then inpT h0 b z j else cvE (sM (row α j).c) (capT α b z r (j-1))) := by
  rcases hrj.eq_or_lt with e|hlt
  · subst r
    rw [ite_eq_left rfl]
    exact capT_end h0 h b z hr1 h2 hd
  have hA : (row α j).A = (row α j).c := sub_eq_zero.1 hd
  have hc := (isLen_len h0 h).c_pos (hr1.trans hlt.le) h2
  have ek : cvE (kM 0 (row α j).c) = cvE (sM (row α j).c) + cvE (sM (row α j).c) := by
    rw [← cvE_add]
    exact repE.cv_congr (kM_zero hc)
  rw [ite_eq_right hlt.ne,cap_prev h0 h b z hr1 hlt.le h2 hr hlt,cvE_kM_congr hd hA,ek,two_smul]
  rfl

theorem cap_next (hn : (j:ℕ∞) < len α) (hs : ¬ (row α j).sw) :
    cvE (dM (row α j).c (row α j).d) (capT α b z r j) =
    cvE (sM (row α (j+1)).c) (capT α b z r (j+1)) := by
  have ht : ∀ i, r ≤ i → i < j+1 → ¬ (row α i).sw := by
    intro i hi hi'
    rcases (show i ≤ j by omega).eq_or_lt with rfl|hij
    · exact hs
    · exact hr i hi hij
  have he := cap_prev h0 h b z hr1 (Nat.le_succ_of_le hrj)
    ((isLen_len h0 h).succ_le hn) ht (Nat.lt_succ_of_le hrj)
  have ek : cvE (sM (row α (j+1)).c) * cvE (kM (row α (j+1)).d (row α (j+1)).A) =
      cvE (dM (row α j).c (row α j).d) := by
    rw [← cvE_conv]
    apply repE.cv_congr
    rw [row_succ h,next_dM]
  rw [he, Nat.succ_sub_one, ← ek]
  rfl

#print axioms cap_prev
#print axioms cap_step
#print axioms cap_end
#print axioms cap_next
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end

