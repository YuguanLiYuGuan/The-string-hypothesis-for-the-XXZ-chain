import AnnalsGibbs.ClaudeTBAGapB14

/-! Section 4.7, Step 2. Simultaneous updates on rows r through t.
The only eliminated part is to the right of t. -/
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

/-- One simultaneous update, with prescribed left input and
effective operator P at the right end. -/
def sweep (r t : ℕ) (f : E) (x : ℕ → E) (j : ℕ) : E :=
  R.q j (R.s j (if j = r then f else x (j-1)) +
    if j < t then R.s (j+1) (x (j+1)) else R.P (J-t) t (x t))

def iterateRun (r t : ℕ) (f : E) : ℕ → ℕ → E
  | 0 => fun _ => 0
  | n+1 => sweep R r t f (iterateRun r t f n)

/-- The zero-source equations on an entire suffix have a solution for every boundary value.
The old row reduction is used only for the response and the exact equations. -/
theorem fixed_run (hr : 1 ≤ r) (ht : r ≤ t) (hJ : t ≤ J)
    (hs : ∀ j, r ≤ j → j < t → ¬ R.sw j) (f : E) :
    ∃ H : ℕ → E, H r = R.W (J-r) r f ∧
      ∀ j, r ≤ j → j ≤ t → H j = sweep R r t f H j := by
  obtain ⟨H,hf,hH⟩ := R.exists_from (fun _ => 0) (J-r) r hr (by omega) f
  have reduce0 : ∀ j, r ≤ j → j ≤ J → H j = R.W (J-j) j (H (j-1)) := by
    intro j hj hj'
    rw [R.reduce (g := fun _ => 0) (J-j) j (by omega) (by omega) (fun i hi => hH i (by omega)),
      R.G_eq_zero _ _ (fun _ _ => rfl), add_zero]
  refine ⟨H, by rw [reduce0 r le_rfl (by omega), hf], ?_⟩
  intro j hj hj'
  have hb : (if j = r then f else H (j-1)) = H (j-1) := by
    split
    · subst j; exact hf.symm
    · rfl
  have ha := hH j hj (by omega)
  rw [zero_add] at ha
  unfold sweep
  rw [hb]
  refine ha.trans (congrArg (R.q j) ?_)
  rcases hj'.eq_or_lt with rfl|hjt
  · rw [ite_eq_right (lt_irrefl _)]
    rcases hJ.eq_or_lt with rfl|hjJ
    · rw [Rows.cpl, ite_eq_left rfl, Nat.sub_self]; rfl
    · let k := J-(j+1)
      have hnext : H (j+1) = R.W k (j+1) (H j) + R.G (fun _ => 0) k (j+1) := by
        rw [R.G_eq_zero _ _ (fun _ _ => rfl), add_zero]
        simpa only [Nat.add_sub_cancel] using reduce0 (j+1) (by omega) (by omega)
      rw [R.cpl_eq hjJ hnext, R.G_eq_zero _ _ (fun _ _ => rfl), map_zero, neg_zero, ite_self,
        add_zero, show J-j = k+1 by unfold k; omega]
  · rw [Rows.cpl, ite_eq_right (show j ≠ J by omega), ite_eq_right (hs j hj hjt), ite_eq_left hjt]

#print axioms fixed_run
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end
