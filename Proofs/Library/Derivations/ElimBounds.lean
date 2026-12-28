import AFOElimRun

/-! For arbitrary prescribed data the comparison vector is the product
of the consecutive V operators from the beginning of the run. -/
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

/-- The successive upper functions for boundary input f. -/
def upperRun (r : ℕ) (f : E) : ℕ → E
  | 0 => f
  | j+1 => if r ≤ j+1 then R.V (j+1) (upperRun r f j) else f

theorem upper_start (hr : 1 ≤ r) (f : E) : upperRun R r f (r-1) = f := by
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.add_sub_cancel]
    cases r with
    | zero => rfl
    | succ r => rw [upperRun, ite_eq_right (by omega)]

theorem upper_step (hr : 1 ≤ r) (hj : r ≤ j) (f : E) :
    upperRun R r f j = R.V j (upperRun R r f (j-1)) := by
  cases j with
  | zero => omega
  | succ j => rw [upperRun, ite_eq_left hj, Nat.add_sub_cancel]

theorem upper_nonneg {f : E} (hf : 0 ≤ f) (j : ℕ) : 0 ≤ upperRun R r f j := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [upperRun]
    split
    · exact R.V_pos _ _ ih
    · exact hf

/-- A positive last term dominated by D gives a supersolution at a
nonterminal row, before any comparison of W with V. -/
theorem super_of_D (hj : 1 ≤ j) (hJ : j < J) {P : E →L[ℝ] E} (hp : Pos P) (hd : Pos (R.D j - P))
    (g : E) (hg : 0 ≤ g) : R.q j (R.s j g + P (R.V j g)) ≤ R.V j g := by
  have hv := R.V_pos j g hg
  have h₁ := Pos.apply_le (R.q_le j hj hJ) (add_nonneg (R.s_pos j _ hg) (hp _ hv))
  have h₂ : R.V j g = R.s j g + R.D j (R.V j g) :=
    congrArg (fun B : E →L[ℝ] E => B g) (R.step j hj hJ)
  exact h₁.trans ((add_le_add le_rfl (Pos.apply_le hd hv)).trans h₂.ge)

variable (hr : 1 ≤ r) (ht : r ≤ t) (hJ : t ≤ J) (hp : Pos (R.P (J-t) t))
  (hv : ∀ g : E, 0 ≤ g → R.q t (R.s t g + R.P (J-t) t (R.V t g)) ≤ R.V t g)
include hr ht hJ hp hv

theorem iterate_bounds {f : E} (hf : 0 ≤ f) (n : ℕ) :
    ∀ j, r ≤ j → j ≤ t → 0 ≤ iterateRun R r t f n j ∧
      iterateRun R r t f n j ≤ upperRun R r f j := by
  induction n with
  | zero => exact fun j _ _ => ⟨le_rfl, upper_nonneg R hf j⟩
  | succ n ih =>
    intro j hj hj'
    let x := iterateRun R r t f n
    let m := upperRun R r f
    have e1 : 0 ≤ (if j = r then f else x (j-1)) ∧
        (if j = r then f else x (j-1)) ≤ m (j-1) := by
      by_cases he : j = r
      · subst j; rw [ite_eq_left rfl]; exact ⟨hf, (upper_start R hr f).ge⟩
      · rw [ite_eq_right he]; exact ih _ (by omega) (by omega)
    have h1 := R.s_pos j _ e1.1
    have h2 := (R.s_pos j).mono e1.2
    rw [iterateRun, sweep]
    by_cases hjt : j < t
    · rw [ite_eq_left hjt]
      obtain ⟨hx,hm⟩ := ih (j+1) (by omega) hjt
      refine ⟨R.q_pos _ _ (add_nonneg h1 (R.s_pos _ _ hx)), ?_⟩
      refine ((R.q_pos j).mono (add_le_add h2 ((R.s_pos _).mono hm))).trans ?_
      have h3 : upperRun R r f (j+1) = R.V (j+1) (upperRun R r f j) := by
        simpa only [Nat.add_sub_cancel] using upper_step R hr (show r ≤ j+1 by omega) f
      rw [h3, upper_step R hr hj f]
      exact super_of_D R (by omega) (by omega : j < J) (R.D_pos j)
        (by rw [sub_self]; exact Pos.zero) _ (upper_nonneg R hf _)
    · have htj : t = j := by omega
      subst t
      rw [ite_eq_right (lt_irrefl _)]
      obtain ⟨hx,hm⟩ := ih j hj le_rfl
      refine ⟨R.q_pos _ _ (add_nonneg h1 (hp _ hx)), ?_⟩
      refine ((R.q_pos j).mono (add_le_add h2 (hp.mono hm))).trans ?_
      rw [upper_step R hr hj f]
      exact hv _ (upper_nonneg R hf _)

#print axioms upper_start
#print axioms upper_step
#print axioms upper_nonneg
#print axioms super_of_D
#print axioms iterate_bounds
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end
