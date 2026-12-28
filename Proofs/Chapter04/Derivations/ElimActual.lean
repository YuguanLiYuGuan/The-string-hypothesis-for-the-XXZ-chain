import AFOElimTable

/-! The iteration and comparison on the actual easy-plane table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
  [IsOrderedAddMonoid E] [NormedSpace ℝ E] [CompleteSpace E]
  {α : ℝ} {Λ : ℕ∞} {J r t j ℓ : ℕ} (R : Rows E J)


variable (ρ : Rep E) (a : Adm α J) {q : ℕ → ℝ →ᵇ ℝ} (hq : (tableSys a).Fill q)

/-- The factors telescope inside one run. The formula is an identity
of convolution operators on arbitrary data, including the last row. -/
theorem upper_formula (hr : 1 ≤ r) (hrj : r ≤ j) (hj : j ≤ J)
    (hseg : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) (f : E) :
    upperRun ((tableSys a).rows ρ hq) r f j = ρ.cv (kM (row α j).d (row α r).A) f := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : r = j+1
    · subst r
      rw [upper_step ((tableSys a).rows ρ hq) hr le_rfl, upper_start ((tableSys a).rows ρ hq) hr]
      rfl
    have hrj' : r ≤ j := by omega
    have h1 : 1 ≤ j := by omega
    have hj' : j < J := hj
    have hI := a.inv (j+1) hj
    have hI' := a.inv j hj'.le
    have hd := a.d_pos j h1 hj'
    have hs := hseg j hrj' (Nat.lt_succ_self j)
    have hA : (row α (j+1)).A = (row α j).d := by
      rw [row_succ a.le_half, Step.next_A]
      exact max_eq_right (not_lt.1 fun h => hs ⟨hd,h⟩)
    have hm : (row α (j+1)).d < (row α j).d := by
      rw [← hA]
      exact sub_lt_self _ hI.c_pos
    have hn : (row α j).d < (row α r).A :=
      (sub_lt_self _ hI'.c_pos).trans_le (A_anti a hrj' hj'.le)
    rw [upper_step ((tableSys a).rows ρ hq) hr hrj, Nat.add_sub_cancel,
      ih hrj' hj'.le (fun i hi hi' => hseg i hi (by omega))]
    have he : ((tableSys a).rows ρ hq).V (j+1) * ρ.cv (kM (row α j).d (row α r).A) =
        ρ.cv (kM (row α (j+1)).d (row α r).A) := by
      change ρ.cv (kM (row α (j+1)).d (row α (j+1)).A) * _ = _
      rw [← ρ.cv_conv]
      apply ρ.cv_congr
      rw [hA]
      exact kM_comp hI.d_nonneg hm hn
    rw [← he]; rfl

variable (hL : IsLen α Λ) (hJ : (J:ℕ∞) ≤ Λ)
include hL hJ

theorem end_of_run (ht : 1 ≤ t) (hj : t ≤ J) (he : (row α t).sw ∨ t = J) :
    EndEstimate ((tableSys a).rows ρ hq) α t := by
  rcases hj.eq_or_lt with h|h
  · subst t; exact table_end ρ a hq
  · obtain ⟨hw,hv⟩ := table_compare ρ a hq hL hJ (r := t+1) (by omega) h
    have hs := he.resolve_right h.ne
    exact end_switch ((tableSys a).rows ρ hq) ht h hs hs hw hv

/-- The simultaneous iteration has the exact response W at the first
row and is bounded by the stated cosh-ratio kernel throughout the run. -/
theorem table_limit (hr : 1 ≤ r) (ht : r ≤ t) (hj : t ≤ J)
    (hseg : ∀ j, r ≤ j → j < t → ¬ (row α j).sw) (he : (row α t).sw ∨ t = J)
    {f : E} (hf : 0 ≤ f) :
    ∃ H : ℕ → E, H r = ((tableSys a).rows ρ hq).W (J-r) r f ∧
      ∀ j, r ≤ j → j ≤ t → Tendsto (fun n => iterateRun ((tableSys a).rows ρ hq) r t f n j) atTop (𝓝 (H j)) ∧
        0 ≤ H j ∧ H j ≤ ρ.cv (kM (row α j).d (row α r).A) f := by
  have hp := end_of_run ρ a hq hL hJ (hr.trans ht) hj he
  obtain ⟨H,h0,hl⟩ := limit_on_run ((tableSys a).rows ρ hq) hL hJ (fun _ => Iff.rfl) (fill_norm ρ a hq) hr ht hj hseg hp hf
  refine ⟨H,h0,fun j h1 h2 => ?_⟩
  rw [← upper_formula ρ a hq hr h1 (h2.trans hj) (fun i hi hi' => hseg i hi (hi'.trans_le h2)) f]
  exact hl j h1 h2

#print axioms upper_formula
#print axioms end_of_run
#print axioms table_limit
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end
