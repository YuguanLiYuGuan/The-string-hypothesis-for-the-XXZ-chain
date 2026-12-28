import AFOElimInduction

/-! End of the elimination for either a complete or truncated table. -/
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

theorem fill_norm (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ J) :
    ‖((tableSys a).rows ρ hq).q j‖ ≤ mr α j := by
  refine ρ.mu_norm (hq.nonneg j) ?_
  by_cases hd : (row α j).d = 0
  · rw [mr, ite_eq_left hd]
    exact hq.le_two j
  · rw [mr, ite_eq_right hd]
    exact hq.le_one j (h2.eq_or_lt.elim (fun e => Or.inr (by subst j; exact hd)) Or.inl)

/-- Terminal boundary (P = 0) or a finite cut (P may contain dM).
This uses the two last-row kernel identities of the table directly. -/
theorem table_end : EndEstimate ((tableSys a).rows ρ hq) α J := by
  let S := tableSys a
  have he : ((tableSys a).rows ρ hq).P (J-J) J = ρ.cv S.P := by rw [Nat.sub_self]; rfl
  refine ⟨by rw [he]; exact ρ.cv_pos _, ?_, ?_⟩
  · rw [he]
    by_cases hs : (row α J).sw
    · rw [ite_eq_left hs]
      exact S.P_norm ρ (show ¬ (row α J).d = 0 from hs.1.ne')
    · have h0 : S.P = 0 := ite_eq_right hs
      rw [ite_eq_right hs, ρ.cv_eq_zero h0, norm_zero]
  intro g hg
  rw [he]
  change ρ.mu (q J) (ρ.cv (S.s J) g + ρ.cv S.P (ρ.cv (S.V J) g)) ≤ ρ.cv (S.V J) g
  by_cases hd : S.two
  · have hz := ρ.cv_eq_zero (S.last_two hd).1
    rw [hz, zero_apply, add_zero, ρ.cv_congr (S.last_two hd).2, ρ.cv_add,
      add_apply, ← two_smul ℝ]
    exact Pos.apply_le (ρ.mu_le (hq.le_two J)) (ρ.cv_pos _ _ hg)
  · have h1 := ρ.mu_le (hq.le_one J (Or.inr hd))
    rw [one_smul] at h1
    have h2 : ρ.cv (S.V J) = ρ.cv (S.s J) + ρ.cv (S.P + S.P') * ρ.cv (S.V J) := by
      nth_rewrite 1 [ρ.cv_congr (S.last_one hd).2]
      rw [ρ.cv_add, ρ.cv_conv]
    have h3 : Pos (ρ.cv (S.P + S.P') - ρ.cv S.P) := by
      rw [ρ.cv_add, add_sub_cancel_left]; exact ρ.cv_pos _
    have hv := ρ.cv_pos (S.V J) _ hg
    refine (Pos.apply_le h1 (add_nonneg (ρ.cv_pos _ _ hg) (ρ.cv_pos _ _ hv))).trans ?_
    exact (add_le_add le_rfl (Pos.apply_le h3 hv)).trans (congrArg (fun B : E →L[ℝ] E => B g) h2).ge

/-- kM represents the cosh ratio C_(A-c) / C_A. Multiplying it
by sM gives dM A c exactly. -/
theorem table_product (_hr : 1 ≤ r) (hrJ : r ≤ J) :
    ((tableSys a).rows ρ hq).s r * ((tableSys a).rows ρ hq).V r = ρ.cv (dM (row α r).A (row α r).c) := by
  have hd := (a.inv r hrJ).d_nonneg
  have hle : (row α r).c ≤ (row α r).A := sub_nonneg.1 hd
  change ρ.cv (sM (row α r).c) * ρ.cv (kM (row α r).d (row α r).A) = _
  rw [← ρ.cv_conv]
  apply ρ.cv_congr
  rw [dM, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]
  rfl

variable (hL : IsLen α Λ) (hJ : (J:ℕ∞) ≤ Λ)
include hL hJ

theorem table_compare (hr : 1 ≤ r) (hrJ : r ≤ J) :
    Pos (((tableSys a).rows ρ hq).W (J-r) r) ∧ Pos (((tableSys a).rows ρ hq).V r - ((tableSys a).rows ρ hq).W (J-r) r) :=
  compare_runs ((tableSys a).rows ρ hq) hL hJ (fun _ => Iff.rfl) (fill_norm ρ a hq) (table_end ρ a hq) (J-r) r hr (by omega)

theorem table_sW (hr : 1 ≤ r) (hrJ : r ≤ J) {f : E} (hf : 0 ≤ f) :
    0 ≤ ρ.cv (sM (row α r).c) (((tableSys a).rows ρ hq).W (J-r) r f) ∧
      ρ.cv (sM (row α r).c) (((tableSys a).rows ρ hq).W (J-r) r f) ≤ ρ.cv (dM (row α r).A (row α r).c) f := by
  obtain ⟨hw,hv⟩ := table_compare ρ a hq hL hJ hr hrJ
  rw [← table_product ρ a hq hr hrJ]
  exact ⟨((tableSys a).rows ρ hq).s_pos _ _ (hw _ hf), (((tableSys a).rows ρ hq).s_pos r).mono (Pos.apply_le hv hf)⟩

#print axioms fill_norm
#print axioms table_end
#print axioms table_product
#print axioms table_compare
#print axioms table_sW
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end
