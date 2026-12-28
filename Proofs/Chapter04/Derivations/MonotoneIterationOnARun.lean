import AFOElimActual

/-! Step 2 for the effective diagonal and the fillings of the density equations. -/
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

/-- The effective operator at a switch is between zero and convolution
by the diagonal kernel of that row. -/
theorem switch_diagonal (hL : IsLen α Λ) (hJ : (J:ℕ∞) ≤ Λ)
    (hj : 1 ≤ j) (hlt : j < J) (hs : (row α j).sw) :
    Pos (((tableSys a).rows ρ hq).P (J-j) j) ∧
    Pos (ρ.cv (dM (row α j).c (row α j).d) - ((tableSys a).rows ρ hq).P (J-j) j) := by
  let S := (tableSys a).rows ρ hq
  change Pos (S.P (J-j) j) ∧ Pos (ρ.cv _ - S.P (J-j) j)
  have hd : S.D j = ρ.cv (dM (row α j).c (row α j).d) := by
    change ρ.cv (sM (row α (j+1)).c) * ρ.cv (kM (row α (j+1)).d (row α (j+1)).A) = _
    rw [← ρ.cv_conv]
    apply ρ.cv_congr
    rw [row_succ a.le_half]
    exact next_dM _
  obtain ⟨hw,hv⟩ := table_compare ρ a hq hL hJ (r := j+1) (by omega) hlt
  have hp := end_switch S hj hlt hs hs hw hv
  refine ⟨hp.pos, ?_⟩
  rw [← hd, show J-j = J-(j+1)+1 by omega, S.P_succ, ite_eq_left (show S.sw j from hs), sub_sub_cancel]
  exact (S.s_pos _).mul hw

theorem iterate_increasing (hr : 1 ≤ r) (ht : r ≤ t) (hj : t ≤ J)
    (hp : EndEstimate R α t) {f : E} (hf : 0 ≤ f) (n : ℕ) :
    ∀ j, r ≤ j → j ≤ t → iterateRun R r t f n j ≤ iterateRun R r t f (n+1) j := by
  induction n with
  | zero => exact fun j h1 h2 => (iterate_bounds R hr ht hj hp.pos hp.upper hf 1 j h1 h2).1
  | succ n ih =>
    intro j h1 h2
    change sweep R r t f (iterateRun R r t f n) j ≤ sweep R r t f (iterateRun R r t f (n+1)) j
    unfold sweep
    apply (R.q_pos j).mono
    apply add_le_add
    · apply (R.s_pos j).mono
      split
      · exact le_rfl
      · exact ih _ (by omega) (by omega)
    · split
      · exact (R.s_pos _).mono (ih _ (by omega) (by omega))
      · exact hp.pos.mono (ih t ht le_rfl)

/-- The rows for the actual derivative of the nonlinearity. -/
def responseRows (h : Complete α J) (b z : ℝ) : Rows BInt J :=
  (tableSys h.toAdm).rows repE ((tableSys h.toAdm).dq_fill (srcE h.pos) (ampl α b,z))

/-- The first component converges to W f. The comparison holds on all
nonnegative inputs, with c_* written as the length times c plus d. -/
theorem actual (h : Complete α J) (b z : ℝ) (hr : 1 ≤ r) (ht : r ≤ t) (hj : t ≤ J)
    (hseg : ∀ j, r ≤ j → j < t → ¬ (row α j).sw) (he : (row α t).sw ∨ t = J)
    {f : BInt} (hf : 0 ≤ f) :
    Monotone (fun n => iterateRun (responseRows h b z) r t f n r) ∧
    Tendsto (fun n => iterateRun (responseRows h b z) r t f n r) atTop
      (𝓝 ((responseRows h b z).W (J-r) r f)) ∧
    0 ≤ cvE (sM (row α r).c) ((responseRows h b z).W (J-r) r f) ∧
    cvE (sM (row α r).c) ((responseRows h b z).W (J-r) r f) ≤
      cvE (dM ((t-r+1 : ℝ) * (row α r).c + (row α t).d) (row α r).c) f := by
  let hq := (tableSys h.toAdm).dq_fill (srcE h.pos) (ampl α b,z)
  obtain ⟨H,hH,hl⟩ := table_limit repE h.toAdm hq h.isLen le_rfl hr ht hj hseg he hf
  have hp := end_of_run repE h.toAdm hq h.isLen le_rfl (hr.trans ht) hj he
  have e : (row α r).A = (t-r+1 : ℝ) * (row α r).c + (row α t).d := by
    rw [(run_step h.le_half ht (fun i _ hi => h.toAdm.d_pos' (hi.trans_le hj)) hseg).2]
    ring
  rw [← e]
  refine ⟨monotone_nat_of_le_succ (fun n =>
    iterate_increasing (responseRows h b z) hr ht hj hp hf n r le_rfl ht), ?_,
    table_sW repE h.toAdm hq h.isLen le_rfl hr (ht.trans hj) hf⟩
  have hi := (hl r le_rfl ht).1
  rw [hH] at hi
  exact hi

#print axioms switch_diagonal
#print axioms iterate_increasing
#print axioms actual
end XXZ.AnnalsGibbs.TBA.Plane.Direct
end
