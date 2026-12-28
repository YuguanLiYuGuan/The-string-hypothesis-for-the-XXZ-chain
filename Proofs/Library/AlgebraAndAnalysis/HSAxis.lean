import XXZ.Paper93BHSFill

/-! The meromorphic readout is regular off the imaginary axis. On
that axis the first coefficient bound has no small divisor. It holds
on a punctured interval even at the isotropic endpoints. -/
noncomputable section
open Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS
open Step33 Step37 Step37.FcWronskian Step61.Site Step65.Det Step65.Station

variable {n : ℕ} {P : Formula n} {θ : FcSite n} {α : ℂ}

def first (P : Formula n) (θ : FcSite n) (j : Fin n) (z : ℂ) : FcMat n :=
  fun s t => fill (fun w => recovered P (w,θ) (.inl j) s t) z

theorem first_germ (P : Formula n) (θ : FcSite n) (j : Fin n) (α : ℂ) :
    (fun z => recovered P (z,θ) (.inl j)) =ᶠ[𝓝[≠] α] first P θ j := by
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr fun t =>
    fill_germ (applied_entries (P (.inl j)) θ s t α)] with z hz
  exact Matrix.ext hz

theorem first_eq (he : Eligible P α θ) (j : Fin n) :
    first P θ j α = recovered P (α,θ) (.inl j) := by
  apply Matrix.ext
  intro s t
  exact fill_eq (analytic_entry (he.2 (.inl j)) s t).continuousAt

theorem first_near (hn : 0 < n) (hP : UnscaledRead P) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, z.re = 0 → ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ∀ (j : Fin n) s t, ‖recovered P (z,θ) (.inl j) s t‖ ≤ Real.exp (200*n) := by
  have hb : ∀ᶠ z in 𝓝[≠] α, ‖z-α‖ < 1 := by
    have hh : ∀ᶠ z in 𝓝 α, z ∈ Metric.ball α 1 := Metric.ball_mem_nhds α zero_lt_one
    simpa [Metric.mem_ball,dist_eq_norm] using hh.filter_mono nhdsWithin_le_nhds
  filter_upwards [gap_event n α,all_sites_event P α,hb,self_mem_nhdsWithin]
    with z hg he hz hne hi θ hθ j s t
  have hp : 0 < ‖z-α‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact ((Fusion.hierarchy hi (he θ).1 hθ).measured hn hP (he θ) hi hθ).first_entry
    hn hi (he θ).1 hp (by linarith) hg j s t

theorem first_axis (hn : 0 < n) (hP : UnscaledRead P) (hi : α.re = 0)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : Fin n) :
    AnalyticAt ℂ (first P θ j) α ∧
    (∀ s t, ‖first P θ j α s t‖ ≤ Real.exp (200*n)) ∧
    ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (first P θ j α)‖ ≤ Real.exp (208*n) := by
  have h (s t : Word n) := fill_axis (applied_entries (P (.inl j)) θ s t α) hi
    ((first_near hn hP α).mono fun _ hz h => hz h θ hθ j s t)
  have hb : ∀ s t, ‖first P θ j α s t‖ ≤ Real.exp (200*n) := fun s t => (h s t).2.2
  refine ⟨Bethe.matrix_analyticAt_of_entries (fun s t => (h s t).1),hb,?_⟩
  refine (op_le (by positivity) hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (dim_exp n) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

theorem off_axis (n : ℕ) (h : α.re ≠ 0) : Pivots n α := by
  have hs {u : ℂ} (hu : u.re ≠ 0) : sinh u ≠ 0 := by
    rcases hu.lt_or_gt with h|h
    · simpa using Step60.Fusion.sinh_right (v:=-u) (by simpa)
    exact Step60.Fusion.sinh_right h
  refine ⟨hs h,fun k hk _ => hs ?_⟩
  simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)) h

theorem first_entire (hn : 0 < n) (hP : UnscaledRead P)
    (he : ∀ z, sinh z ≠ 0 → (∀ k : Fin n, pivot k z ≠ 0) → ∀ θ, Eligible P z θ)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : Fin n) :
    AnalyticOnNhd ℂ (first P θ j) Set.univ := by
  intro z _
  by_cases hi : z.re = 0
  · exact (first_axis hn hP hi hθ j).1
  have hp := off_axis n hi
  have ha := he z hp.sinh_ne (pivot_all hp) θ
  exact Bethe.matrix_analyticAt_of_entries fun s t =>
    fill_regular (analytic_entry (ha.2 (.inl j)) s t)

theorem actual (hn : 0 < n) :
    ∃ P : Formula n, UnscaledRead P ∧
      (∀ z, Pivots n z → ∀ θ, Eligible P z θ) ∧
      ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j : Fin n,
        AnalyticOnNhd ℂ (first P θ j) Set.univ ∧
        (∀ z, Eligible P z θ → first P θ j z = recovered P (z,θ) (.inl j)) ∧
        (∀ z : ℂ, z.re = 0 → ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (first P θ j z)‖ ≤
          Real.exp (208*n)) := by
  obtain ⟨P,hP,he⟩ := regular_read n
  exact ⟨P,hP,fun z hz => he z hz.sinh_ne (pivot_all hz),
    fun _ hθ j => ⟨first_entire hn hP he hθ j,fun _ h => first_eq h j,
      fun _ hi => (first_axis hn hP hi hθ j).2.2⟩⟩

end XXZ.Paper93B.HS
end
