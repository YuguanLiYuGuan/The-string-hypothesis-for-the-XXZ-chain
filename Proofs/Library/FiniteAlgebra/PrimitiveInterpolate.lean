import XXZ.PhaseThreePrimitiveExtract
import XXZ.PhaseThreeNodes

/-! Step 26 §3, interpolation at fixed generic points. Adapted from
Step37.Reduce.nodes_limit. The polynomial degree need only be bounded
at the fixed system size, and the points are chosen after this bound. -/

noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {S : Set ℂ} {d : ℕ} {P : ℕ → ℂ[X]} {Q : ℂ[X]}

theorem interp_limit (hS : S.Infinite)
    (hd : ∀ᶠ i in atTop, (P i).natDegree ≤ d)
    (ht : ∀ z ∈ S, Tendsto (fun i => (P i).eval z) atTop (𝓝 (Q.eval z))) (k : ℕ) :
    Tendsto (fun i => (P i).coeff k) atTop (𝓝 (Q.coeff k)) := by
  classical
  obtain ⟨I,hs,hI⟩ := hS.exists_subset_card_eq (d + Q.natDegree + 1)
  have eq (R : ℂ[X]) (hR : R.natDegree ≤ d + Q.natDegree) :
      R = Lagrange.interpolate I id (fun x => R.eval x) := by
    apply Lagrange.eq_interpolate (Set.injOn_id _)
    rw [hI]
    by_cases h : R = 0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mp (by omega)
  have h : Tendsto
      (fun i => (Lagrange.interpolate I id (fun x => (P i).eval x)).coeff k) atTop
      (𝓝 ((Lagrange.interpolate I id (fun x => Q.eval x)).coeff k)) := by
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
    exact tendsto_finsetSum _ fun z hz => (ht z (hs hz)).mul_const _
  rw [← eq Q (by omega)] at h
  exact h.congr' (hd.mono fun i hi => congrArg (fun R : ℂ[X] => R.coeff k)
    (eq (P i) (by omega)).symm)

private theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (h : ∀ z ∈ s, ∃ C : ℝ, ∀ᶠ i in atTop, ‖f z i‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖∑ z ∈ s, f z i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z s hz ih =>
    obtain ⟨c,hc⟩ := h z (mem_insert_self ..)
    obtain ⟨b,hb⟩ := ih (fun w hw => h w (mem_insert_of_mem hw))
    refine ⟨c+b,?_⟩
    filter_upwards [hc,hb] with i hi hi'
    rw [sum_insert hz]
    exact (norm_add_le ..).trans (add_le_add hi hi')

theorem interp_bound (hS : S.Infinite)
    (hd : ∀ᶠ i in atTop, (P i).natDegree ≤ d)
    (ht : ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(P i).eval z‖ ≤ C) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖(P i).coeff k‖ ≤ C := by
  classical
  obtain ⟨I,hs,hI⟩ := hS.exists_subset_card_eq (d+1)
  have h : ∃ C : ℝ, ∀ᶠ i in atTop,
      ‖(Lagrange.interpolate I id (fun x => (P i).eval x)).coeff k‖ ≤ C := by
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
    apply sum_bound
    intro z hz
    obtain ⟨c,hc⟩ := ht z (hs hz)
    exact ⟨_,hc.mono fun i hi => (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))⟩
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hd,hc] with i hi h
  have e : P i = Lagrange.interpolate I id (fun x => (P i).eval x) := by
    apply Lagrange.eq_interpolate (Set.injOn_id _)
    rw [hI]
    by_cases h : P i = 0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le hi)
  rwa [e]

theorem series_bound (K : PowerSeries ℂ) {F : ℕ → PowerSeries ℂ}
    (h : ∀ k, ∃ C : ℝ, ∀ᶠ i in atTop, ‖PowerSeries.coeff k (F i)‖ ≤ C) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖PowerSeries.coeff k (K * F i)‖ ≤ C := by
  simp only [PowerSeries.coeff_mul]
  apply sum_bound
  intro z _
  obtain ⟨c,hc⟩ := h z.2
  exact ⟨_,hc.mono fun i hi => (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _))⟩

theorem series_limit (K : PowerSeries ℂ) {F : ℕ → PowerSeries ℂ} {G : PowerSeries ℂ}
    (h : ∀ k, Tendsto (fun i => PowerSeries.coeff k (F i)) atTop
      (𝓝 (PowerSeries.coeff k G))) (k : ℕ) :
    Tendsto (fun i => PowerSeries.coeff k (K * F i)) atTop
      (𝓝 (PowerSeries.coeff k (K * G))) := by
  simp only [PowerSeries.coeff_mul]
  exact tendsto_finsetSum _ fun z _ => (h z.2).const_mul _

end XXZ.Step61.Fixed.Comparison.Fused
