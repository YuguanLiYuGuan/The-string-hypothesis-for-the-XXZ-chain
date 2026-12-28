import XXZ.PhaseThreeNearHeight

/-! Tightness for the actual joint zero laws on the Δ-plane.
A uniform bound on the positive logarithmic moment suffices.
No assertion of uniform integrability is made here. -/

noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal
namespace XXZ.Arithmetic.Near
open Step22 Step33 Step37

theorem W_le_degree (n : ℕ) (hn : 2 ≤ n) :
    W n ≤ 8 * ((xxzPoly n).natDegree:ℝ) := by
  have hd := degree_lower_real n hn (coeffCommute_all n) (fullRank_all n)
  unfold lengthR at hd
  rw [xxzPoly_degree]
  unfold W
  linarith

theorem log_moment_le (n : ℕ) (hn : 2 ≤ n) :
    ((zeros n).map (fun z => Real.posLog ‖z‖)).sum ≤ 62 * Real.log 2 * W n := by
  have h := mahler_le_all n hn
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots] at h
  have hlc : 1 ≤ ‖(polyC (xxzPoly n)).leadingCoeff‖ := by
    rw [polyC, leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective), Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Step60.Free.leading_pos n).ne'
  exact (le_add_of_nonneg_left (Real.log_nonneg hlc)).trans h

private theorem rootSum_real (s : Multiset ℂ) {S : Set ℂ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    (rootSum s S).toReal = (s.map (fun z => if z/2 ∈ S then (1:ℝ) else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons w s ih =>
    have hn : rootSum s S ≠ ∞ := ne_of_lt <| (measure_mono (Set.subset_univ _)).trans_lt
      (by rw [rootSum_univ]; finiteness)
    rw [show rootSum (w ::ₘ s) = Measure.dirac (w / 2) + rootSum s by simp [rootSum],
      add_apply, ENNReal.toReal_add (measure_ne_top _ _) hn,ih,Measure.dirac_apply' _ hS,
      Multiset.map_cons,Multiset.sum_cons]
    by_cases hw : w/2 ∈ S <;> simp [hw]

theorem jointLaw_real (k : ℕ) {S : Set ℂ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (jointLaw k : Measure ℂ).real S =
      ((zeros (k+2)).map (fun z => if z/2 ∈ S then (1:ℝ) else 0)).sum /
        (xxzPoly (k+2)).natDegree := by
  rw [Measure.real_def]
  change (((((xxzPoly (k+2)).natDegree:ℝ≥0∞)⁻¹ •
    rootSum (zeros (k+2)) : Measure ℂ) S).toReal) = _
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,rootSum_real _ hS,div_eq_mul_inv,mul_comm]

theorem jointLaw_tail (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (jointLaw k : Measure ℂ).real (Metric.closedBall (0:ℂ) (Real.exp t))ᶜ ≤
      496 * Real.log 2 / t := by
  classical
  let S := (Metric.closedBall (0:ℂ) (Real.exp t))ᶜ
  have hm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  let n := k+2
  have hn : 2 ≤ n := by unfold n; omega
  have h (z : ℂ) : (if z/2 ∈ S then (1:ℝ) else 0) * t ≤ Real.posLog ‖z‖ := by
    split
    · rename_i hz
      have he : Real.exp t < ‖z‖ / 2 := by
        simpa [S,Metric.mem_closedBall,norm_div] using hz
      have hl := Real.log_le_log (Real.exp_pos t) (he.le.trans
        (half_le_self (norm_nonneg z)))
      rw [Real.log_exp] at hl
      rw [one_mul,Real.posLog_apply]
      exact hl.trans (le_max_right _ _)
    · rw [zero_mul]
      exact Real.posLog_nonneg
  have hm' := (Multiset.sum_map_le_sum_map _ _ (s := zeros n) (fun z _ => h z)).trans
    (log_moment_le n hn)
  rw [Multiset.sum_map_mul_right] at hm'
  rw [jointLaw_real k hm,div_le_div_iff₀ (by exact_mod_cast xxzPoly_pos hn) ht]
  have hd := mul_le_mul_of_nonneg_left (W_le_degree n hn)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  change _ ≤ 496 * Real.log 2 * ((xxzPoly n).natDegree:ℝ)
  linarith

theorem jointLaw_tight :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℂ) : Measure ℂ) | μ ∈ Set.range jointLaw} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases h : ε = ∞
  · exact ⟨∅,isCompact_empty,by simp [h]⟩
  have hε' := ENNReal.toReal_pos hε.ne' h
  let t := 496 * Real.log 2 / ε.toReal
  have ht : 0 < t := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hε'
  refine ⟨Metric.closedBall (0:ℂ) (Real.exp t), isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) h]
  refine (jointLaw_tail k ht).trans ?_
  rw [div_le_iff₀ ht,show ε.toReal * t = _ from
    mul_div_cancel₀ (496 * Real.log 2) hε'.ne']

theorem jointLaw_compact : IsCompact (closure (Set.range jointLaw)) :=
  isCompact_closure_of_isTightMeasureSet jointLaw_tight

theorem jointLaw_subsequence (j : ℕ → ℕ) :
    ∃ ν : ProbabilityMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (jointLaw ∘ j ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨ν,_,φ,hφ,ht⟩ := jointLaw_compact.tendsto_subseq
    (x := jointLaw ∘ j) (fun k => subset_closure (Set.mem_range_self (j k)))
  exact ⟨ν,φ,hφ,ht⟩

end XXZ.Arithmetic.Near
