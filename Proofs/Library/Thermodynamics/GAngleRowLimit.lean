import XXZ.PhaseFourGAngleMarginal
import XXZ.PhaseFourGAngleStable

/-! Step 70 §5.1. Weak convergence for each fixed ordinary row. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace XXZ.Step70.Angles

variable {α : ℝ}

theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => exp (-|x|)) := by
  have h : (∫ x : ℝ, exp (-|x|)) = 2 := by
    rw [integral_comp_abs (f := fun x => exp (-x)),integral_exp_neg_Ioi_zero,mul_one]
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

theorem rowMass_le_two (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) : rowMass α n ≤ 2 := by
  have h := mass_used hα (n+1)
  rw [Finset.sum_range_succ] at h
  have hp := Finset.sum_nonneg (s := Finset.range n) (fun i _ => rowMass_nonneg hα i)
  have hr : 0 ≤ (state α (n+1)).remainder := by unfold Pair.remainder remainingMass; positivity
  linarith

theorem rowIntegral_le_two (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (∫ x, (state α n).rowDensity α x) ≤ 2 := by
  have hp := integral_nonneg (μ := volume) (((state α n).row_data (state_active hα n)).2.1)
  have hl : 1 ≤ ((state α n).rowLength α:ℝ) := by
    have ht : 1 ≤ (state α n).rowLength α := by
      rw [Pair.rowLength]
      split
      · exact (state α n).hu
      · exact (state α n).hv
    exact_mod_cast ht
  exact (le_mul_of_one_le_left hp hl).trans (rowMass_le_two hα n)

def memberTest (f : Cylinder →ᵇ ℝ) (n i : ℕ) (α : ℝ) (x : ℝ) :=
  (state α n).rowDensity α x * f (x,(state α n).angle α i)

theorem memberTest_integral_continuousAt (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (f : Cylinder →ᵇ ℝ) (n i : ℕ) :
    ContinuousAt (fun β => ∫ x, memberTest f n i β x) α := by
  obtain ⟨R,hR1,hR2⟩ := exists_between (max_lt (show 1-α < 1 by linarith [hα.1]) hα.2)
  have hR : R ∈ Ico (0:ℝ) 1 := ⟨hα.1.le.trans ((le_max_right _ _).trans hR1.le),hR2⟩
  have h1 : ∀ᶠ β in 𝓝 α, 1-β ≤ R :=
    ((continuousAt_const.sub continuousAt_id).eventually_lt continuousAt_const
      ((le_max_left _ _).trans_lt hR1)).mono (fun _ h => h.le)
  have h2 : ∀ᶠ β in 𝓝 α, β ≤ R :=
    (continuousAt_id.eventually_lt continuousAt_const ((le_max_right _ _).trans_lt hR1)).mono
      (fun _ h => h.le)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (2*densityBound R*‖f‖) * exp (-|x|)) ?_ ?_ (integrable_exp_neg_abs.const_mul _) ?_
  · refine Eventually.of_forall fun β => ?_
    have h : Measurable (fun x : ℝ => f (x,(state β n).angle β i)) :=
      f.continuous.measurable.comp (by fun_prop)
    exact (((state β n).rowDensity_measurable β).mul h).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds hα.1 hα.2,h1,h2] with β hβ ha hb
    refine Eventually.of_forall fun x => ?_
    have hn := ((state β n).row_data (state_active hβ n)).2.1 x
    have hd := densityBound_pos hR
    rw [memberTest,norm_mul,Real.norm_eq_abs,abs_of_nonneg hn]
    have hl := (rowDensity_bound hβ hR ha hb n x).trans
      (mul_le_mul_of_nonneg_right (rowIntegral_le_two hβ n) (by positivity))
    exact (mul_le_mul hl (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · refine Eventually.of_forall fun x => ?_
    have h := f.continuous.continuousAt.comp
      (continuousAt_const (y := x) |>.prodMk (angle_continuousAt hi n i))
    exact ((rowDensity_continuousAt hα hi n x).mul h).tendsto

theorem rowMeasure_finite (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    IsFiniteMeasure ((state α n).rowMeasure α) :=
  ⟨by rw [Pair.rowMeasure_univ _ (state_active hα n)]; exact ENNReal.ofReal_lt_top⟩

theorem integral_rowMeasure (hα : α ∈ Ioo (0:ℝ) 1) (f : Cylinder →ᵇ ℝ) (n : ℕ) :
    (∫ x, f x ∂(state α n).rowMeasure α) =
      ∑ i ∈ Finset.range ((state α n).rowLength α), ∫ x, memberTest f n i α x := by
  let := rowMeasure_finite hα n
  have hf := f.integrable ((state α n).rowMeasure α)
  rw [Pair.rowMeasure] at hf ⊢
  rw [integral_sum_measure hf,tsum_fintype,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (by fun_prop) (f.continuous.measurable.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul
      ((state α n).rowDensity_measurable α).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (((state α n).row_data (state_active hα n)).2.1 x),
    smul_eq_mul,memberTest]

theorem integral_rowMeasure_continuousAt (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (f : Cylinder →ᵇ ℝ) (n : ℕ) :
    ContinuousAt (fun β => ∫ x, f x ∂(state β n).rowMeasure β) α := by
  have hc : ContinuousAt (fun β => ∑ i ∈ Finset.range ((state α n).rowLength α),
      ∫ x, memberTest f n i β x) α :=
    tendsto_finsetSum _ (fun i _ => memberTest_integral_continuousAt hα hi f n i)
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hα.1 hα.2,rowLength_eventually_same hi n] with β hβ he
  rw [integral_rowMeasure hβ,he]

end XXZ.Step70.Angles
