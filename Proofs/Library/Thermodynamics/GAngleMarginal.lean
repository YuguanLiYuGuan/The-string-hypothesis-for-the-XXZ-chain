import XXZ.PhaseFourGAngleStringBound
import XXZ.PhaseFourGAngleCylinder

/-! Step 70 §5.1. The projection of the candidate measure onto the real axis. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace XXZ.Step70.Angles

variable {R α : ℝ}

def realDensityRow (α : ℝ) (n : ℕ) (x : ℝ) :=
  ((state α n).rowLength α:ℝ) * (state α n).rowDensity α x

def realDensity (α x : ℝ) := ∑' n, realDensityRow α n x

theorem realDensityRow_nonneg (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (x : ℝ) :
    0 ≤ realDensityRow α n x :=
  mul_nonneg (Nat.cast_nonneg _) (((state α n).row_data (state_active hα n)).2.1 x)

theorem realDensity_data (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hR : R ∈ Ico (0:ℝ) 1) (ha : 1-α ≤ R) (hb : α ≤ R) (x : ℝ) :
    Summable (fun n => realDensityRow α n x) ∧
    0 ≤ realDensity α x ∧ realDensity α x ≤ 2 * (densityBound R * exp (-|x|)) := by
  have hs := (mass_total hα hi).mul_right (densityBound R * exp (-|x|))
  have hl (n : ℕ) : realDensityRow α n x ≤ rowMass α n * (densityBound R * exp (-|x|)) := by
    rw [realDensityRow,rowMass,mul_assoc]
    exact mul_le_mul_of_nonneg_left (rowDensity_bound hα hR ha hb n x) (Nat.cast_nonneg _)
  have hn (n : ℕ) := realDensityRow_nonneg hα n x
  have ht := Summable.of_nonneg_of_le hn hl hs.summable
  exact ⟨ht,tsum_nonneg hn,(ht.tsum_le_tsum hl hs.summable).trans_eq hs.tsum_eq⟩

theorem densityKernel_measurable (A : ℝ) : Measurable (densityKernel A) :=
  measurable_const.div (measurable_const.mul (Real.continuous_cosh.measurable.add measurable_const))

theorem stringDensity_measurable (u v : ℕ) (A B : ℝ) :
    Measurable (stringDensity u v A B) :=
  measurable_const.mul (((densityKernel_measurable A).div_const _).sub
    ((densityKernel_measurable (A-2*B)).div_const _))

theorem Pair.rowDensity_measurable (p : Pair) (α : ℝ) : Measurable (p.rowDensity α) := by
  unfold Pair.rowDensity
  split
  · exact stringDensity_measurable _ _ _ _
  split
  · exact stringDensity_measurable _ _ _ _
  exact measurable_const

theorem realDensityRow_measurable (α : ℝ) (n : ℕ) : Measurable (realDensityRow α n) :=
  measurable_const.mul ((state α n).rowDensity_measurable α)

theorem candidate_real_marginal (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    (candidate α).map Prod.fst = volume.withDensity (fun x => ENNReal.ofReal (realDensity α x)) := by
  ext1 E hE
  have hm (n : ℕ) : Measurable (fun x => ENNReal.ofReal (realDensityRow α n x)) :=
    (realDensityRow_measurable α n).ennreal_ofReal
  have he (x : ℝ) : ENNReal.ofReal (realDensity α x) =
      ∑' n, ENNReal.ofReal (realDensityRow α n x) := by
    have hR : max (1-α) α ∈ Ico (0:ℝ) 1 :=
      ⟨hα.1.le.trans (le_max_right _ _),max_lt (by linarith [hα.1]) hα.2⟩
    exact ENNReal.ofReal_tsum_of_nonneg (fun n => realDensityRow_nonneg hα n x)
      (realDensity_data hα hi hR (le_max_left _ _) (le_max_right _ _) x).1
  rw [Measure.map_apply measurable_fst hE,candidate,Measure.sum_apply _ (hE.preimage measurable_fst),
    withDensity_apply _ hE]
  simp_rw [he]
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  refine tsum_congr fun n => ?_
  unfold realDensityRow
  generalize state α n = p
  have he' (i : Fin (p.rowLength α)) :
      Measure.map (fun x : ℝ => (x,p.angle α i))
        (volume.withDensity (fun x => ENNReal.ofReal (p.rowDensity α x))) (Prod.fst ⁻¹' E) =
          ∫⁻ x in E, ENNReal.ofReal (p.rowDensity α x) := by
    rw [Measure.map_apply (by fun_prop) (hE.preimage measurable_fst)]
    exact withDensity_apply _ hE
  rw [Pair.rowMeasure,Measure.sum_apply _ (hE.preimage measurable_fst),tsum_fintype]
  simp only [he',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact (lintegral_const_mul _ (p.rowDensity_measurable α).ennreal_ofReal).symm

end XXZ.Step70.Angles
