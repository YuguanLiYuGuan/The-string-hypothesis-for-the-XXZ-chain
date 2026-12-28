import XXZ.PhaseFourGAngleLineMeasure

/-! Step 70, step70_fusion.md (13) and step70_assignment.md (7).
The end-edge difference of the full candidate measure includes every
member of every string, with coincident lines counted by addition. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace XXZ.Step70.Angles

variable {α : ℝ}

def leftLine (α : ℝ) (j : ℕ) := lineEdge α j - ((π*α:ℝ) : CircleAngle)
def rightLine (α : ℝ) (j : ℕ) := lineEdge α j + ((π*α:ℝ) : CircleAngle)

theorem candidate_line_add (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    candidate α (lineSubset S (leftLine α j)) =
      candidate α (lineSubset S (rightLine α j)) + (state α j).densityMeasure α S := by
  classical
  let f (k : ℕ) := if lineEdge α k = lineEdge α j then (state α k).densityMeasure α S else 0
  have hf : ∑' k, f k = (state α j).densityMeasure α S := by
    rw [tsum_eq_single j (fun k h => ite_eq_right (fun he => h (lineEdge_injective hα hi he)))]
    simp
  rw [candidate,Measure.sum_apply _ (lineSubset_measurable hS _),
    Measure.sum_apply _ (lineSubset_measurable hS _),← hf,← tsum_add]
  refine tsum_congr fun k => ?_
  exact Pair.rowMeasure_lines _ _ _ hS _ (Ne.symm (lineEdge_ne_neg hα hi j k))


theorem candidate_line_difference (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (candidate α).real (lineSubset S (leftLine α j)) -
      (candidate α).real (lineSubset S (rightLine α j)) =
      ∫ x in S, (ordinaryRow α j).density x := by
  let : IsFiniteMeasure (candidate α) := candidate_finite hα hi
  obtain ⟨hint,hpos,_⟩ := Pair.row_data _ (state_active hα j)
  have hm : (state α j).densityMeasure α S =
      ENNReal.ofReal (∫ x in S, (state α j).rowDensity α x) := by
    rw [Pair.densityMeasure,withDensity_apply _ hS,
      ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall hpos)]
  rw [measureReal_def,measureReal_def,candidate_line_add hα hi j hS,hm,
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg hpos),add_sub_cancel_left]
  rfl

theorem candidate_line_targetRow (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (l M : ℝ) (j : ℕ) :
    (candidate α).real (lineSubset (Icc l M) (leftLine α j)) -
      (candidate α).real (lineSubset (Icc l M) (rightLine α j)) = targetRow α l M j :=
  candidate_line_difference hα hi j measurableSet_Icc

end XXZ.Step70.Angles
