import XXZ.PhaseFourGAngleLineEdge
import XXZ.PhaseFourGAngleWindowPrefix

/-! Step 70, step70_fusion.md (13). The measure on each angular line
is evaluated on an arbitrary measurable subset of the real axis.
The difference of two adjacent counts leaves just the two end edges. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace XXZ.Step70.Angles

abbrev CircleAngle := AddCircle (2*π)

def lineSubset (S : Set ℝ) (θ : CircleAngle) := S ×ˢ {θ}

theorem lineSubset_measurable {S : Set ℝ} (h : MeasurableSet S) (θ : CircleAngle) :
    MeasurableSet (lineSubset S θ) :=
  h.prod (measurableSet_singleton θ)

def Pair.densityMeasure (p : Pair) (α : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (p.rowDensity α x)

open Classical in
theorem lineMap_measure (S : Set ℝ) (hS : MeasurableSet S) (θ ψ : CircleAngle) (μ : Measure ℝ) :
    (Measure.map (fun x : ℝ => (x,θ)) μ) (lineSubset S ψ) = if θ=ψ then μ S else 0 := by
  rw [Measure.map_apply (by fun_prop) (lineSubset_measurable hS ψ)]
  by_cases h : θ=ψ
  · rw [ite_eq_left h]
    congr 1
    ext x
    simp [lineSubset,h]
  · rw [ite_eq_right h]
    have he : (fun x : ℝ => (x,θ)) ⁻¹' (lineSubset S ψ) = ∅ := by
      ext x
      simp [lineSubset,h]
    rw [he,measure_empty]

open Classical in
theorem Pair.rowMeasure_line (p : Pair) (α : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (θ : CircleAngle) :
    p.rowMeasure α (lineSubset S θ) =
      ∑ i ∈ Finset.range (p.rowLength α), if p.angle α i = θ then p.densityMeasure α S else 0 := by
  rw [Pair.rowMeasure,Measure.sum_apply _ (lineSubset_measurable hS θ),tsum_fintype,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => lineMap_measure S hS _ _ _

open Classical in
theorem Pair.rowMeasure_lines (p : Pair) (α : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (θ : CircleAngle) (hn : -(p.endEdge α : CircleAngle) ≠ θ) :
    p.rowMeasure α (lineSubset S (θ - ((π*α:ℝ) : CircleAngle))) =
      p.rowMeasure α (lineSubset S (θ + ((π*α:ℝ) : CircleAngle))) +
        if (p.endEdge α : CircleAngle) = θ then p.densityMeasure α S else 0 := by
  let f : ℕ → ℝ≥0∞ := fun i => if p.edge α i = θ then p.densityMeasure α S else 0
  have hzero : f 0 = 0 := by simp [f,p.edge_zero,hn]
  have hend : f (p.rowLength α) =
      if (p.endEdge α : CircleAngle) = θ then p.densityMeasure α S else 0 := by
    simp only [f,p.edge_last]
  rw [p.rowMeasure_line α S hS,p.rowMeasure_line α S hS,← hend]
  simp only [eq_sub_iff_add_eq,← sub_eq_iff_eq_add,p.angle_plus,p.angle_minus]
  change (∑ i ∈ Finset.range (p.rowLength α), f (i+1)) =
    (∑ i ∈ Finset.range (p.rowLength α), f i) + f (p.rowLength α)
  rw [← Finset.sum_range_succ,Finset.sum_range_succ',hzero,add_zero]

end XXZ.Step70.Angles

