import StringsIX.SelectLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The finite root measure is defined for any measurable target
with measurable singletons. Projection of a representative and the
two limiting points are parameters. No injectivity is needed, so
coincident roots and coincident lifts retain their multiplicities. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory
open scoped NNReal
variable {Y ι : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype ι]
  {M d L : ℕ}

def rootMeasure (d L : ℕ) (v : ι → Y) : Measure Y :=
  ((d:ℝ≥0)*L)⁻¹ • ∑ i, Measure.dirac (v i)

omit [MeasurableSingletonClass Y] in
theorem rootMeasure_finite (d L : ℕ) (v : ι → Y) : IsFiniteMeasure (rootMeasure d L v) := by
  unfold rootMeasure
  infer_instance

theorem rootMeasure_integral (d L : ℕ) (v : ι → Y) (g : Y → ℝ) :
    (∫ y, g y ∂rootMeasure d L v) = ((d:ℝ)*L)⁻¹ * ∑ i, g (v i) := by
  rw [rootMeasure,integral_smul_nnreal_measure,integral_finsetSum_measure
    (fun i _ => integrable_dirac (by simp))]
  simp [NNReal.smul_def]

theorem rootMeasure_mass (v : ι → Y) (hd : 0 < d) (hL : 0 < L)
    (hm : Fintype.card ι = d*M) :
    (rootMeasure d L v).real Set.univ = (M:ℝ)/L := by
  have h := rootMeasure_integral d L v (fun _ => 1)
  rw [integral_const,smul_eq_mul,mul_one] at h
  simp only [Finset.sum_const,Finset.card_univ,hm,nsmul_eq_mul,Nat.cast_mul,mul_one] at h
  rw [h]
  field_simp

/-- The last two summands index the points lost at the two ends.
For a sphere one of the indexing types may be empty. -/
def positions (v : ι → ℂ) (π : ℂ → Y) (a b : Y) (j k : ℕ) :
    ι ⊕ Fin j ⊕ Fin k → Y :=
  Sum.elim (π ∘ v) (Sum.elim (fun _ => a) (fun _ => b))

theorem positions_integral (d L : ℕ) (v : ι → ℂ) (π : ℂ → Y) (a b : Y)
    (j k : ℕ) (g : Y → ℝ) :
    (∫ y, g y ∂rootMeasure d L (positions v π a b j k)) =
      ((d:ℝ)*L)⁻¹ * ((∑ i, g (π (v i))) + j*g a + k*g b) := by
  rw [rootMeasure_integral]
  simp [Fintype.sum_sum_type,positions,add_assoc]

theorem positions_mass (v : ι → ℂ) (π : ℂ → Y) (a b : Y) {j k : ℕ}
    (hd : 0 < d) (hL : 0 < L) (hn : Fintype.card ι + j + k = d*M) :
    (rootMeasure d L (positions v π a b j k)).real Set.univ = (M:ℝ)/L := by
  apply rootMeasure_mass _ hd hL
  simpa only [Fintype.card_sum,Fintype.card_fin,← add_assoc] using hn

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rootMeasure_finite
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rootMeasure_integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rootMeasure_mass
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.positions_integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.positions_mass
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
