import StringsIX.AssignIXGeometry

/-! The aperture in the exponential coordinate is not a normalization
parameter. With a row measure, the masses of horizontal half-cylinders
are the corresponding sums over string types. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped ENNReal Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}

variable [Countable J]

theorem row_band (D : Set ℝ) (hd : IsOpen D) (l : ℕ) (u a : Angle)
    (m : Measure Base) [IsFiniteMeasure m] :
    (Rows.row embed u a l m).real (band D univ) =
      l * m.real (Subtype.val ⁻¹' D) := by
  let g (i : Fin l) := embed (u + (i.val+1) • a)
  have hh (i : Fin l) : (m.map (g i)).real (band D univ) =
      m.real (Subtype.val ⁻¹' D) := by
    rw [map_measureReal_apply (embed_meas _) (band_open hd isOpen_univ).measurableSet]
    congr 1
    ext x
    exact (embed_band _ x).trans (and_iff_left (mem_univ _))
  have : IsFiniteMeasure (Measure.sum fun i => m.map (g i)) := inferInstance
  have h := (Rows.horizontal (ν:=fun i => m.map (g i)) (band D univ)).tsum_eq
  rw [tsum_fintype] at h
  simp_rw [hh] at h
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using! h.symm

theorem model_band (D : Set ℝ) (hd : IsOpen D) (k : ℝ)
    [hf : IsFiniteMeasure (Rows.model embed u a l m)] :
    HasSum (fun j => (l j:ℝ) * (k * (m j).real (Subtype.val ⁻¹' D)))
      (k * (Rows.model embed u a l m).real (band D univ)) := by
  have : IsFiniteMeasure (Measure.sum fun j => Rows.row embed (u j) a (l j) (m j)) := hf
  refine ((Rows.horizontal (ν:=fun j => Rows.row embed (u j) a (l j) (m j))
    (band D univ)).mul_left k).congr_fun ?_
  intro j
  rw [row_band _ hd,mul_left_comm]

theorem total_rows (h : (Rows.model embed u a l m).real univ = ν)
    [hf : IsFiniteMeasure (Rows.model embed u a l m)] :
    HasSum (fun j => (l j:ℝ) * (m j).real univ) ν := by
  have hh := Rows.total (u:=u) (l:=l) (m:=m) (a:=a) embed_meas
  have ht := measure_ne_top (Rows.model embed u a l m) univ
  rw [hh] at ht
  have hx := (ENNReal.summable_toReal ht).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top ht
    (ENNReal.le_tsum (f:=fun j => (l j:ℝ≥0∞) * (m j) univ) j)),← hh] at hx
  rw [← h]
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_natCast] using hx

#print axioms row_band
#print axioms model_band
#print axioms total_rows
end XXZ.StringsIX.Assign
end
