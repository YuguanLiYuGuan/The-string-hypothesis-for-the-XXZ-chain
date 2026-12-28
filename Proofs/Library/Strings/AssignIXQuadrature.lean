import StringsIX.AssignIXCentre

/-! Equality with a series in the physical occupation of each interval.
The countable set of boundaries is negligible under the centre law. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology BoundedContinuousFunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {D : Set ℝ} {η : ℝ}

theorem quadrature (m : Measure Base) [IsFiniteMeasure m] [NullSingletonClass m]
    (hd : IsOpen D) (he : 0 < η) (f : ℝ →ᵇ ℝ) :
    HasSum (fun k => m.real (segment D η k) * f (middle η k))
      (∫ x in (Subtype.val ⁻¹' D : Set Base), f (quant η x) ∂m) := by
  have ha : (⋃ k : ℤ, segment D η k) =ᵐ[m] Subtype.val ⁻¹' D := by
    filter_upwards [no_grid_point m he] with x hx
    exact ⟨fun h => by
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        exact hk.1,
      fun h => mem_iUnion.mpr ⟨⌊x.val/η⌋,h,
        lt_of_le_of_ne (Int.floor_le _) (hx _),Int.lt_floor_add_one _⟩⟩
  have hp : Pairwise (fun i j => Disjoint (segment D η i) (segment D η j)) :=
    fun i j hij => Set.disjoint_left.mpr fun x hi hj => hij (cell_unique i j x.val hi hj)
  have hi : Integrable (fun x => f (quant η x)) m :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp (quant_meas η)).aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm _)
  have hh := hasSum_integral_iUnion (s:=segment D η) (fun k =>
    ((cell_open hd k).preimage continuous_subtype_val).measurableSet) hp hi.integrableOn
  rw [setIntegral_congr_set ha] at hh
  refine hh.congr_fun (fun k => ?_)
  rw [← smul_eq_mul,← setIntegral_const]
  refine setIntegral_congr_fun ((cell_open hd k).preimage continuous_subtype_val).measurableSet ?_
  intro x hx
  have h : ⌊x.val/η⌋ = k := Int.floor_eq_iff.mpr ⟨hx.2.1.le,hx.2.2⟩
  simp [quant,h]

#print axioms quadrature
end XXZ.StringsIX.Assign
end
