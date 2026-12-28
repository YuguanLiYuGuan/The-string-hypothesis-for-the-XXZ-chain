import StringsIX.LineIXAssignment

/-! Lower semicontinuity applied before choosing factor representatives. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open MeasureTheory Filter Set XXZ.Annals.Matching XXZ.Annals.Matching.Layout
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 600000

variable {G C Ω : Type} (A : Layout G C) [Fintype G] {B : C → Set Ω}
variable [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {ι : Type} {F : Filter ι}
    {μ : ι → FiniteMeasure Ω} {ν : FiniteMeasure Ω}

variable [Fintype C]
theorem demand_mass {δ scale : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : 0 < scale)
    (n : ι → ℕ)
    (hμ : Tendsto μ F (𝓝 ν))
    (capacity : ∀ c, scale * A.weight c ≤ (ν : Measure Ω).real (interior (B c))) :
    ∀ᶠ t in F, ∀ c, scale * (A.demand (A.request δ (n t)) c:ℝ) ≤
      (n t:ℝ) * (μ t : Measure Ω).real (B c) := by
  apply eventually_all.mpr
  intro c
  have hgroup : ∀ᶠ t in F, scale * ((1-δ) * A.weight c) ≤ (μ t : Measure Ω).real (B c) := by
    by_cases hc : A.weight c ≤ 0
    · exact Eventually.of_forall fun t =>
        (mul_nonpos_of_nonneg_of_nonpos hs.le
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hδ') hc)).trans measureReal_nonneg
    have hpos := lt_of_not_ge hc
    have hstrict : scale * ((1-δ) * A.weight c) < scale * A.weight c :=
      mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hpos (sub_lt_self _ hδ)) hs
    exact (open_lower hμ (hstrict.trans_le (capacity c))).mono
      (fun _ h => h.le)
  filter_upwards [hgroup] with t ht
  calc
    _ ≤ scale * ((n t:ℝ) * ((1-δ) * A.weight c)) :=
        mul_le_mul_of_nonneg_left (A.demand_le c hδ' (n t)) hs.le
    _ = (n t:ℝ) * (scale * ((1-δ) * A.weight c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)


#print axioms demand_mass
end XXZ.StringsIX.Assign
end
