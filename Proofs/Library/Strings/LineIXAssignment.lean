import Annals.Matching

/-! §6, individual assignments. The strict surplus can be imposed directly
on an open subset of each rectangle. No null-frontier hypothesis on
the rectangles is needed. Adapted from this project's Annals.Matching. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open MeasureTheory Filter Set XXZ.Annals.Matching XXZ.Annals.Matching.Layout
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 750000

variable {G C Ω : Type} (A : Layout G C) [Fintype G] {B : C → Set Ω}
variable [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {ι : Type} {F : Filter ι}
    {μ : ι → FiniteMeasure Ω} {ν : FiniteMeasure Ω}

theorem open_lower {E : Set Ω} {a : ℝ}
    (hμ : Tendsto μ F (𝓝 ν)) 
    (ha : a < (ν : Measure Ω).real (interior E)) :
    ∀ᶠ t in F, a < (μ t : Measure Ω).real E := by
  let e := ((ν : Measure Ω).real (interior E) - a) / 3
  have he : 0 < e := div_pos (sub_pos.mpr ha) (by norm_num)
  have hmass : Tendsto (fun t => (μ t : Measure Ω).real Set.univ) F
      (𝓝 ((ν : Measure Ω).real Set.univ)) :=
    (NNReal.continuous_coe.tendsto _).comp hμ.mass
  have hclosed := FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ
    (isOpen_interior (s:=E)).isClosed_compl
  have hlt : (ν : Measure Ω) (interior E)ᶜ <
      ENNReal.ofReal ((ν : Measure Ω).real (interior E)ᶜ + e) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (lt_add_of_pos_right _ he)
  filter_upwards [eventually_lt_of_limsup_lt (hclosed.trans_lt hlt),
    hmass.eventually (lt_mem_nhds (sub_lt_self _ he))] with t htop hlow
  have hu : (μ t : Measure Ω).real (interior E)ᶜ <
      (ν : Measure Ω).real (interior E)ᶜ + e := ENNReal.toReal_lt_of_lt_ofReal htop
  rw [measureReal_compl isOpen_interior.measurableSet,
    measureReal_compl isOpen_interior.measurableSet] at hu
  refine lt_of_lt_of_le ?_ (measureReal_mono interior_subset)
  unfold e at hu hlow
  linarith only [hu,hlow,ha]

variable [Fintype C]

/-- One or two units of normalized mass per root may be used.
The aggregate bound counts all occurrences of the same angle.
No assumption on the rate of weak convergence is used. -/
theorem assign_supply {δ scale : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : 0 < scale)
    (n : ι → ℕ) {Root : ι → Type} [∀ t, Fintype (Root t)] (point : ∀ t, Root t → Ω)
    (hμ : Tendsto μ F (𝓝 ν))
    (capacity : ∀ c, scale * A.weight c ≤ (ν : Measure Ω).real (interior (B c)))
    (counted : ∀ᶠ t in F, ∀ c, (n t:ℝ) * (μ t : Measure Ω).real (B c) ≤
        scale * supply (point t) B c) :
    ∀ᶠ t in F, ∀ c, A.demand (A.request δ (n t)) c ≤ supply (point t) B c := by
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
  filter_upwards [hgroup,counted] with t ht hr
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ hs
  calc
    _ ≤ scale * ((n t:ℝ) * ((1-δ) * A.weight c)) :=
        mul_le_mul_of_nonneg_left (A.demand_le c hδ' (n t)) hs.le
    _ = (n t:ℝ) * (scale * ((1-δ) * A.weight c)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (hr c)

theorem select_open {δ scale : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : 0 < scale)
    (n : ι → ℕ) {Root : ι → Type} [∀ t, Fintype (Root t)] (point : ∀ t, Root t → Ω)
    (hμ : Tendsto μ F (𝓝 ν))
    (disj : ∀ c c' y, y ∈ B c → y ∈ B c' → c = c')
    (capacity : ∀ c, scale * A.weight c ≤ (ν : Measure Ω).real (interior (B c)))
    (counted : ∀ᶠ t in F, ∀ c, (n t:ℝ) * (μ t : Measure Ω).real (B c) ≤
        scale * supply (point t) B c) :
    ∀ᶠ t in F, Nonempty (A.Selection (A.request δ (n t)) (point t) B) :=
  (assign_supply A hδ hδ' hs n point hμ capacity counted).mono
    fun _ ht => A.select _ disj ht


#print axioms open_lower
#print axioms assign_supply
#print axioms select_open
end XXZ.StringsIX.Assign
end
