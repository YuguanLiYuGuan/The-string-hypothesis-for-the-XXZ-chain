import StringsIX.GridIXRectangles
import StringsIX.SelectSource
import StringsIX.SelectFiniteDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The moving rectangles on the compactified spectral plane or cylinder.
The count uses the same atomic measure as the logarithmic potential. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open TopologicalSpace
open scoped Classical


structure Chart (π : ℂ → Point) : Prop where
  continuous : Continuous (coordinate ∘ π)
  op : IsOpenMap (coordinate ∘ π)

theorem plane_chart : Chart Sum.inl :=
  ⟨OnePoint.continuous_coe,OnePoint.isOpenEmbedding_coe.isOpenMap⟩

theorem hyperbolic_chart : Chart (project id) :=
  ⟨OnePoint.continuous_coe.comp Complex.continuous_exp,
    OnePoint.isOpenEmbedding_coe.isOpenMap.comp Complex.isOpenMap_exp⟩

theorem sine_chart : Chart (project unwind) := by
  let e : ℂ ≃ₜ ℂ := {
    toFun := unwind
    invFun := fun z => z*I
    left_inv := mul_unwind
    right_inv := unwind_mul
    continuous_toFun := (continuous_id.mul continuous_const).neg
    continuous_invFun := continuous_id.mul continuous_const }
  exact ⟨hyperbolic_chart.continuous.comp e.continuous,
    hyperbolic_chart.op.comp e.isOpenMap⟩

variable {π : ℂ → Point} {r : ℕ → ℝ} {ι : Type} {l : Filter ι}
  {ν : FiniteMeasure (OnePoint ℂ)} {μ : ι → FiniteMeasure (OnePoint ℂ)}

def lineMass (ν : FiniteMeasure (OnePoint ℂ)) (π : ℂ → Point) (a d b : ℝ) : ℝ :=
  (ν : Measure (OnePoint ℂ)).real ((coordinate ∘ π) '' (Ioc a d ×ℂ {b}))

def NoEnd (ν : FiniteMeasure (OnePoint ℂ)) (π : ℂ → Point) (a d b : ℝ) : Prop :=
  (ν : Measure (OnePoint ℂ)) {coordinate (π ⟨a,b⟩)} = 0 ∧
    (ν : Measure (OnePoint ℂ)) {coordinate (π ⟨d,b⟩)} = 0

def Moves (l : Filter ι) (r : ℕ → ℝ) (a d b : ℝ) (B : ℕ → ι → Set ℂ) : Prop :=
  ∀ᶠ k in atTop, ∀ᶠ i in l,
    innerRect a d b (r k) ⊆ B k i ∧ B k i ⊆ outerRect a d b (r k)

variable {a d b : ℝ} {B : ℕ → ι → Set ℂ}

theorem Chart.moving (h : Chart π) (hr : Width r)
    (hw : Tendsto μ l (𝓝 ν)) (he : NoEnd ν π a d b) (hm : Moves l r a d b B) :
    Tendsto (fun p => (μ p.2:Measure (OnePoint ℂ)).real ((coordinate ∘ π) '' B p.1 p.2))
      (twoLimits l) (𝓝 (lineMass ν π a d b)) := by
  let e := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
    (by rw [Complex.finrank_real_complex,Fintype.card_fin])
  let : MetrizableSpace (OnePoint ℂ) := e.isEmbedding.metrizableSpace
  let : SecondCountableTopology (OnePoint ℂ) := e.isEmbedding.secondCountableTopology
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (hr.line a d b hw h.continuous h.op he.1 he.2 hm)

theorem chart_count (ρ : Measure Point) (hρ : IsFiniteMeasure ρ) (π : ℂ → Point) (s : Set ℂ) :
    (onSphere ρ hρ:Measure (OnePoint ℂ)).real ((coordinate ∘ π) '' s) =
      ρ.real (π '' s) := by
  change (ρ.map coordinate ((coordinate ∘ π) '' s)).toReal = _
  rw [coordinate.map_apply,Set.image_comp,Set.preimage_image_eq _ coordinate.injective]
  rfl

theorem Chart.sources {ρ : ι → Measure Point} (h : Chart π) (hr : Width r)
    (hf : ∀ i, IsFiniteMeasure (ρ i))
    (hw : Tendsto (fun i => onSphere (ρ i) (hf i)) l (𝓝 ν))
    (he : NoEnd ν π a d b) (hm : Moves l r a d b B) :
    Tendsto (fun p => (ρ p.2).real (π '' B p.1 p.2))
      (twoLimits l) (𝓝 (lineMass ν π a d b)) := by
  apply (h.moving hr hw he hm).congr
  exact fun _ => chart_count _ _ _ _

/-- A finite sum over indices counts coincidences with their multiplicity.
No measurability requirement is placed on a moving set. -/
theorem atomic_count {J : Type} [Fintype J] (u : J → Point)
    (d n : ℕ) (s : Set Point) :
    (rootMeasure d n u).real s =
      ((d:ℝ)*n)⁻¹ * (Finset.univ.filter (fun i => u i ∈ s)).card := by
  rw [rootMeasure,measureReal_nnreal_smul_apply]
  simp only [NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast]
  congr 1
  rw [measureReal_def,← Measure.sum_fintype,Measure.sum_apply_of_countable,tsum_fintype]
  have : MeasurableSingletonClass Point := point_singletons
  have hdir (i : J) : Measure.dirac (u i) s = if u i ∈ s then (1:ℝ≥0∞) else 0 := by
    by_cases h : u i ∈ s
    · rw [Measure.dirac_apply_of_mem h,ite_eq_left h]
    rw [Measure.dirac_apply,Set.indicator_of_notMem h,ite_eq_right h]
  change (∑ i : J, Measure.dirac (u i) s).toReal = _
  simp_rw [hdir]
  rw [← Finset.sum_filter]
  simp

theorem Chart.atoms {J : ι → Type} [∀ i, Fintype (J i)] {u : ∀ i, J i → Point}
    {d₀ : ℕ} {n : ι → ℕ} (h : Chart π) (hr : Width r)
    (hw : Tendsto (fun i => onSphere (rootMeasure d₀ (n i) (u i))
      (rootMeasure_finite _ _ _)) l (𝓝 ν))
    (he : NoEnd ν π a d b) (hm : Moves l r a d b B) :
    Tendsto (fun p => ((d₀:ℝ)*n p.2)⁻¹ *
      (Finset.univ.filter (fun j => u p.2 j ∈ π '' B p.1 p.2)).card)
      (twoLimits l) (𝓝 (lineMass ν π a d b)) := by
  apply (h.sources hr (fun i => rootMeasure_finite d₀ (n i) (u i)) hw he hm).congr
  exact fun _ => atomic_count _ _ _ _

#print axioms XXZ.StringsIX.GridIX.plane_chart
#print axioms XXZ.StringsIX.GridIX.hyperbolic_chart
#print axioms XXZ.StringsIX.GridIX.sine_chart
#print axioms XXZ.StringsIX.GridIX.Chart.moving
#print axioms XXZ.StringsIX.GridIX.chart_count
#print axioms XXZ.StringsIX.GridIX.Chart.sources
#print axioms XXZ.StringsIX.GridIX.atomic_count
#print axioms XXZ.StringsIX.GridIX.Chart.atoms
end XXZ.StringsIX.GridIX
end
