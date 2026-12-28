import AFYOccupied

/-! Use the open subspace result in AnnalsGibbs.ClaudeTBACheckE to
test on the positive half itself. A continuous bounded function there
need not have a limit at either missing endpoint. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Topology XXZ.StringsIX.GridIX
open scoped Topology Real
set_option autoImplicit false
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {R : Regime} {e : Bdry} {C : Set ℝ}

def onCentres (hC : IsOpen C) (μ : FiniteMeasure ℝ) : FiniteMeasure C :=
  Raw.openPart hC.isOpenEmbedding_subtypeVal (μ : Measure ℝ)

theorem onCentres_integral (hC : IsOpen C) (μ : FiniteMeasure ℝ)
    (hm : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ C) (g : ℝ → ℝ) :
    (∫ x : C, g x ∂(onCentres hC μ : Measure C)) = ∫ x, g x ∂(μ : Measure ℝ) := by
  rw [onCentres, Raw.openPart_coe, integral_subtype_comap hC.measurableSet g,
    Measure.restrict_eq_self_of_ae_mem hm]

theorem likely_probability {X : Sigma Ω → ℝ} {a : ℝ} (h : Tendsto X (Raw.likely P) (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |X ⟨n,ω⟩ - a|}) atTop (𝓝 0) := by
  have h' := (Metric.tendsto_nhds.mp h) ε hε
  change Tendsto (fun n => P n {ω | ¬ dist (X ⟨n,ω⟩) a < ε}) atTop (𝓝 0) at h'
  simpa only [Real.dist_eq, not_lt] using h'

/-- An open subset of the line identified with an open subset of Z.
Only tests pulled back from Z are needed, since the limiting measure is
concentrated on the same open subset. -/
theorem weak_onCentres {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] [T2Space Z] (hC : IsOpen C) (q : ℝ → Z)
    (hq : IsOpenEmbedding (fun x : C => q x))
    {μ : Sigma Ω → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hμ : ∀ p, ∀ᵐ x ∂(μ p : Measure ℝ), x ∈ C) (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ C)
    (ht : ∀ f : C(Z, ℝ), Tendsto (fun p => ∫ x, f (q x) ∂(μ p : Measure ℝ))
      (Raw.likely P) (𝓝 (∫ x, f (q x) ∂(ν : Measure ℝ)))) :
    Tendsto (fun p => onCentres hC (μ p)) (Raw.likely P) (𝓝 (onCentres hC ν)) := by
  let : LocallyCompactSpace C := hC.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let i := fun x : C => q x
  let M : ∀ n, Ω n → Measure Z := fun n ω => (onCentres hC (μ ⟨n,ω⟩) : Measure C).map i
  have eq (p : Sigma Ω) : Raw.openPart hq (M p.1 p.2) = onCentres hC (μ p) := by
    apply Subtype.ext
    exact hq.measurableEmbedding.comap_map _
  have base : Tendsto (fun p : Sigma Ω => Raw.openPart hq (M p.1 p.2))
      (Raw.likely P) (𝓝 (onCentres hC ν)) := by
    refine fun U hU => Raw.weak_openPart hq P (onCentres hC ν) M ?_ U hU
    intro f ε hε
    refine likely_probability (P := P) (X := fun p => ∫ x, f x ∂M p.1 p.2) ?_ hε
    rw [onCentres_integral hC ν hν (fun x => f (q x))]
    refine (ht f).congr fun p => ?_
    rw [show M p.1 p.2 = (onCentres hC (μ p) : Measure C).map (fun x : C => q x) from rfl,
      hq.measurableEmbedding.integral_map]
    exact (onCentres_integral hC (μ p) (hμ p) (fun x => f (q x))).symm
  exact base.congr eq

/-- The compactification of the line and the circle give the two embeddings. -/
theorem positive_line_embedding :
    IsOpenEmbedding (fun x : Ioi (0:ℝ) => ((x : ℝ) : OnePoint ℝ)) :=
  OnePoint.isOpenEmbedding_coe.comp isOpen_Ioi.isOpenEmbedding_subtypeVal

theorem positive_circle_embedding :
    IsOpenEmbedding (fun x : Ioo (0:ℝ) π => ((x : ℝ) : AddCircle (2 * π))) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(AddCircle.continuous_mk' _).comp continuous_subtype_val, ?_,
      QuotientAddGroup.isOpenMap_coe.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap⟩
  have hs : Ioo (0:ℝ) π ⊆ Ico 0 (0 + 2 * π) :=
    fun x hx => ⟨hx.1.le, by linarith [hx.1, hx.2]⟩
  exact ((AddCircle.injOn_coe_Ico (2 * π) 0).mono hs).injective

#print axioms onCentres_integral
#print axioms likely_probability
#print axioms weak_onCentres
#print axioms positive_line_embedding
#print axioms positive_circle_embedding
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
