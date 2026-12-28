import StringsIX.VertFrames

/-! On every event of nonvanishing probability one can extract an
actual weak limit of the sector root measures. It has the prescribed
mass, and satisfies all the strict-segment potential identities at once. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Selection MeasureTheory
namespace Frames
variable (G : Frames per t a g) (d : Schedule T) (r₀ r : T)
  {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
  {ν : ℝ} {J : ℕ → T → Segment.Plane.Point → ℝ}
local notation "Root" => XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Point

theorem active_label :
    ∀ᶠ y : Sigma Index in large (G.activeWeights d r),
      0 < y.1 ∧ y.2.1 = d.m r y.1 := by
  rw [G.large_eq,Filter.eventually_map]
  filter_upwards [(Prob.length (G.chosen d r)).eventually (eventually_gt_atTop 0)]
    with y hy
  exact ⟨hy,rfl⟩

structure Extracted (G : Frames per t a g) (d : Schedule T) (r : T)
    (J : ℕ → T → Segment.Plane.Point → ℝ) (ν : ℝ)
    (μ : Measure ℝ) (η : Measure (AddCircle (2*Real.pi)))
    (B : Sigma Index → Prop) (u : ℕ → Sigma Index)
    (m : ℕ → Measure Root) (ρ : FiniteMeasure (OnePoint ℂ)) : Prop where
  grows : StrictMono (Sigma.fst ∘ u)
  event : ∀ n, B (u n)
  length : ∀ n, 0 < (u n).1
  sector : ∀ n, (u n).2.1 = d.m r (u n).1
  empirical : ∀ n, Empirical per (u n).1 (u n).2.1 (m n)
  potential : ∀ n, PotentialIdentity (u n).1 (u n).2.1 (passes per)
    (G.qSample (u n)) (projectedKernel id) (m n)
  weak : Tendsto (fun n => onSphere (m n) (potential n).1) atTop (𝓝 ρ)
  mass : (ρ : Measure (OnePoint ℂ)).real Set.univ = ν
  gap : ∀ᵐ p ∂μ.prod η, ∀ D, Segment.Plane.test t D p →
    Family.gapAt ρ (displacement t) D p = normalized J D r p

variable [TopologicalSpace T] [PreconnectedSpace T]

theorem extract_more {I : Type} [Countable I] {F : I → Sigma Index → Set Segment.Plane.Point}
    (hf : ProbIX.Small (large (G.activeWeights d r)) (μ.prod η) F) (hac : μ ≪ volume) (ha : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : Tendsto (fun L => ((d.m r L).val:ℝ)/L) atTop (𝓝 ν))
    (hp : ∀ᵐ p ∂μ.prod η, (G.chain d r₀).Results J p)
    (hj : ∀ D, Measurable (J D r)) {B : Sigma Index → Prop}
    (hb : ∃ᶠ y in large (G.activeWeights d r), B y) :
    ∃ u m ρ, G.Extracted d r J ν μ η B u m ρ ∧ ProbIX.Passes (μ.prod η) F u := by
  have hh := hb.and_eventually (G.active_label d r)
  let f := G.chain d r₀
  rw [← G.chain_w d r₀ r] at hh hf
  have ha' : f.e.α ∈ Set.Ioo (0:ℝ) Real.pi := by rw [show f.e.α = t from G.plane_angle d r₀]; exact ha
  let A := Sum.elim (f.errors J r) F
  have hua : ProbIX.Small (large (f.w r)) (μ.prod η) A := by
    rintro (j|j)
    · exact f.small_area ha' hp hj j
    exact hf j
  obtain ⟨u,hu,he,hu'⟩ := ProbIX.diagonal (Prob.length (f.w r)) hh hua
  have hx : ProbIX.Passes (μ.prod η) (f.errors J r) u :=
    hu'.mono fun _ h j => h (.inl j)
  have hy : ProbIX.Passes (μ.prod η) F u := hu'.mono fun _ h j => h (.inr j)
  have hp' := Family.along_samples hx
  choose m hm hi hs using fun n => G.plane_empirical d r₀ r (u n) (he n).2.1
  have ht : Tendsto (fun n => ((u n).2.1.val:ℝ)/(u n).1) atTop (𝓝 ν) :=
    (hν.comp hu.tendsto_atTop).congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply,(he n).2.2])
  obtain ⟨ρ,s,hmono,hw,hc⟩ := potential_subsequence hi ht
  refine ⟨u ∘ s,m ∘ s,ρ,?_,hy.comp hmono.tendsto_atTop⟩
  refine ⟨hu.comp hmono,fun n => (he (s n)).1,fun n => (he (s n)).2.1,
    fun n => (he (s n)).2.2,fun n => hm (s n),fun n => hi (s n),hw,hc,?_⟩
  have hp'' : ∀ᵐ p ∂μ.prod η, (G.chain d r₀).follows J r p (u ∘ s) :=
    hp'.mono fun p h D hD => (h D hD).comp hmono.tendsto_atTop
  have H := Family.identify hac (G.plane_regular d r₀) hp'' (fun n => hs (s n))
    (fun n => (hi (s n)).1) hw
  rwa [plane_angle] at H

theorem extract_limit (hac : μ ≪ volume) (ha : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : Tendsto (fun L => ((d.m r L).val:ℝ)/L) atTop (𝓝 ν))
    (hp : ∀ᵐ p ∂μ.prod η, (G.chain d r₀).Results J p)
    (hj : ∀ D, Measurable (J D r)) {B : Sigma Index → Prop}
    (hb : ∃ᶠ y in large (G.activeWeights d r), B y) :
    ∃ u m ρ, G.Extracted d r J ν μ η B u m ρ := by
  let F := fun (_ : Unit) (_ : Sigma Index) => (∅ : Set Segment.Plane.Point)
  have hf : ProbIX.Small (large (G.activeWeights d r)) (μ.prod η) F := by
    intro j
    simp only [F,measure_empty]
    exact tendsto_const_nhds
  obtain ⟨u,m,ρ,he,_⟩ := G.extract_more d r₀ r hf hac ha hν hp hj hb
  exact ⟨u,m,ρ,he⟩

#print axioms extract_more
#print axioms active_label
#print axioms extract_limit
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
