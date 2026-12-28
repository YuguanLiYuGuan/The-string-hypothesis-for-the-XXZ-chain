import StringsIX.ProbIXPoints

/-! The limit measure may be unknown in advance. A deterministic proof
that any two admissible limits have potentials differing by a constant
suffices. The compactness, common almost everywhere subsequence, and
preservation of total mass are proved here. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000


open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace

variable {Y J T : Type} [TopologicalSpace T] {d : Y → ℕ} {l : Filter Y}
    {F : J → Y → Set ℂ} {Z : Y → T} {z : T}

def Attained (d : Y → ℕ) (F : J → Y → Set ℂ) (Z : Y → T) (z : T) : Prop :=
  ∃ b : ℕ → Y, StrictMono (d ∘ b) ∧ Passes volume F b ∧ Tendsto (Z ∘ b) atTop (𝓝 z)

theorem attained [Countable J] [l.NeBot] (hd : Tendsto d l atTop)
    (hf : Small l volume F) (hc : CompactAlong d Z) : ∃ z, Attained d F Z z := by
  have ht : ∃ᶠ _ in l, True := Frequently.of_forall fun _ => trivial
  obtain ⟨v,hv,_,hp⟩ := diagonal hd ht hf
  obtain ⟨t,s,hs,ht⟩ := hc v hv
  exact ⟨t,v ∘ s,hv.comp hs,hp.comp hs.tendsto_atTop,ht⟩

theorem common_limit [Countable J] [l.NeBot] (hd : Tendsto d l atTop)
    (hf : Small l volume F) (hc : CompactAlong d Z)
    (hu : ∀ z t, Attained d F Z z → Attained d F Z t → z = t) :
    ∃ z, Attained d F Z z ∧ Tendsto Z l (𝓝 z) := by
  obtain ⟨z,hz⟩ := attained hd hf hc
  refine ⟨z,hz,concentration hd hf hc ?_⟩
  exact fun v hv hp t ht => hu t z ⟨v,hv,hp,ht⟩ hz

abbrev SphereMeasure := FiniteMeasure (OnePoint ℂ)

def sources (μ : Y → Measure Point) (hi : ∀ y, IsFiniteMeasure (μ y)) (y : Y) :=
  onSphere (μ y) (hi y)

def MassAlong (d : Y → ℕ) (μ : Y → Measure Point) (c : ℝ) : Prop :=
  ∀ b : ℕ → Y, StrictMono (d ∘ b) →
    Tendsto (fun n => (μ (b n)).real univ) atTop (𝓝 c)

variable {I : Type} {μ : Y → Measure Point} {c : ℝ} {ρ : SphereMeasure}
    {K : ℂ → Point → ℝ} {H : ℂ → ℂ → Point → ℝ} {R : ℂ → ℂ} {α : ℝ}
    {u : I → ℕ → ℂ} {a : I → ℂ}

theorem MassAlong.compact (hm : MassAlong d μ c) (hi : ∀ y, IsFiniteMeasure (μ y)) :
    CompactAlong d (sources μ hi) := by
  intro b hb
  obtain ⟨t,s,hs,ht,_⟩ := sphere_subsequence (sources μ hi ∘ b)
    ((hm b hb).congr fun n => (sphere_mass (hi (b n))).symm)
  exact ⟨t,s,hs,ht⟩

/-- A witness keeps the chosen samples, including the same sample in every
comparison at a given length. The translation parameters are indexed by
physical length. -/
def Witness (d : Y → ℕ) (F : J → Y → Set ℂ)
    (μ : Y → Measure Point) (hi : ∀ y, IsFiniteMeasure (μ y)) (c : ℝ)
    (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ)
    (v : I → ℂ) (u : I → ℕ → ℂ) (a : I → ℂ) (ρ : SphereMeasure) : Prop :=
  mass ρ = c ∧ ∃ b : ℕ → Y, StrictMono (d ∘ b) ∧ (∀ n, 0 < d (b n)) ∧
    Passes volume F b ∧ Tendsto (sources μ hi ∘ b) atTop (𝓝 ρ) ∧ SobolevLimit K H (μ ∘ b) ρ ∧
    Fields K H (μ ∘ b) ρ v (fun i => u i ∘ d ∘ b) a

theorem witness [Countable I] (hs : Sobolev K H)
    (hi : ∀ y, IsFiniteMeasure (μ y)) (hm : MassAlong d μ c)
    (v : I → ℂ) (hu : ∀ i, Tendsto (u i) atTop (𝓝 (a i)))
    (ht : Attained d F (sources μ hi) ρ) :
    Witness d F μ hi c K H v u a ρ := by
  obtain ⟨b₀,h₀,p₀,w₀⟩ := ht
  let b := b₀ ∘ Nat.succ
  have h' : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
  have hb : StrictMono (d ∘ b) := h₀.comp h'
  have hp : Passes volume F b := p₀.comp h'.tendsto_atTop
  have hw : Tendsto (sources μ hi ∘ b) atTop (𝓝 ρ) := w₀.comp h'.tendsto_atTop
  have hpos (n : ℕ) : 0 < d (b n) := lt_of_le_of_lt (Nat.zero_le _) (h₀ (Nat.lt_succ_self n))
  have hz : mass ρ = c := tendsto_nhds_unique (mass_limit hw)
    ((hm b hb).congr fun n => (sphere_mass (hi (b n))).symm)
  have h := hs (μ:=μ ∘ b) (fun n => hi (b n)) hw
  obtain ⟨s,hs',hf⟩ := sobolev_points h v (fun i => (hu i).comp hb.tendsto_atTop)
  have hw' := hw.comp hs'.tendsto_atTop
  exact ⟨hz,b ∘ s,hb.comp hs',fun n => hpos (s n),hp.comp hs'.tendsto_atTop,hw',
    hs (μ:=μ ∘ b ∘ s) (fun n => hi _) hw',hf⟩

def SamePotential (K : ℂ → Point → ℝ) (ρ ν : SphereMeasure) : Prop :=
  ∃ C : ℝ, ∀ᵐ w ∂volume, limitPotential ρ K w = limitPotential ν K w + C

theorem weak_probability [Countable J] [Countable I] [l.NeBot]
    (hd : Tendsto d l atTop) (hf : Small l volume F)
    (hk : Formula K R α) (hs : Sobolev K H)
    (hi : ∀ y, IsFiniteMeasure (μ y)) (hm : MassAlong d μ c)
    (v : I → ℂ) (hu : ∀ i, Tendsto (u i) atTop (𝓝 (a i)))
    (he : ∀ ρ ν, Witness d F μ hi c K H v u a ρ → Witness d F μ hi c K H v u a ν →
      SamePotential K ρ ν) :
    ∃ ρ, Witness d F μ hi c K H v u a ρ ∧ Tendsto (sources μ hi) l (𝓝 ρ) := by
  have hw := fun ρ => witness (F:=F) (ρ:=ρ) hs hi hm v hu
  have hc (ρ ν : SphereMeasure) (hρ : Attained d F (sources μ hi) ρ)
      (hν : Attained d F (sources μ hi) ν) : ρ = ν := by
    obtain ⟨C,hC⟩ := he ρ ν (hw ρ hρ) (hw ν hν)
    exact hk.unique ((hw ρ hρ).1.trans (hw ν hν).1.symm) hC
  obtain ⟨ρ,hρ,ht⟩ := common_limit hd hf (hm.compact hi) hc
  exact ⟨ρ,hw ρ hρ,ht⟩

#print axioms XXZ.StringsIX.ProbIX.attained
#print axioms XXZ.StringsIX.ProbIX.common_limit
#print axioms XXZ.StringsIX.ProbIX.MassAlong.compact
#print axioms XXZ.StringsIX.ProbIX.witness
#print axioms XXZ.StringsIX.ProbIX.weak_probability
end XXZ.StringsIX.ProbIX
end
