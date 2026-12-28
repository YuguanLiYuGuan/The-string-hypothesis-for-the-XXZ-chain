import XXZ.PhaseFourFourierCompact
import XXZ.PhaseFourFourierLines
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Every subsequential weak limit is the same probability profile
of total mass two as soon as a sequence for comparison is available. -/
noncomputable section
open MeasureTheory Real Filter Set Polynomial
open scoped Topology ENNReal NNReal
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

lemma compact_box {b : ℝ} (_hb : 0 < b) :
    IsCompact {μ : FiniteMeasure Cylinder | μ.mass ≤ 2 ∧ ∀ j : ℕ,
      μ ((Icc (-(j+1:ℝ)*b) ((j+1:ℝ)*b)) ×ˢ (univ : Set CircleAngle))ᶜ ≤
        ((j:ℝ≥0)+1)⁻¹} := by
  refine isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le _ ?_
    (fun j => isCompact_Icc.prod isCompact_univ) (.inl inferInstance)
  rw [← NNReal.tendsto_coe]
  simp only [NNReal.coe_inv,NNReal.coe_zero,NNReal.coe_add,
    NNReal.coe_one,NNReal.coe_natCast]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

namespace Samples

variable {s t : Samples} {a : ℝ}
def Controlled (s : Samples) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ i in atTop, ∀ k, ‖(s.P i).coeff k‖ ≤ exp (b*s.n i)

theorem large_subseq {K : Set (FiniteMeasure Cylinder)} (hk : IsCompact K)
    (w : ℕ → FiniteMeasure Cylinder) (hh : ∀ᶠ i in atTop, w i ∈ K ∧ (w i).mass=2) :
    ∃ μ ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 μ) := by
  let T := K ∩ {μ | μ.mass = 2}
  have hc : IsCompact T := hk.inter_right
    (isClosed_eq FiniteMeasure.continuous_mass continuous_const)
  have hi : ContinuousOn FiniteMeasure.normalize T := by
    intro μ hμ
    exact (show ContinuousAt FiniteMeasure.normalize μ from
      FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id
        (μ.mass_ne_zero_iff.mp (by rw [show μ.mass=2 from hμ.2]; norm_num))).continuousWithinAt
  obtain ⟨_,⟨μ,hμ,rfl⟩,φ,hφ,hg⟩ := (hc.image_of_continuousOn hi).tendsto_subseq'
    (x:=fun i => (w i).normalize) (hh.mono (fun i h => mem_image_of_mem _ h)).frequently
  refine ⟨μ,hμ.1,φ,hφ, FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hg ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hφ.tendsto_atTop.eventually hh] with i h using
    (show μ.mass=2 from hμ.2).trans h.2.symm

theorem Controlled.subseq (hc : s.Controlled) (h2 : ∀ᶠ i in atTop, (s.roots i).mass=2) (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    ∃ μ : FiniteMeasure Cylinder, (μ:Measure Cylinder) univ ≤ 2 ∧
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (s.roots ∘ ψ ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨b,hb,hs⟩ := hc
  let K := 2*(log 7 + (1+b))
  have hk : 0 < K := by unfold K; positivity
  have hc' := compact_box hk
  obtain ⟨μ,hμ,φ,hφ,hu⟩ := large_subseq hc' (s.roots ∘ ψ) (by
    filter_upwards [hψ.eventually hs,hψ.eventually h2] with i hi hi'
    exact ⟨⟨empirical_mass (s.bound _),compact_tail s (ψ i) hk
      (empirical_first hb (s.monic _) (s.bound _) hi)⟩,hi'⟩)
  refine ⟨μ,?_,φ,hφ.tendsto_atTop,hu⟩
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast (show μ univ ≤ 2 from hμ.1)

def Reference (a : ℝ) :=
  ∃ t : Samples, t.obeys a ∧ Tendsto t.u atTop (𝓝 a) ∧
    ∃ ν : FiniteMeasure Cylinder, (ν:Measure Cylinder) = candidate a ∧
      Tendsto t.roots atTop (𝓝 ν)

set_option maxHeartbeats 800000 in
theorem identify (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hc : s.Controlled) (h2 : ∀ᶠ i in atTop, (s.roots i).mass=2) (hs : s.obeys a) (hu : Tendsto s.u atTop (𝓝 a))
    (hr : Reference a) :
    ∃ ν : FiniteMeasure Cylinder, (ν:Measure Cylinder) = candidate a ∧
      Tendsto s.roots atTop (𝓝 ν) := by
  obtain ⟨t,ht,hv,ν,hν,hv'⟩ := hr
  refine ⟨ν,hν,?_⟩
  rw [tendsto_def]
  intro U hU
  change ∀ᶠ i in atTop, s.roots i ∈ U
  by_contra hn
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ i in atTop, s.roots i ∉ U by simpa [Filter.Frequently] using hn)
  obtain ⟨μ,hμ,φ,hφ,hg⟩ := hc.subseq h2 ψ hψ.tendsto_atTop
  let r : Samples := ⟨s.P ∘ ψ ∘ φ,s.n ∘ ψ ∘ φ,s.u ∘ ψ ∘ φ,fun _ => s.monic _,
    fun _ => s.bound _⟩
  have hr' : r.obeys a := by
    filter_upwards [hs] with x hx
    intro f hf
    obtain ⟨l,hl,hL⟩ := hx ((ψ ∘ φ) ∘ f) ((hψ.tendsto_atTop.comp hφ).comp hf)
    exact ⟨l,hl,hL.mono fun θ hθ => by simpa only [eqns,r,Function.comp_def] using hθ⟩
  have hv'' := matching (μ:=μ) (s:=r) hi hr' ht (hu.comp (hψ.tendsto_atTop.comp hφ)) hv hg hv'
  have hm := hv''.lines a
  rw [hν] at hm
  have hh : μ=ν := FiniteMeasure.toMeasure_injective
    ((candidate_unique ha hi hμ hm).trans hν.symm)
  rw [hh] at hg
  obtain ⟨j,hj⟩ := (hg.eventually hU).exists
  exact hbad (φ j) hj

end Samples
end XXZ.Step70.Harmonic
end
