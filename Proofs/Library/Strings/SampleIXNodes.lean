import StringsIX.SampleIXMatrix
import StringsIX.SampleIXUniform
import StringsIX.CoreUnit

/-! Choose the boundary nodes before the chain length, sector and matrix.
An additional prescribed set of points can be imposed, for example a
smaller interval inside the physical range. The only input concerning
the entries is membership in one common finite-dimensional space and
real differentiability at the specified boundary. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

open XXZ.StringsIX.SampleIX
open XXZ.AnnalsGibbs.Q.Generic
open scoped Matrix.Norms.Elementwise
variable {S : Set ℝ}

theorem m_b_samples (hs : ∃ᶠ x in 𝓝[≠] c.b, x ∈ S)
    (W : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (s : Finset ℝ) (z : ℝ → ℂ),
      (∀ x ∈ s, x ∈ S ∧ x ≠ c.b ∧
        (∀ L N : ℕ, ({c with L := L, N := N, b := x} : Model).m ≠ 1) ∧
        ∀ L : ℕ, Nonresonant c.per L c.p c.s c.t x c.d) ∧
      s.card ≤ Module.finrank ℂ W ∧ Formula c.b W s z := by
  let T := {x : ℝ | x ∈ S ∧
    (∀ L N : ℕ, ({c with L := L, N := N, b := x} : Model).m ≠ 1) ∧
    ∀ L : ℕ, Nonresonant c.per L c.p c.s c.t x c.d}
  have ht : ∃ᶠ x in 𝓝[≠] c.b, x ∈ T :=
    hs.and_eventually (c.m_b_common.and c.m_b_nonresonant)
  obtain ⟨s,z,hz,hc,hf⟩ := deriv_samples_of_frequently ht W
  refine ⟨s,z,?_,hc,hf⟩
  intro x hx
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hz x hx
  exact ⟨h₁,h₃,h₂⟩

/-- The strip assumption supplies coprimality. Both lower bounds are
needed only at lengths for which the center is resonant. -/
theorem m_b_matrix_samples (h : c.strip) (hs : ∃ᶠ x in 𝓝[≠] c.b, x ∈ S)
    (W : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (δ : ℝ) (s : Finset ℝ) (z : ℝ → ℂ), 0 < δ ∧
      (∀ L N : ℕ, ({c with L := L, N := N} : Model).m = 1 →
        δ ≤ ‖deriv (fun x : ℝ => ({c with L := L, N := N, b := x} : Model).m) c.b‖) ∧
      (∀ x ∈ s, x ∈ S ∧ x ≠ c.b ∧
        (∀ L N : ℕ, ({c with L := L, N := N, b := x} : Model).m ≠ 1) ∧
        (∀ L : ℕ, Nonresonant c.per L c.p c.s c.t x c.d) ∧
        ∀ L N : ℕ, ({c with L := L, N := N} : Model).m = 1 →
          δ ≤ ‖(({c with L := L, N := N, b := x} : Model).m - 1) / ((x:ℂ)-c.b)‖) ∧
      s.card ≤ Module.finrank ℂ W ∧
      ∀ (L N : ℕ) (F : ℝ → Matrix (Sector L N) (Sector L N) ℂ),
        (∀ i j, (fun x => F x i j) ∈ W) →
        (∀ i j, DifferentiableAt ℝ (fun x => F x i j) c.b) →
        entryDeriv F c.b = ∑ x ∈ s, z x • F x ∧
        deriv F c.b = ∑ x ∈ s, z x • F x := by
  obtain ⟨d,hd,he⟩ := c.m_b_deriv_lower h.1
  obtain ⟨b,hb,hh⟩ := c.m_b_quotient_lower h.1
  let T := {x : ℝ | x ∈ S ∧ ∀ L N : ℕ, ({c with L := L, N := N} : Model).m = 1 →
    b ≤ ‖(({c with L := L, N := N, b := x} : Model).m - 1) / ((x:ℂ)-c.b)‖}
  have ht : ∃ᶠ x in 𝓝[≠] c.b, x ∈ T := hs.and_eventually hh
  obtain ⟨s,z,hz,hc,hf⟩ := c.m_b_samples ht W
  refine ⟨min d b,s,z,lt_min hd hb,?_,?_,hc,?_⟩
  · exact fun L N hm => (min_le_left d b).trans (he L N hm)
  · intro x hx
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := hz x hx
    exact ⟨h₁,h₃,h₄,h₅,fun L N hm => (min_le_right d b).trans (h₂ L N hm)⟩
  intro L N F hw hdF
  exact ⟨hf.entries F hw hdF,(hf.matrix F hw hdF).deriv⟩

#print axioms XXZ.StringsIX.Resonance.Model.m_b_samples
#print axioms XXZ.StringsIX.Resonance.Model.m_b_matrix_samples
end XXZ.StringsIX.Resonance.Model
end
