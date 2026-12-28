import XXZ.PhaseThreeTail
import XXZ.PhaseThreeWeight
import XXZ.PhaseThreeBounds

/-! Remove the compressed spectral hypothesis and the global quadratic
degree hypothesis from the step 61 implication. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace XXZ.Step61.Fixed
open Step33 Step34

theorem compressedTail_eventually : ∀ᶠ n : ℕ in atTop, CompressedTail n := by
  filter_upwards [eventually_middle_weight,eventually_gt_atTop 0] with n hd hn
  obtain ⟨τ,iτ,q,hτ,hq,hw⟩ := hd
  refine ⟨τ,iτ,q,hτ,hq,(compressed_count hn).trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2 * Real.exp (-β * v n)))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold blockBound; ring)

theorem wedge_at_one (hL : OrderLeadingBound) (hr : ∀ᶠ n : ℕ in atTop, RankAtOne n) :
    WedgeBounds (fun n => ‖(Arithmetic.polyC (Arithmetic.xxzPoly n)).eval 1‖) :=
  wedgeBounds_atOne hL hr compressedTail_eventually

end XXZ.Step61.Fixed

namespace XXZ.Arithmetic
open Step37 Step61.Fixed

theorem jointLaw_away_of_rank (hr : RadiusBound) (hl : LeadingBound)
    (hs : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ μ : ProbabilityMeasure ℂ,
      Tendsto (jointLaw ∘ j) atTop (𝓝 μ) → ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (hL : OrderLeadingBound)
    (hk : ∀ᶠ n : ℕ in atTop, RankAtOne n) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
      c ≤ (jointLaw k : Measure ℂ).real {z | ε < |z.im|} :=
  jointLaw_away hr hl hs (by norm_num : (0:ℝ) < 2) degree_upper_eventually
    hL hk compressedTail_eventually

end XXZ.Arithmetic
