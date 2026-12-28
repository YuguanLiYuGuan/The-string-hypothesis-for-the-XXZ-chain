import CLTSummary
import Concentration

/-! Probability ratio in thermal/03_gibbs.tex, lines 110–125.
Both masses use the field fixed by the density of the full chain. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond
open scoped Topology

/-- The bound is uniform in the length and particle number of the
complementary interval, provided its length is at least δ times L. -/
theorem LocalCLT.conditional_ratio {b Δ gL gR φ : ℝ} {periodic : Bool}
    {M : ℕ → ℕ} {ν : ℝ} (h : LocalCLT b Δ gL gR φ periodic M ν)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (z : ℝ) (Z : ℕ → ℝ) (C : ℝ), z ≤ 0 ∧
      HasDerivAt (pressure b Δ) (ν - 1/2) z ∧ Tendsto Z atTop (𝓝 z) ∧ 0 < C ∧
      ∀ᶠ L : ℕ in atTop, HasDerivAt (pressure b Δ) ((M L : ℝ) / L - 1/2) (Z L) ∧
        0 < mass (M L) (exponent b (Z L) Δ gL gR φ periodic L) ∧
        ∀ d : ℕ, δ * L ≤ (d : ℝ) → ∀ k : ℕ,
          mass k (freeExponent b (Z L) Δ d) /
            mass (M L) (exponent b (Z L) Δ gL gR φ periodic L) ≤ C := by
  obtain ⟨z,Z,hz,hd,_,hZ,hdZ,_,_,c,_,hc,_,hbound⟩ := h
  obtain ⟨A,hA,hfree⟩ := free_sector_uniform b Δ z
  refine ⟨z,Z,A / Real.sqrt δ / c,hz,hd,hZ,by positivity,?_⟩
  filter_upwards [hdZ,hbound,hZ.eventually hfree,eventually_gt_atTop (0 : ℕ)]
    with L hs hmass hu hL
  have hp := lt_of_lt_of_le (by positivity : 0 < c / Real.sqrt (L : ℝ)) hmass.1
  refine ⟨hs,hp,?_⟩
  intro d hlen k
  have hpos : 0 < δ * (L : ℝ) := by positivity
  have hdp : 0 < d := by exact_mod_cast (hpos.trans_le hlen)
  rw [div_le_iff₀ hp]
  calc
    _ ≤ A / Real.sqrt (d : ℝ) := hu d hdp k
    _ ≤ A / Real.sqrt (δ * L) :=
      div_le_div_of_nonneg_left hA.le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hlen)
    _ = A / Real.sqrt δ / c * (c / Real.sqrt (L : ℝ)) := by
      rw [Real.sqrt_mul hδ.le, ← div_div, ← mul_div_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass.1 (by positivity)

end XXZ.AnnalsGibbs.Original
