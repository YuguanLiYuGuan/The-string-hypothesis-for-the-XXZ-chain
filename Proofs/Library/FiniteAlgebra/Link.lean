import XXZ.PhaseThreeLinkGram

/-! Step 61 fixed, §§1–5. The remaining inputs to the determinant bound are
the rank of the original columns at X = 1, the compressed spectral tail
estimate, and the integral exterior coordinates with the leading bound
of step 60. The limiting off-axis statement also uses the hypotheses of
the arithmetic criterion and the upper degree bound. -/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed
open Step22 Step33 Step37 Arithmetic

/-- Step 60, values §1. The determinant here is computed on the basis
whose exterior coordinates are integral. Only an upper bound is needed. -/
def OrderLeadingBound : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∃ a : OrderBasis n, IntegralCoordinates a ∧
    Real.log |((orderGram a).leadingCoeff : ℝ)| ≤
      C * dimR n * lengthR n * Real.log (2 * lengthR n)

theorem OrderLeadingBound.eventually_normalized (h : OrderLeadingBound)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ c : ℝ, IntegralAtOne n ‖(polyC (xxzPoly n)).eval 1‖ c ∧
      Real.log c ≤ δ * dimR n * n ^ 2 := by
  obtain ⟨C, hC⟩ := h
  have hL := length_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul (8*C)
  rw [mul_zero] at ht
  filter_upwards [hC, ht.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with n hn ht' hn'
  obtain ⟨a, ha, hlog⟩ := hn
  obtain ⟨c, hc, hl⟩ := ha.normalization
  refine ⟨c, hc, hl.trans (hlog.trans ?_)⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < dimR n := states_pos _
  change 8*C * (Real.log (2 * lengthR n) / (2 * lengthR n)) < δ at ht'
  calc
    _ = (8*C * (Real.log (2 * lengthR n) / (2 * lengthR n))) * dimR n * n ^ 2 := by
      unfold lengthR
      field_simp
      ring
    _ ≤ _ := by gcongr

theorem eval_one_norm_pos (n : ℕ) : 0 < ‖(polyC (xxzPoly n)).eval 1‖ := by
  obtain ⟨_, _, _, hlead, _, _⟩ := paperPoly_spec n (coeffCommute_all n)
  have h : xxzPoly n ≠ 0 := leadingCoeff_ne_zero.mp hlead.ne'
  have hn := eval_twice_ne_zero h (xxzPoly_noReal n) (1/2)
  rw [show 2 * (((1/2 : ℝ)) : ℂ) = 1 by norm_num] at hn
  exact norm_pos_iff.mpr hn

theorem wedgeBounds_atOne (hL : OrderLeadingBound)
    (hr : ∀ᶠ n : ℕ in atTop, RankAtOne n)
    (ht : ∀ᶠ n : ℕ in atTop, CompressedTail n) :
    WedgeBounds (fun n => ‖(polyC (xxzPoly n)).eval 1‖) := by
  apply WedgeBounds.of_rank
  intro δ hδ
  filter_upwards [hL.eventually_normalized hδ, hr, ht, eventually_wedge_of_original,
    eventually_central_rank hδ] with n hl hr' ht' hw hm
  obtain ⟨c, hc, hlog⟩ := hl
  obtain ⟨k, a, hk, he⟩ := hw (eval_one_norm_pos n) hc hr' ht'
  refine ⟨_, a, ?_, he.symm ▸ hlog⟩
  simpa only [windowSize, Nat.cast_sum, Nat.cast_mul] using hm k hk

/-- The logarithmic lower bound of §5 after the normalization loss. -/
theorem eventually_log_atOne (hL : OrderLeadingBound)
    (hr : ∀ᶠ n : ℕ in atTop, RankAtOne n)
    (ht : ∀ᶠ n : ℕ in atTop, CompressedTail n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (2 * γ - ε) * dimR n * n ^ 2 ≤ Real.log ‖(polyC (xxzPoly n)).eval 1‖ :=
  (wedgeBounds_atOne hL hr ht).eventually_log hε

end XXZ.Step61.Fixed

namespace XXZ.Arithmetic
open Step22 Step33 Step37 Step61.Fixed

theorem JointBounds.away_of_order (d : JointBounds) (hs : d.exterior)
    {C : ℝ} (hC : 0 < C)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hL : OrderLeadingBound)
    (hr : ∀ᶠ n : ℕ in atTop, RankAtOne n)
    (ht : ∀ᶠ n : ℕ in atTop, CompressedTail n) :
    d.away :=
  d.away_of_wedge hs hC hupper (wedgeBounds_atOne hL hr ht)

end XXZ.Arithmetic
