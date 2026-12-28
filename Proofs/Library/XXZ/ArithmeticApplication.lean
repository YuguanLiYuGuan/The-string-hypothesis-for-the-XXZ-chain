import XXZ.ArithmeticTrace
import XXZ.ArithmeticMass
import XXZ.ArithmeticEnergy
import XXZ.ArithmeticPersistence
import XXZ.ArithmeticRadius

/-! Application to the saturated order of the open chain. The input is an
arbitrary subsequence tending to infinity of half-lengths, with the hypotheses displayed
in §4 of the arithmetic notes. There is no squarefreeness or visibility input. -/

open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

open Step37 Step22 Step33

/-- Apply the paper's bound on the leading coefficient in the X coordinate.
The factor D cancels and log(2L)/L tends to zero. -/
theorem rate_of_leading_bound (j : ℕ → ℕ) (hj : ∀ k, 2 ≤ j k) (ht : Tendsto j atTop atTop)
    (h₁ : ∀ k, CoeffCommute (j k))
    (ha : ∃ C : ℝ, ∀ᶠ k in atTop,
      Real.log ((paperPoly (j k) (h₁ k)).leadingCoeff : ℝ) ≤
        C * dimR (j k) * lengthR (j k) * Real.log (2 * lengthR (j k))) :
    Tendsto (fun k => Real.log ((paperPoly (j k) (h₁ k)).leadingCoeff : ℝ) /
      (dimR (j k) * lengthR (j k) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := ha
  have hL := (length_tendsto.comp ht).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hlim := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul (2*C)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with k
    obtain ⟨_,_,_,hlead,_,_⟩ := paperPoly_spec (j k) (h₁ k)
    have hl : 1 ≤ ((paperPoly (j k) (h₁ k)).leadingCoeff : ℝ) := by
      exact_mod_cast (show (1:ℤ) ≤ (paperPoly (j k) (h₁ k)).leadingCoeff by omega)
    exact div_nonneg (Real.log_nonneg hl) (mul_nonneg (states_pos (j k)).le (sq_nonneg _))
  · filter_upwards [hC] with k hk
    have hD : 0 < dimR (j k) := states_pos _
    have hn : 0 < j k := by have := hj k; omega
    have hl : 0 < lengthR (j k) := by unfold lengthR; positivity
    refine (div_le_div_of_nonneg_right hk (mul_nonneg hD.le (sq_nonneg (lengthR (j k))))).trans ?_
    change _ ≤ 2*C * (Real.log (2 * lengthR (j k)) / (2 * lengthR (j k)))
    field_simp
    exact le_rfl

/-- A package with the exact order and the coordinate of the paper.
All common hypotheses of the XXZ theorems that follow can be inspected here. -/
structure JointLimit (j : ℕ → ℕ) (μ : ProbabilityMeasure ℂ) : Prop where
  size : ∀ k, 2 ≤ j k
  growth : Tendsto j atTop atTop
  commute : ∀ k, CoeffCommute (j k)
  full : ∀ k, FullRank (j k)
  radiusBound : ∀ k, ∀ z ∈ (polyC (paperPoly (j k) (commute k))).roots, ‖z/2‖ ≤ coarseRadius
  leading : ∃ C : ℝ, ∀ᶠ k in atTop,
    Real.log ((paperPoly (j k) (commute k)).leadingCoeff : ℝ) ≤
      C * dimR (j k) * lengthR (j k) * Real.log (2 * lengthR (j k))
  weak : Tendsto (fun k => rootLaw (paperPoly (j k) (commute k))
    (paperPoly_pos (size k) (commute k) (full k))) atTop (𝓝 μ)

variable {j : ℕ → ℕ} {μ : ProbabilityMeasure ℂ}

theorem JointLimit.rootLimit (d : JointLimit j μ) :
    RootLimit (fun k => paperPoly (j k) (d.commute k)) μ :=
  paperPoly_rootLimit j d.size d.commute d.full μ
    ⟨coarseRadius, by unfold coarseRadius; positivity, d.radiusBound⟩
    (rate_of_leading_bound j d.size d.growth d.commute d.leading) d.weak

/-- No support theorem is needed for this conclusion. -/
theorem JointLimit.no_real_atom (d : JointLimit j μ) (x : ℝ) :
    (μ : Measure ℂ) {(x:ℂ)} = 0 :=
  d.rootLimit.no_real_atom (fun k => paperPoly_noReal _ (d.commute k)) _ rfl

theorem JointLimit.relative_multiplicity (d : JointLimit j μ) (z : ℂ) :
    Tendsto (fun k => ((polyC (paperPoly (j k) (d.commute k))).rootMultiplicity (2*z) : ℝ) /
      M (j k)) atTop (𝓝 ((μ : Measure ℂ).real {z})) := by
  have ht := d.rootLimit.relative_multiplicity (fun k => paperPoly_noReal _ (d.commute k)) z
  refine ht.congr (fun k => ?_)
  obtain ⟨_,_,_,_,_,hd⟩ := paperPoly_spec (j k) (d.commute k)
  rw [hd]

theorem JointLimit.coarse_mass (d : JointLimit j μ) :
    (303:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/4 < ‖z‖} ∧
    (77:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/2 < ‖16*z^4 - 12*z^2 + 1‖} :=
  d.rootLimit.coarse_mass (fun k => paperPoly_noReal _ (d.commute k)) d.radiusBound

/-- Sharper percentages under the separate support premise. -/
theorem JointLimit.support_mass (d : JointLimit j μ) (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀) :
    (3793:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/4 < ‖z‖} ∧
    (1258:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/2 < ‖16*z^4 - 12*z^2 + 1‖} :=
  ⟨d.rootLimit.quarter_mass (fun k => paperPoly_noReal _ (d.commute k)) hS,
    d.rootLimit.fifth_mass (fun k => paperPoly_noReal _ (d.commute k)) hS⟩

theorem JointLimit.real_law (d : JointLimit j μ) (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (h : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0) :
    (μ : Measure ℂ) = arcsineLaw :=
  d.rootLimit.real_law (fun k => paperPoly_noReal _ (d.commute k)) hS h

theorem JointLimit.no_atom (d : JointLimit j μ) (z : ℂ)
    (hz : ¬integralNonreal (2*z)) : (μ : Measure ℂ) {z} = 0 :=
  d.rootLimit.no_atom (fun k => paperPoly_noReal _ (d.commute k)) z hz

theorem JointLimit.chebyshev (d : JointLimit j μ) {s : ℕ} (hs : 0 < s) :
    (∀ᵐ z ∂(μ : Measure ℂ), test (angleQ s) z ≠ 0) ∧
    Integrable (fun z => Real.log (test (angleQ s) z)) (μ : Measure ℂ) ∧
    0 ≤ ∫ z, Real.log (test (angleQ s) z) ∂(μ : Measure ℂ) :=
  d.rootLimit.chebyshev (fun k => paperPoly_noReal _ (d.commute k)) hs

theorem JointLimit.geometric_mean (d : JointLimit j μ) :
    Integrable (fun z => Real.log ‖z‖) (μ : Measure ℂ) ∧
    1/2 ≤ Real.exp (∫ z, Real.log ‖z‖ ∂(μ : Measure ℂ)) :=
  d.rootLimit.geometric_mean (fun k => paperPoly_noReal _ (d.commute k))

end XXZ.Arithmetic

