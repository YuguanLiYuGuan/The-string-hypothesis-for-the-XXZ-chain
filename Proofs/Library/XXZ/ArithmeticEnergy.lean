import XXZ.ArithmeticAtoms
import XXZ.ArithmeticFourierLaw
import XXZ.ArithmeticRealAxis
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

/-! The conditional statement of §6. The hypothesis of concentration
on the real axis is kept separate from the spectral support bound. -/

variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.zero_diagonal (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (h : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0) :
    pairMeasure μ diagonal = 0 := by
  rw [pairMeasure, Measure.prod_apply closed_diagonal.measurableSet]
  have e : (fun z => (μ : Measure ℂ) (Prod.mk z ⁻¹' diagonal)) =ᵐ[(μ : Measure ℂ)] (fun _ => 0) := by
    filter_upwards [h] with z hz
    rw [show Prod.mk z ⁻¹' diagonal = {z} by ext w; simp [diagonal, eq_comm]]
    exact d.no_real_atom hr z hz
  rw [lintegral_congr_ae e,lintegral_zero]

theorem RootLimit.energy (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (h : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0) :
    (∀ᵐ p ∂pairMeasure μ, p.1 ≠ p.2) ∧
    Integrable (fun p => Real.log (sep p)) (pairMeasure μ) ∧
    0 ≤ ∫ p, Real.log (sep p) ∂pairMeasure μ := by
  obtain ⟨C,hC,hb,hu⟩ := d.pair_bounded
  have hz := d.zero_diagonal hr h
  have hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (pairMeasure (rootLaw (P n) (d.positive n))).real diagonal ≤ 0 + ε := by
    intro ε he
    simpa only [measureReal_def,hz, ENNReal.toReal_zero] using d.closed_bound closed_diagonal he
  have he := log_of_truncated (pairMeasure μ) sep continuous_sep (fun _ => norm_nonneg _)
    C hC hu (fun a ha ha' => by simpa only [mul_zero] using d.pair_trunc hT ha ha' hC hb hu)
  refine ⟨?_,he.2⟩
  filter_upwards [he.1] with p hp
  exact fun e => hp (by simp [sep, e])

theorem RootLimit.real_law (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (h : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0) :
    (μ : Measure ℂ) = arcsineLaw := by
  have he := d.energy hr h
  refine eq_arcsineLaw _ ?_ he.1 he.2.1 he.2.2
  filter_upwards [hS,h] with z hz he'
  exact ⟨he', (real_mem_S₀ he').mp hz⟩

theorem RootLimit.real_density (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (h : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0) :
    (μ : Measure ℂ).map Complex.re =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1 - x ^ 2)))) := by
  rw [d.real_law hr hS h, arcsineLaw_density]

end XXZ.Arithmetic

