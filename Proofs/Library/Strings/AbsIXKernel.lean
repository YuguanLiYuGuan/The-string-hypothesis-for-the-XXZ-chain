/-
Copyright 2026 Arthur Freitas Ramos
Licensed under the Apache License, Version 2.0.
License and provenance in checks/StringsIX/AbsIX.md.
Adapted from almost-schur/AlmostSchur at
github.com/Arthur742Ramos/lean-poincare-formalization-plan
commit ecea5074de52f270329db77f0278f743a7acd795.
Changes for Lean 4.36.0 include imports, namespace, options and
declaration checks. The weak derivative assumptions are unchanged.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-! WeakDerivativeMollification.lean and WeakKernelLocal.lean.
The classical zero derivative theorem is applied to mollifications.
The original function is required to be locally integrable only. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set MeasureTheory Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open scoped ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Interior localization of the support of a translated reflected kernel. -/
theorem translated_kernel_tsupport_subset {ρ : E → ℝ} {a x : E} {R r ε : ℝ}
    (hρ : tsupport ρ ⊆ closedBall 0 ε) (hx : x ∈ ball a r) (hε : ε < R - r) :
    tsupport (fun y => ρ (x - y)) ⊆ closedBall a R := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hy' := hρ (subset_tsupport ρ hy)
  have hd : dist y x ≤ ε := by
    simpa only [mem_closedBall, dist_zero_right, dist_eq_norm_sub, norm_sub_rev, sub_zero] using hy'
  have hx' : dist x a < r := hx
  exact (dist_triangle y x a).trans (by linarith)

/-- Weakly vanishing directional derivatives force every directional evaluation of the
derivative of an interior mollification to vanish. The weak hypothesis uses actual Fréchet
derivatives of smooth tests, evaluated in arbitrary directions. -/
theorem fderiv_indicator_convolution_eq_zero
    {U : Set E} {u ρ : E → ℝ} {a : E} {R r ε : ℝ}
    (hu : LocallyIntegrableOn u U volume)
    (hweak : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : E, ∫ y, u y * fderiv ℝ φ y v = 0)
    (hball : closedBall a R ⊆ U)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hsρ : tsupport ρ ⊆ closedBall 0 ε) (hε : ε < R - r)
    {x : E} (hx : x ∈ ball a r) :
    fderiv ℝ ((closedBall a R).indicator u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x = 0 := by
  let f := (closedBall a R).indicator u
  have hf : LocallyIntegrable f volume :=
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (hu.integrableOn_compact_subset hball (isCompact_closedBall a R))).locallyIntegrable
  let φ : E → ℝ := fun y => ρ (x - y)
  have hφ : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ (fun y : E => x - y))
  have hcφ : HasCompactSupport φ := hcρ.comp_homeomorph (Homeomorph.subLeft x)
  have hsφ : tsupport φ ⊆ closedBall a R := translated_kernel_tsupport_subset hsρ hx hε
  have hdφ (y v : E) : fderiv ℝ φ y v = -(fderiv ℝ ρ (x - y) v) := by
    have hd := (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    simpa [φ, Function.comp_def, Pi.sub_def] using congrArg (fun T : E →L[ℝ] ℝ => T v) hd.fderiv
  rw [(hcρ.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf (hρ.of_le (by simp)) x).fderiv]
  ext v
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hcρ.fderiv ℝ)
    ((hρ.of_le (by simp) : ContDiff ℝ 1 ρ).continuous_fderiv (by simp))]
  change (∫ y, f y * fderiv ℝ ρ (x - y) v) = 0
  have heq : (∫ y, f y * fderiv ℝ ρ (x - y) v) =
      -(∫ y, u y * fderiv ℝ φ y v) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ closedBall a R
    · simp [f, hy, hdφ]
    · have hz : fderiv ℝ φ y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hy (hsφ (tsupport_fderiv_subset ℝ h)))
      have hz' : fderiv ℝ ρ (x - y) v = 0 := by
        have := hdφ y v
        simp [hz] at this
        exact this
      simp [f, hy, hz, hz']
  rw [heq, hweak φ hφ hcφ (hsφ.trans hball) v, neg_zero]

/-- A locally integrable function annihilating all compactly supported smooth test
derivatives is almost everywhere constant on any ball with a larger closed ball in its
domain. No classical differentiability of the original function is required. -/
theorem ae_eq_const_on_ball_of_weakDeriv_eq_zero
    {U : Set E} {u : E → ℝ} {a : E} {R r : ℝ}
    (hu : LocallyIntegrableOn u U volume)
    (hweak : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : E, ∫ y, u y * fderiv ℝ φ y v = 0)
    (hball : closedBall a R ⊆ U) (hr : 0 < r) (hrR : r < R) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (ball a r)] (fun _ => c) := by
  let f : E → ℝ := (closedBall a R).indicator u
  have hf : LocallyIntegrable f volume :=
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (hu.integrableOn_compact_subset hball (isCompact_closedBall a R))).locallyIntegrable
  let ε : ℕ → ℝ := fun n => (R - r) / 2 * (1 / 2 : ℝ) ^ n
  have hεpos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  have hεlt (n : ℕ) : ε n < R - r := by
    have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ : 0 < (R - r) / 2 := by linarith
    dsimp [ε]
    nlinarith
  let b : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨ε n / 2, ε n, half_pos (hεpos n), by linarith [hεpos n]⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa [b, ε] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((R - r) / 2)
  have hratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => by dsimp [b]; linarith
  let m : ℕ → E → ℝ := fun n =>
    f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (b n).normed volume
  have hmconst (n : ℕ) {x y : E} (hx : x ∈ ball a r) (hy : y ∈ ball a r) :
      m n x = m n y := by
    apply isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a r).isPreconnected
      (((b n).hasCompactSupport_normed.contDiff_convolution_right
        (ContinuousLinearMap.mul ℝ ℝ) hf
        ((b n).contDiff_normed : ContDiff ℝ 1 ((b n).normed volume))).differentiable
          (by simp)).differentiableOn _ hx hy
    intro z hz
    exact fderiv_indicator_convolution_eq_zero hu hweak hball
      (b n).contDiff_normed (b n).hasCompactSupport_normed
      (by rw [(b n).tsupport_normed_eq]) (hεlt n) hz
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
    ext
    simp
  have hconv (n : ℕ) :
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) = m n := by
    rw [← hflip, convolution_flip]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => m n x) atTop (𝓝 (f x)) := by
    simpa only [hconv] using
      (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb hratio hf)
  obtain ⟨x₀, hx₀, hlim₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ne_of_gt (measure_ball_pos volume a hr)) (ae_restrict_of_ae hlim)
  refine ⟨f x₀, ?_⟩
  apply (ae_restrict_iff' isOpen_ball.measurableSet).2
  filter_upwards [hlim] with y hy hymem
  have heq : (fun n => m n y) = (fun n => m n x₀) :=
    funext fun n => hmconst n hymem hx₀
  have hfy : f y = f x₀ := tendsto_nhds_unique hy (heq.symm ▸ hlim₀)
  have hyR : y ∈ closedBall a R :=
    ball_subset_closedBall (ball_subset_ball hrR.le hymem)
  simpa only [f, indicator_of_mem hyR] using hfy

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.translated_kernel_tsupport_subset
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.fderiv_indicator_convolution_eq_zero
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.ae_eq_const_on_ball_of_weakDeriv_eq_zero
end XXZ.StringsIX.Resonance.Opp.Absolute
end
