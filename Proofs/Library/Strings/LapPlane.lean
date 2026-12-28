import StringsIX.LapPolar
import StringsIX.LapMeasure

/-! Distributional Laplacian in the plane. The two partial derivatives
are along 1 and I in the real vector space ℂ. All integrals are against
Lebesgue area except the explicitly displayed source measures. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 270000

variable {ψ : ℂ → ℝ} {ρ κ : FiniteMeasure (OnePoint ℂ)}

def lap (ψ : ℂ → ℝ) (w : ℂ) :=
  partialD 1 (partialD 1 ψ) w + partialD I (partialD I ψ) w

theorem smooth_partial (hψ : ContDiff ℝ ∞ ψ) (v : ℂ) :
    ContDiff ℝ ∞ (partialD v ψ) :=
  (hψ.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem compact_partial (hc : HasCompactSupport ψ) (v : ℂ) :
    HasCompactSupport (partialD v ψ) :=
  hc.fderiv_apply ℝ v

theorem lap_continuous (hψ : ContDiff ℝ ∞ ψ) : Continuous (lap ψ) :=
  (smooth_partial (smooth_partial hψ 1) 1).continuous.add
    (smooth_partial (smooth_partial hψ I) I).continuous

theorem lap_compact (hc : HasCompactSupport ψ) : HasCompactSupport (lap ψ) :=
  (compact_partial (compact_partial hc 1) 1).add (compact_partial (compact_partial hc I) I)

theorem lap_integrable {u : ℂ → ℝ} (hu : LocallyIntegrable u)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun w => u w * lap ψ w) :=
  hu.integrable_smul_right_of_hasCompactSupport (lap_continuous hψ) (lap_compact hc)

theorem gradient_pairing {u g h : ℂ → ℝ}
    (hg : WeakDerivative 1 u g) (hh : WeakDerivative I u h)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ w, u w * lap ψ w) =
    -(∫ w, g w * partialD 1 ψ w + h w * partialD I ψ w) := by
  have hi (v : ℂ) : Integrable (fun w => u w * partialD v (partialD v ψ) w) :=
    hg.1.integrable_smul_right_of_hasCompactSupport
      (smooth_partial (smooth_partial hψ v) v).continuous (compact_partial (compact_partial hc v) v)
  have hj {f : ℂ → ℝ} (hf : LocallyIntegrable f) (v : ℂ) :
      Integrable (fun w => f w * partialD v ψ w) :=
    hf.integrable_smul_right_of_hasCompactSupport
      (smooth_partial hψ v).continuous (compact_partial hc v)
  have he {f : ℂ → ℝ} {v : ℂ} (hd : WeakDerivative v u f) :
      (∫ w, u w * partialD v (partialD v ψ) w) = -(∫ w, f w * partialD v ψ w) :=
    hd.2.2 _ ((smooth_partial hψ v).of_le (by simp)) (compact_partial hc v)
  simp_rw [lap,mul_add]
  rw [integral_add (hi 1) (hi I),integral_add (hj hg.2.1 1) (hj hh.2.1 I),he hg,he hh,neg_add]

theorem constant_pairing (c : ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ w, c * lap ψ w) = 0 := by
  have hd (v : ℂ) : WeakDerivative v (fun _ => c) (fun _ => 0) := by
    refine ⟨continuous_const.locallyIntegrable,continuous_const.locallyIntegrable,?_⟩
    intro φ hφ hs
    have hv : Continuous (partialD v φ) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine parts (f:=fun _ => c) (f':=fun _ => 0) (g:=φ) (g':=partialD v φ) (v:=v)
      ((hφ.continuous.integrable_of_hasCompactSupport hs).const_mul 0)
      ((hv.integrable_of_hasCompactSupport (compact_partial hs v)).const_mul c)
      ((hφ.continuous.integrable_of_hasCompactSupport hs).const_mul c)
      countable_empty (fun _ _ => hasDerivAt_const _ c) ?_
    exact fun x => ((hφ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v
  simpa using gradient_pairing (hd 1) (hd I) hψ hc

theorem point_laplacian (z : OnePoint ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ w, planeKernel w (chart z) * lap ψ w) = 2 * Real.pi * extension ψ z := by
  induction z using OnePoint.rec with
  | infty => simp [chart,infinity,planeKernel,extension]
  | coe z =>
    have he : chart (z : OnePoint ℂ) = Sum.inl z := rfl
    have hd (v : ℂ) : WeakDerivative v (fun w => planeKernel w (Sum.inl z))
        (fun w => planeDifferential v w (Sum.inl z)) := by
      simpa only [add_zero,he] using
        (plane_countable v).weak (rational_lp (by norm_num))
          (rational_differential (by norm_num) v) 0 (z : OnePoint ℂ)
    refine (gradient_pairing (hd 1) (hd I) hψ hc).trans ?_
    change -(∫ w, flux ψ z w) = 2 * Real.pi * ψ z
    rw [flux_integral (hψ.of_le (by simp)) hc,neg_neg]

theorem plane_laplacian (ρ : FiniteMeasure (OnePoint ℂ))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ w, limitPotential ρ planeKernel w * lap ψ w) =
      2 * Real.pi * ∫ z, ψ z ∂finitePart ρ := by
  have h := pairing (rational_lp (p:=1) (by norm_num)) plane_measurable ρ 0
    (lap_continuous hψ) (lap_compact hc)
  simp_rw [add_zero,fun z => point_laplacian z hψ hc,integral_const_mul,extension_integral] at h
  exact h

theorem plane_loc (ρ : FiniteMeasure (OnePoint ℂ)) :
    LocallyIntegrable (limitPotential ρ planeKernel) := by
  simpa only [add_zero] using (plane_weak 1 ρ 0).1.1

theorem pairing_congr {f g : ℂ → ℝ} {c : ℝ}
    (he : ∀ᵐ x ∂volume, f x = g x + c) (hg : LocallyIntegrable g)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ w, f w * lap ψ w) = ∫ w, g w * lap ψ w := by
  have h : (fun w => f w * lap ψ w) =ᵐ[volume] fun w => g w * lap ψ w + c * lap ψ w := by
    filter_upwards [he] with w hw
    rw [hw,add_mul]
  have hi := ((lap_continuous hψ).integrable_of_hasCompactSupport (μ:=volume)
    (lap_compact hc)).const_mul c
  rw [integral_congr_ae h,integral_add (lap_integrable hg hψ hc) hi,constant_pairing c hψ hc,add_zero]

theorem plane_unique_finite {c : ℝ}
    (he : ∀ᵐ w ∂volume, limitPotential ρ planeKernel w = limitPotential κ planeKernel w + c) :
    finitePart ρ = finitePart κ := by
  apply smooth_ext
  intro ψ hψ hc
  have hh := pairing_congr he (plane_loc κ) hψ hc
  rw [plane_laplacian ρ hψ hc,plane_laplacian κ hψ hc] at hh
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) hh

theorem plane_unique {c : ℝ}
    (hm : (ρ : Measure (OnePoint ℂ)).real univ = (κ : Measure (OnePoint ℂ)).real univ)
    (he : ∀ᵐ w ∂volume, limitPotential ρ planeKernel w = limitPotential κ planeKernel w + c) :
    ρ = κ :=
  sphere_ext (plane_unique_finite he) hm

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.smooth_partial
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.compact_partial
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.lap_continuous
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.lap_compact
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.lap_integrable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.gradient_pairing
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.constant_pairing
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.point_laplacian
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.plane_laplacian
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.plane_loc
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.pairing_congr
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.plane_unique_finite
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.plane_unique
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
