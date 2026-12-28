import StringsIX.AbsIXParts
import StringsIX.AbsIXProject
import StringsIX.LapCylinder

/-! A potential which is locally the real part of a holomorphic function
has zero distributional Laplacian there. Only smooth tests with compact
support in the open set enter the two integrations by parts. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
open scoped ContDiff

variable {F : ℂ → ℂ} {U : Set ℂ} {ψ : ℂ → ℝ}

theorem local_parts {A g : ℂ → ℝ} {v : ℂ} (ho : IsOpen U) (ha : ContinuousOn A U)
    (hg : ContinuousOn g U) (hd : ∀ x ∈ U, HasLineDerivAt ℝ A (g x) x v)
    (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x, A x * partialD v ψ x) = -(∫ x, g x * ψ x) := by
  obtain ⟨K,hK,hs',hk⟩ := exists_compact_between hc ho hs
  have h₁ : Integrable (K.indicator g) :=
    (integrable_indicator_iff hK.measurableSet).mpr ((hg.mono hk).integrableOn_compact hK)
  have h₂ : ∀ᵐ x : ℂ ∂volume, x ∈ interior K → g x = K.indicator g x :=
    Eventually.of_forall fun _ hx => (Set.indicator_of_mem (interior_subset hx) _).symm
  have h₃ : (∫ x, K.indicator g x * ψ x) = ∫ x, g x * ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport ψ
    · rw [Set.indicator_of_mem (interior_subset (hs' hx))]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  rw [← h₃]
  exact weak_product isOpen_interior (ha.mono (interior_subset.trans hk))
    (fun x hx => hd x (hk (interior_subset hx))) h₂ h₁.locallyIntegrable
    (hp.of_le (by simp)) hc hs'

theorem analytic_parts (ho : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (v : ℂ) :
    (∫ x, (F x).re * partialD v ψ x) =
      -(∫ x, (deriv F x * v).re * ψ x) := by
  have hg : ContinuousOn (fun x => (deriv F x * v).re) U :=
    continuous_re.comp_continuousOn (hF.deriv.continuousOn.mul continuousOn_const)
  apply local_parts ho (continuous_re.comp_continuousOn hF.continuousOn) hg _ hp hc hs
  intro x hx
  have hd : Direction (fun y => (F y).re) (deriv F x) x :=
    real_direction (hF x hx).differentiableAt.hasDerivAt (Eventually.of_forall fun _ => rfl)
  unfold HasLineDerivAt
  simpa only [real_smul,Function.comp_apply] using! hd v

theorem second_parts (ho : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (v : ℂ) :
    (∫ x, (F x).re * partialD v (partialD v ψ) x) =
      ∫ x, (deriv (deriv F) x * v * v).re * ψ x := by
  have hg : AnalyticOnNhd ℂ (fun x => deriv F x * v) U :=
    fun x hx => (hF.deriv x hx).mul analyticAt_const
  have hs' : tsupport (partialD v ψ) ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  rw [analytic_parts ho hF (smooth_partial hp v) (compact_partial hc v) hs' v,
    analytic_parts ho hg hp hc hs v,neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport ψ
  · rw [((hF.deriv x (hs hx)).differentiableAt.hasDerivAt.mul_const v).deriv]
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]

theorem analytic_lap (ho : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x, (F x).re * lap ψ x) = 0 := by
  have hi (v : ℂ) : Integrable (fun x => (F x).re * partialD v (partialD v ψ) x) :=
    product_integrable ho (continuous_re.comp_continuousOn hF.continuousOn)
      (smooth_partial (smooth_partial hp v) v).continuous
      (compact_partial (compact_partial hc v) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans ((tsupport_fderiv_apply_subset ℝ v).trans hs))
  simp_rw [lap,mul_add]
  rw [integral_add (hi 1) (hi I),second_parts ho hF hp hc hs 1,second_parts ho hF hp hc hs I]
  simp only [mul_one,mul_I_re,mul_I_im,neg_mul,integral_neg,add_neg_cancel]

theorem lap_support : tsupport (lap ψ) ⊆ tsupport ψ := by
  have h (v : ℂ) : tsupport (partialD v (partialD v ψ)) ⊆ tsupport ψ :=
    (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)
  exact (tsupport_add _ _).trans (union_subset (h 1) (h I))

theorem analytic_local_lap {A : ℂ → ℝ} (ho : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (ha : ∀ᵐ x : ℂ ∂volume, x ∈ U → A x = (F x).re)
    (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x, A x * lap ψ x) = 0 := by
  rw [← analytic_lap ho hF hp hc hs]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  by_cases ht : x ∈ tsupport (lap ψ)
  · rw [hx (hs (lap_support ht))]
  rw [image_eq_zero_of_notMem_tsupport ht,mul_zero,mul_zero]


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.local_parts
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.analytic_parts
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.second_parts
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.analytic_lap
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.lap_support
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.analytic_local_lap
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! In a local logarithm chart there is no source wherever the translated
potential equals the real part of a holomorphic function almost everywhere.
This conclusion is about the existing finite part of the sphere measure. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
open scoped ContDiff

variable {F : ℂ → ℂ} {U : Set ℂ} {ψ : ℂ → ℝ}

theorem null_on {μ : Measure ℂ} [IsFiniteMeasure μ] (ho : IsOpen U)
    (he : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x, ψ x ∂μ) = 0) : μ U = 0 := by
  have h : ∀ᵐ x : ℂ ∂μ, x ∈ U → (1:ℝ) = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f:=fun _ => (1:ℝ)) (continuous_const.locallyIntegrable.locallyIntegrableOn U)
    intro ψ hp hc hs
    simpa using he ψ hp hc hs
  simpa only [ae_iff,one_ne_zero,imp_false,not_not,Set.ofPred_mem_eq] using h

theorem null_source (ho : IsOpen U) (h₀ : (0:ℂ) ∉ U) (hF : AnalyticOnNhd ℂ F U)
    (ha : ∀ᵐ x : ℂ ∂volume, x ∈ U → V ρ (log x) = (F x).re) :
    finitePart ρ U = 0 := by
  apply null_on ho
  intro ψ hp hc hs
  have hz : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => h₀ (hs h)
  have hh : (2*Real.pi) * (∫ x, ψ x ∂finitePart ρ) = 0 :=
    (sinh_projection.origin_free ρ hp hc hz).symm.trans (analytic_local_lap ho hF ha hp hc hs)
  exact (mul_eq_zero.mp hh).resolve_left Real.two_pi_pos.ne'

def inverseAt (a w x : ℂ) := log (x/exp (w+a)) + w

theorem inverse_center (a w : ℂ) : inverseAt a w (exp (w+a)) = w := by
  simp [inverseAt,exp_ne_zero]

theorem inverse_right (a w : ℂ) {x : ℂ} (hx : x ≠ 0) :
    exp (inverseAt a w x + a) = x := by
  rw [inverseAt,add_assoc,exp_add,exp_log (div_ne_zero hx (exp_ne_zero _)),
    div_mul_cancel₀ _ (exp_ne_zero _)]

theorem inverse_analytic (a w : ℂ) : AnalyticAt ℂ (inverseAt a w) (exp (w+a)) := by
  have hf : AnalyticAt ℂ (fun x : ℂ => x / exp (w+a)) (exp (w+a)) :=
    analyticAt_id.div analyticAt_const (exp_ne_zero _)
  have hh : exp (w+a) / exp (w+a) ∈ slitPlane := by
    rw [div_self (exp_ne_zero _)]
    exact one_mem_slitPlane
  exact (hf.clog hh).add analyticAt_const

theorem inverse_ae (a w : ℂ) {P : ℂ → Prop} (hp : ∀ᵐ x : ℂ ∂volume, P x) :
    ∀ᵐ x : ℂ ∂volume, P (inverseAt a w x) := by
  let f := fun v : ℂ => exp (v+a)
  let S := {v : ℂ | ¬P v}
  have hs : (volume : Measure ℂ) S = 0 := ae_iff.mp hp
  have hd : Differentiable ℝ f := by unfold f; fun_prop
  have hn : (volume : Measure ℂ) (f '' S) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hd.differentiableOn hs
  have he : ∀ᵐ x : ℂ ∂volume, x ∉ f '' S := by simpa only [ae_iff,not_not] using! hn
  filter_upwards [he,Measure.ae_ne volume (0:ℂ)] with x hx hx'
  by_contra hh
  exact hx ⟨inverseAt a w x,hh,inverse_right a w hx'⟩

theorem outside_source {a : ℂ} (hU : U ∈ 𝓝 w) (hF : AnalyticAt ℂ F w)
    (ha : ∀ᵐ x : ℂ ∂volume, x ∈ U → V ρ (x+a) = (F x).re) :
    exp (w+a) ∉ (finitePart ρ).support := by
  let f := inverseAt a w
  have hf : AnalyticAt ℂ f (exp (w+a)) := inverse_analytic a w
  have he : f (exp (w+a)) = w := inverse_center a w
  have hg : AnalyticAt ℂ (F ∘ f) (exp (w+a)) := (show AnalyticAt ℂ F (f (exp (w+a))) by
    rw [he]; exact hF).comp hf
  have hn : ∀ᶠ x in 𝓝 (exp (w+a)), x ≠ 0 ∧ f x ∈ U ∧ AnalyticAt ℂ (F ∘ f) x := by
    have hq : U ∈ 𝓝 (f (exp (w+a))) := by rwa [he]
    exact (eventually_ne_nhds (exp_ne_zero _)).and
      ((hf.continuousAt.eventually hq).and hg.eventually_analyticAt)
  obtain ⟨D,hD,ho,hw⟩ := mem_nhds_iff.mp hn
  have hz : (0:ℂ) ∉ D := fun h => (hD h).1 rfl
  have hd : AnalyticOnNhd ℂ (F ∘ f) D := fun _ h => (hD h).2.2
  apply Measure.subset_compl_support_of_isOpen ho _ hw
  apply null_source ho hz hd
  filter_upwards [inverse_ae a w ha] with x hx h
  have h' := (hD h).1
  have hh : exp (log x) = exp (inverseAt a w x + a) :=
    (exp_log h').trans (inverse_right a w h').symm
  exact (potential_shift ρ hh).trans (hx (hD h).2.1)


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.null_on
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.null_source
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.inverse_center
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.inverse_right
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.inverse_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.inverse_ae
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.outside_source
end XXZ.StringsIX.Resonance.Opp.Absolute
end
