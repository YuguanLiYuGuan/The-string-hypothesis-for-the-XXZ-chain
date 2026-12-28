import StringsIX.SelectSetIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Identify a Bochner integral of Lᵖ classes with the class of the
pointwise integral of jointly measurable representatives. Equality on
every measurable subset follows from the continuous linear functional
for that subset and Fubini's theorem. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y] {m : Measure Y} [IsFiniteMeasure m]
  {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → Lp ℝ p m} {G : X → Y → ℝ}

omit [IsFiniteMeasure μ] in
theorem kernel_integrable_prod (hF : Integrable F μ)
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod m))
    (he : ∀ x, ⇑(F x) =ᵐ[m] G x) : Integrable (Function.uncurry G) (μ.prod m) := by
  apply (integrable_prod_iff hG).mpr
  constructor
  · exact ae_of_all μ fun x => ((Lp.memLp (F x)).integrable hp.out).congr (he x)
  refine (hF.norm.const_mul (windowFactor m p)).mono' hG.norm.integral_prod_right' ?_
  refine ae_of_all μ fun x => ?_
  change ‖∫ y, ‖G x y‖ ∂m‖ ≤ _
  have hn : (fun y => ‖(F x) y‖) =ᵐ[m] (fun y => ‖G x y‖) := by
    filter_upwards [he x] with y hy using congrArg norm hy
  rw [Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg _)),← integral_congr_ae hn]
  exact window_bound (F x)

theorem integral_representative (hF : Integrable F μ)
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod m))
    (he : ∀ x, ⇑(F x) =ᵐ[m] G x) :
    ⇑(∫ x, F x ∂μ) =ᵐ[m] fun y => ∫ x, G x y ∂μ := by
  have hi := kernel_integrable_prod hF hG he
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable hp.out) hi.integral_prod_right
  intro s _ _
  have hs : Integrable (Function.uncurry G) (μ.prod (m.restrict s)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← windowIntegral_apply,← (windowIntegral m p s).integral_comp_comm hF]
  refine Eq.trans ?_ (integral_integral_swap hs)
  simp_rw [windowIntegral_apply]
  exact integral_congr_ae <| ae_of_all μ fun x =>
    integral_congr_ae ((he x).filter_mono ae_restrict_le)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.kernel_integrable_prod
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.integral_representative
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
