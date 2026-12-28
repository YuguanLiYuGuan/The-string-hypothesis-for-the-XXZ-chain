import StringsIX.SelectDerivative
import StringsIX.SelectPaths

/-! Away from a set of area zero, the directional derivative of an
empirical potential is the integral of the corresponding kernel. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex

theorem point_singletons : MeasurableSingletonClass Point := by
    constructor
    intro x
    cases x with
    | inl z =>
      have hz : MeasurableSet (Sum.inl '' ({z} : Set ℂ) : Set Point) :=
        measurableSet_inl_image.mpr (measurableSet_singleton _)
      simpa only [Set.image_singleton] using hz
    | inr z =>
      have hz : MeasurableSet (Sum.inr '' ({z} : Set Unit) : Set Point) :=
        measurableSet_inr_image.mpr (measurableSet_singleton _)
      simpa only [Set.image_singleton] using hz
def DerivativeKernel (K H : ℂ → Point → ℝ) (v : ℂ) : Prop :=
  ∀ a : ℂ, ∀ y : Point, ∀ᵐ w ∂volume,
    HasDerivAt (fun t : ℝ => K (w+a+(t:ℂ)*v) y) (H (w+a) y) 0

theorem DerivativeKernel.empirical {K H : ℂ → Point → ℝ} {v : ℂ}
    (h : DerivativeKernel K H v) {ι : Type} [Fintype ι]
    (r L : ℕ) (u : ι → Point) (a : ℂ) :
    ∀ᵐ w ∂volume, HasDerivAt
      (fun t : ℝ => ∫ y, K (w+a+(t:ℂ)*v) y ∂rootMeasure r L u)
      (∫ y, H (w+a) y ∂rootMeasure r L u) 0 := by
  have : MeasurableSingletonClass Point := point_singletons
  filter_upwards [ae_all_iff.mpr (fun i => h a (u i))] with w hw
  simp_rw [rootMeasure_integral]
  exact (HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i (t : ℝ) => K (w+a+(t:ℂ)*v) (u i))
    (A':=fun i => H (w+a) (u i)) (fun i _ => hw i)).const_mul _

theorem rational_derivative_kernel (v : ℂ) :
    DerivativeKernel planeKernel (planeDifferential v) v := by
  intro a z
  rcases z with y|⟨⟩
  · have he : (fun x : ℂ => x-y) ≠ 0 := by
      intro hh
      have he := congrFun hh (y+1)
      simp at he
    filter_upwards [ae_shift_of_entire volume (fun x => analyticAt_id.sub analyticAt_const) he a]
      with w hw
    exact plane_derivative _ _ _ fun h => hw (sub_eq_zero.mpr (Sum.inl.inj h).symm)
  exact ae_of_all _ fun _ => plane_derivative _ _ _ (by simp)

theorem projected_derivative_kernel {P : ℂ → ℂ} {e : ℂ} (he : e ≠ 0)
    (h : ∀ w, P w = w*e) (v : ℂ) :
    DerivativeKernel (projectedKernel P) (differential P v) v := by
  have hp (a b t : ℂ) : P (a+t*b) = P a + t*P b := by simp [h,add_mul,mul_assoc]
  intro a z
  rcases z with y|⟨⟩
  · have hn : (fun x : ℂ => exp (P x) - y) ≠ 0 := by
      intro hh
      have h0 := congrFun hh 0
      have h1 := congrFun hh e⁻¹
      simp only [Pi.zero_apply,h,zero_mul,inv_mul_cancel₀ he,sub_eq_zero] at h0 h1
      have hr := congrArg norm (h0.trans h1.symm)
      simp [norm_exp] at hr
      exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne hr
    have ha : ∀ x, AnalyticAt ℂ (fun w => exp (P w) - y) x := by
      simp_rw [h]
      intro x
      fun_prop
    filter_upwards [ae_shift_of_entire volume ha hn a] with w hw
    exact cylinder_derivative hp _ _ _ fun hu => hw (sub_eq_zero.mpr (Sum.inl.inj hu).symm)
  exact ae_of_all _ fun _ => cylinder_derivative hp _ _ _ (by simp [project])

theorem hyperbolic_derivative_kernel (v : ℂ) :
    DerivativeKernel (projectedKernel id) (differential id v) v :=
  projected_derivative_kernel one_ne_zero (by simp) v

theorem sine_derivative_kernel (v : ℂ) :
    DerivativeKernel (projectedKernel unwind) (differential unwind v) v :=
  projected_derivative_kernel (neg_ne_zero.mpr I_ne_zero) (by simp [unwind]) v

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.DerivativeKernel.empirical
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rational_derivative_kernel
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_derivative_kernel
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_derivative_kernel
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
