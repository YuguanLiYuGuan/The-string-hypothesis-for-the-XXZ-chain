import StringsIX.JoinWeak
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Flux of the planar logarithm against the gradient of a test function.
The Jacobian r cancels the radial denominator r. Only the value at zero
of the restriction to each ray survives the radial integration. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory MeasureTheory.Measure Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 285000

variable {ψ : ℂ → ℝ} {z d : ℂ}

def partialD (v : ℂ) (ψ : ℂ → ℝ) (w : ℂ) := fderiv ℝ ψ w v

def flux (ψ : ℂ → ℝ) (z w : ℂ) :=
  planeDifferential 1 w (Sum.inl z) * partialD 1 ψ w +
  planeDifferential I w (Sum.inl z) * partialD I ψ w

def unit (t : ℝ) := (Real.cos t : ℂ) + Real.sin t * I

theorem unit_norm (t : ℝ) : ‖unit t‖ = 1 := by
  rw [unit,ofReal_cos,ofReal_sin]
  rw [← Complex.exp_mul_I,Complex.norm_exp]
  simp

theorem components (L : ℂ →L[ℝ] ℝ) (d : ℂ) :
    L d = d.re * L 1 + d.im * L I := by
  have h : d.re • (1:ℂ) + d.im • I = d := by
    simp [Complex.real_smul,Complex.re_add_im]
  calc
    L d = L (d.re • (1:ℂ) + d.im • I) := congrArg L h.symm
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem flux_radial (ψ : ℂ → ℝ) (z : ℂ) (hd : ‖d‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * flux ψ z (z + r • d) = partialD d ψ (z + r • d) := by
  let L := fderiv ℝ ψ (z+r • d)
  have hn : normSq (r • d) = r^2 := by
    rw [normSq_eq_norm_sq,norm_smul,hd,mul_one,Real.norm_eq_abs,sq_abs]
  change r * ((1 / (z + r • d - z)).re * L 1 + (I / (z + r • d - z)).re * L I) = L d
  rw [components L d,add_sub_cancel_left,div_re,div_re,hn]
  simp only [one_re,one_im,I_re,I_im,smul_re,smul_im,smul_eq_mul]
  field_simp
  ring

def ray (z d : ℂ) (r : ℝ) := z + r • d

theorem ray_dist (z : ℂ) (hd : ‖d‖ = 1) (r : ℝ) : dist (ray z d r) z = |r| := by
  rw [dist_eq_norm,ray,add_sub_cancel_left,norm_smul,hd,mul_one,Real.norm_eq_abs]

theorem ray_deriv (hψ : ContDiff ℝ 1 ψ) (z d : ℂ) (r : ℝ) :
    deriv (ψ ∘ ray z d) r = partialD d ψ (ray z d r) := by
  have hr : HasDerivAt (ray z d) d r := by
    unfold ray
    simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const d).const_add z)
  exact (((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r hr).deriv

theorem ray_integral (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (z : ℂ) (hd : ‖d‖ = 1) :
    (∫ r : ℝ in Ioi 0, partialD d ψ (ray z d r)) = -ψ z := by
  have h : ContDiff ℝ 1 (ψ ∘ ray z d) := hψ.comp (by unfold ray; fun_prop)
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport ψ) from hc).isBounded.subset_closedBall z
  have h' : HasCompactSupport (ψ ∘ ray z d) := by
    apply HasCompactSupport.intro' (isCompact_Icc (a:=-R) (b:=R)) isClosed_Icc
    intro r hr
    change ψ (ray z d r) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact hr (abs_le.mp (by rw [← ray_dist z hd]; exact mem_closedBall.mp (hR hx)))
  simp_rw [← ray_deriv hψ]
  simpa [ray] using HasCompactSupport.integral_Ioi_deriv_eq h h' 0

def radial (ψ : ℂ → ℝ) (z : ℂ) (p : ℝ × ℝ) :=
  partialD (unit p.2) ψ (ray z (unit p.2) p.1)

theorem radial_integrable (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : ℂ) :
    IntegrableOn (radial ψ z) (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  have ht : Continuous (radial ψ z) := by
    have hd := hψ.continuous_fderiv one_ne_zero
    unfold radial partialD ray unit
    fun_prop
  have hf : HasCompactSupport (fderiv ℝ ψ) := hc.fderiv ℝ
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport (fderiv ℝ ψ)) from hf).isBounded.subset_closedBall z
  let A := Icc (-R) R ×ˢ Icc (-Real.pi) Real.pi
  have ha : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hi := (ht.continuousOn.integrableOn_compact ha (μ:=volume)).integrable_indicator ha.measurableSet
  refine hi.integrableOn.congr_fun ?_ (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  by_cases h : p ∈ A
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  have hq : ray z (unit p.2) p.1 ∉ tsupport (fderiv ℝ ψ) := by
    intro hx
    apply h
    have hr := mem_closedBall.mp (hR hx)
    rw [ray_dist z (unit_norm _)] at hr
    exact ⟨abs_le.mp hr,Ioo_subset_Icc_self hp.2⟩
  rw [radial,partialD,image_eq_zero_of_notMem_tsupport hq]
  rfl

theorem polar_radial (ψ : ℂ → ℝ) (z : ℂ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 • flux ψ z (z + Complex.polarCoord.symm p) = radial ψ z p := by
  have he : Complex.polarCoord.symm p = p.1 • unit p.2 := by
    rw [Complex.polarCoord_symm_apply,Complex.real_smul]
    rfl
  rw [he,smul_eq_mul]
  exact flux_radial ψ z (unit_norm p.2) hp

theorem polar_flux (ψ : ℂ → ℝ) (z : ℂ) :
    (∫ w, flux ψ z w) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, radial ψ z p := by
  let f := fun w => flux ψ z (z+w)
  have hh := Complex.integral_comp_polarCoord_symm f
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • f (Complex.polarCoord.symm p)) = ∫ w, f w at hh
  have he : (∫ w, f w) = ∫ w, flux ψ z w := integral_add_left_eq_self (flux ψ z) z
  exact (hh.trans he).symm.trans
    (setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p hp => polar_radial ψ z p hp.1))

theorem angular_integral (b : ℝ) :
    (∫ _ : ℝ in Ioo (-Real.pi) Real.pi, -b) = -(2 * Real.pi * b) := by
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  ring

theorem integrate_rays (f : ℝ × ℝ → ℝ) (s t : Set ℝ)
    (hf : IntegrableOn f (s ×ˢ t) volume) :
    (∫ p in s ×ˢ t, f p) = ∫ b in t, ∫ r in s, f (r,b) := by
  simp only [volume_eq_prod ℝ ℝ,← Measure.prod_restrict s t,IntegrableOn] at hf ⊢
  exact integral_prod_symm f hf

theorem radial_average (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : ℂ) :
    (∫ b in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0:ℝ), radial ψ z (r,b)) =
    -(2 * Real.pi * ψ z) := by
  simp only [radial]
  simp_rw [fun b => ray_integral hψ hc z (unit_norm b)]
  exact angular_integral (ψ z)

theorem flux_integral (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (z : ℂ) :
    (∫ w, flux ψ z w) = -(2 * Real.pi * ψ z) :=
  (polar_flux ψ z).trans ((integrate_rays (radial ψ z) _ _ (radial_integrable hψ hc z)).trans
    (radial_average hψ hc z))

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.unit_norm
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.components
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.flux_radial
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.ray_dist
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.ray_deriv
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.ray_integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.radial_integrable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.polar_radial
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.polar_flux
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.angular_integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.integrate_rays
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.radial_average
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.flux_integral
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
