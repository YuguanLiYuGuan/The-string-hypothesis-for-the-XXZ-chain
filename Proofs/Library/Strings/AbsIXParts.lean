import StringsIX.JoinWeak
import StringsIX.OppIXPrimitiveDirection

/-! Subtract a classical primitive from a weak potential on an open
set. We differentiate only the product with the compact test, so no
extension of the classical formula through the singular axis is needed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000


open MeasureTheory
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.StringsIX.Resonance.Opp.Primitive

variable {A B g h ψ : ℂ → ℝ} {U : Set ℂ} {v : ℂ}

theorem outside {x : ℂ} (hx : x ∉ tsupport ψ) (B : ℂ → ℝ) :
    (fun w => B w * ψ w) =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [(isClosed_tsupport ψ).isOpen_compl.eventually_mem hx] with w hw
  rw [image_eq_zero_of_notMem_tsupport hw,mul_zero]

theorem product_integrable (ho : IsOpen U) (hb : ContinuousOn B U)
    (hp : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun w => B w * ψ w) := by
  have h : Continuous (fun w => B w * ψ w) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact (hb.continuousAt (ho.mem_nhds (hs hx))).mul hp.continuousAt
    exact continuousAt_const.congr (outside hx B).symm
  exact h.integrable_of_hasCompactSupport hc.mul_left

theorem weak_product (ho : IsOpen U) (hb : ContinuousOn B U)
    (hd : ∀ x ∈ U, HasLineDerivAt ℝ B (g x) x v)
    (hg : ∀ᵐ x ∂volume, x ∈ U → g x = h x) (hi : LocallyIntegrable h)
    (hp : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x, B x * fderiv ℝ ψ x v) = -(∫ x, h x * ψ x) := by
  let φ (x : ℂ) := fderiv ℝ ψ x v
  let D (x : ℂ) := g x * ψ x + B x * φ x
  have hl : (fun x => g x * ψ x) =ᵐ[volume] (fun x => h x * ψ x) := by
    filter_upwards [hg] with x hx
    by_cases he : x ∈ tsupport ψ
    · rw [hx (hs he)]
    rw [image_eq_zero_of_notMem_tsupport he,mul_zero,mul_zero]
  have h₀ : Integrable (fun x => h x * ψ x) :=
    hi.integrable_smul_right_of_hasCompactSupport hp.continuous hc
  have h₁ := h₀.congr hl.symm
  have ht : Continuous φ :=
    (hp.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₂ := product_integrable ho hb ht (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have h₃ := product_integrable ho hb hp.continuous hc hs
  have hD : Integrable D := h₁.add h₂
  have he (x : ℂ) : HasLineDerivAt ℝ (fun w => B w * ψ w) (D x) x v := by
    by_cases hx : x ∈ tsupport ψ
    · have hb' := hd x (hs hx)
      have hψ := ((hp.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v
      unfold HasLineDerivAt at hb' hψ ⊢
      simpa only [Pi.mul_def,zero_smul,add_zero,D,φ] using! hb'.mul hψ
    have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun he => hx (tsupport_fderiv_apply_subset ℝ v he))
    have hz : D x = 0 := by simp [D,hφ,image_eq_zero_of_notMem_tsupport hx]
    rw [hz]
    exact ((hasFDerivAt_const (0:ℝ) x (𝕜:=ℝ)).hasLineDerivAt v).congr_of_eventuallyEq
      (outside hx B)
  have hzero : (∫ x, D x) = 0 := by
    have h := parts (s := ∅) (f := fun _ => (1:ℝ)) (f' := fun _ => 0)
      (g := fun w => B w * ψ w) (g' := D) (v := v) (by simp)
      (by simpa only [one_mul] using hD) (by simpa only [one_mul] using h₃)
      countable_empty (fun x _ => (hasFDerivAt_const (1:ℝ) x (𝕜:=ℝ)).hasLineDerivAt v) he
    simpa using h
  change (∫ x, g x * ψ x + B x * φ x) = 0 at hzero
  rw [integral_add h₁ h₂,integral_congr_ae hl] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

theorem subtract_weak (ho : IsOpen U) (hb : ContinuousOn B U)
    (hd : ∀ x ∈ U, HasLineDerivAt ℝ B (g x) x v)
    (ha : WeakDerivative v A h) (he : ∀ᵐ x ∂volume, x ∈ U → g x = h x)
    (hp : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => (A x-B x) * fderiv ℝ ψ x v) ∧
    (∫ x, (A x-B x) * fderiv ℝ ψ x v) = 0 := by
  have ht : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hp.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₁ : Integrable (fun x => A x * fderiv ℝ ψ x v) :=
    ha.1.integrable_smul_right_of_hasCompactSupport ht (hc.fderiv_apply ℝ v)
  have h₂ := product_integrable ho hb ht (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  simp only [sub_mul]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,ha.2.2 ψ hp hc,weak_product ho hb hd he ha.2.1 hp hc hs,sub_self]

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.outside
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.product_integrable
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.weak_product
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.subtract_weak
end XXZ.StringsIX.Resonance.Opp.Absolute
end
