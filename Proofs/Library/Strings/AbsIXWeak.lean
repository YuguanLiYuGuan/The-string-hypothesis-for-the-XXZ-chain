import StringsIX.AbsIXParts
import StringsIX.AbsIXGlue

/-! Two coordinate identities suffice to identify an L¹-local
potential up to an almost-everywhere additive constant. -/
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
open scoped ContDiff

variable {A B g h ψ : ℂ → ℝ} {U : Set ℂ} {v : ℂ}

theorem basis_expansion (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L I := by
  have he : v.re • (1:ℂ) + v.im • I = v := by
    simpa only [real_smul,mul_one] using re_add_im v
  exact (congrArg L he).symm.trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

theorem zero_all
    (h₀ : Integrable (fun x => A x * fderiv ℝ ψ x 1) ∧
      (∫ x, A x * fderiv ℝ ψ x 1) = 0)
    (h₁ : Integrable (fun x => A x * fderiv ℝ ψ x I) ∧
      (∫ x, A x * fderiv ℝ ψ x I) = 0) (v : ℂ) :
    (∫ x, A x * fderiv ℝ ψ x v) = 0 := by
  have e (x : ℂ) : A x * fderiv ℝ ψ x v =
      v.re * (A x * fderiv ℝ ψ x 1) + v.im * (A x * fderiv ℝ ψ x I) := by
    rw [basis_expansion _ v]; ring
  simp_rw [e]
  rw [integral_add (h₀.1.const_mul _) (h₁.1.const_mul _),integral_const_mul,integral_const_mul,
    h₀.2,h₁.2,mul_zero,mul_zero,zero_add]

theorem line_real {c x : ℂ} (hd : Direction B c x) : HasLineDerivAt ℝ B c.re x 1 := by
  unfold HasLineDerivAt
  simpa only [real_smul,mul_one] using hd 1

theorem line_imaginary {c x : ℂ} (hd : Direction B c x) :
    HasLineDerivAt ℝ B (-c.im) x I := by
  unfold HasLineDerivAt
  simpa only [real_smul,mul_I_re] using hd I

/-- No pointwise differentiability of the unknown A is needed. -/
theorem compare_on {D : ℂ → ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hb : ContinuousOn B U) (hd : ∀ x ∈ U, Direction B (D x) x)
    (ha : WeakDerivative 1 A g) (hi : WeakDerivative I A h)
    (he : ∀ᵐ x ∂volume, x ∈ U → g x = (D x).re ∧ h x = -(D x).im) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ U → A x = B x + c := by
  have hl : LocallyIntegrableOn (fun x => A x - B x) U volume :=
    (ha.1.locallyIntegrableOn _).sub (hb.locallyIntegrableOn ho.measurableSet)
  have hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ v : ℂ, (∫ y, (A y - B y) * fderiv ℝ ψ y v) = 0 := by
    intro ψ hψ hψc hs v
    have h₀ := subtract_weak (g := fun x => (D x).re) ho hb
      (fun x hx => line_real (hd x hx)) ha
      (he.mono fun x h hx => (h hx).1.symm) (hψ.of_le (by simp)) hψc hs
    have h₁ := subtract_weak (g := fun x => -(D x).im) ho hb
      (fun x hx => line_imaginary (hd x hx)) hi
      (he.mono fun x h hx => (h hx).2.symm) (hψ.of_le (by simp)) hψc hs
    exact zero_all (A := fun x => A x - B x) h₀ h₁ v
  obtain ⟨c,hc⟩ := ae_eq_const_on_of_weakDeriv_eq_zero ho hc hl hw
  refine ⟨c,?_⟩
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hc] with x hx h
  exact sub_eq_iff_eq_add'.mp (hx h)

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.basis_expansion
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.zero_all
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.line_real
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.line_imaginary
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.compare_on
end XXZ.StringsIX.Resonance.Opp.Absolute
end
