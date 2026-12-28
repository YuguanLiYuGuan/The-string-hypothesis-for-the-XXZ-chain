import Positive
import Triangle

/-! Domination on the actual product space and equality at the two atoms. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

def modulus (f : H) : RSpace := (Lp.memLp f).norm.toLp _
theorem modulus_ae (f : H) : ⇑(modulus f) =ᵐ[siteLaw] fun s => ‖f s‖ :=
  (Lp.memLp f).norm.coeFn_toLp

theorem modulus_pos (f : H) : 0 ≤ modulus f := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [modulus_ae f] with s hs
  exact (norm_nonneg _).trans_eq hs.symm

theorem modulus_ne {f : H} (hf : f ≠ 0) : modulus f ≠ 0 := by
  intro he
  have h := modulus_ae f
  rw [he] at h
  apply hf
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero ℝ 2 siteLaw,Lp.coeFn_zero ℂ 2 siteLaw] with s hs hr hc
  rw [hc]
  exact norm_eq_zero.mp (hs.symm.trans hr)

def tilt (b Δ z θ : ℝ) := oneStep b Δ (z + θ * Complex.I)
@[simp] theorem tilt_zero (b Δ z : ℝ) : tilt b Δ z 0 = oneStep b Δ z := by simp [tilt]

def weighted (b Δ z θ : ℝ) (f : H) (s : Triple) (q : Record × Bool) :=
  link b Δ (z + θ * Complex.I) s (s.2.1,q) * f (s.2.1,q)

theorem weighted_int (b Δ z θ : ℝ) (f : H) :
    ∀ᵐ s ∂siteLaw, Integrable (weighted b Δ z θ f s) tailLaw :=
  row_integrable _ _ _ (Lp.memLp f)

theorem weighted_ae (b Δ z θ : ℝ) (f : H) :
    ⇑(tilt b Δ z θ f) =ᵐ[siteLaw] fun s => ∫ q, weighted b Δ z θ f s q ∂tailLaw :=
  oneStep_ae _ _ _ _

theorem weighted_norm (b Δ z θ : ℝ) (f : H) :
    ⇑(realStep b Δ z (modulus f)) =ᵐ[siteLaw]
      fun s => ∫ q, ‖weighted b Δ z θ f s q‖ ∂tailLaw := by
  filter_upwards [realStep_ae b Δ z _ (modulus_ae f)] with s hs
  simp only [hs, realRow, weighted, norm_mul, twist_norm]

theorem domination (b Δ z θ : ℝ) (f : H) :
    modulus (tilt b Δ z θ f) ≤ realStep b Δ z (modulus f) := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [modulus_ae (tilt b Δ z θ f), weighted_ae b Δ z θ f,
    weighted_norm b Δ z θ f] with s hm hs hn
  rw [hm,hs,hn]
  exact norm_integral_le_integral_norm _

theorem modulus_smul (μ : ℂ) (f : H) : modulus (μ • f) = ‖μ‖ • modulus f := by
  apply Lp.ext
  filter_upwards [modulus_ae (μ • f), Lp.coeFn_smul μ f, modulus_ae f,
    Lp.coeFn_smul ‖μ‖ (modulus f)] with s hs he hf hm
  rw [hs,he,Pi.smul_apply,smul_eq_mul,norm_mul,hm,Pi.smul_apply,smul_eq_mul,hf]

theorem loop_phase {b Δ z θ : ℝ} {f : H} {μ : ℂ}
    (hf : tilt b Δ z θ f = μ • f)
    (he : modulus (tilt b Δ z θ f) = realStep b Δ z (modulus f))
    (n : Bool) (hn : f (base n) ≠ 0) :
    (if n then Complex.exp (θ * Complex.I) else 1) * (‖μ‖ : ℂ) = μ := by
  let p := weighted b Δ z θ f (base n)
  have hi : Integrable p tailLaw := at_atom (mass_base n) (weighted_int b Δ z θ f)
  have hv : tilt b Δ z θ f (base n) = ∫ q, p q ∂tailLaw :=
    at_atom (mass_base n) (weighted_ae b Δ z θ f)
  have hx : (∫ q, p q ∂tailLaw) = μ * f (base n) := by
    rw [← hv,hf]
    exact at_atom (mass_base n) (Lp.coeFn_smul μ f)
  have hnorm : ‖∫ q, p q ∂tailLaw‖ = ∫ q, ‖p q‖ ∂tailLaw := by
    rw [← hv]
    exact (at_atom (mass_base n) (modulus_ae _)).symm.trans (by
      rw [he]
      exact at_atom (mass_base n) (weighted_norm b Δ z θ f))
  have ha := at_atom (mass_tail n) (integral_phase hi hnorm)
  have hw : ‖p (empty,n)‖ = rate b Δ z (base n) (base n) * ‖f (base n)‖ := by
    simp [p, weighted, twist_norm, base]
  rw [hx,hw,norm_mul,Complex.ofReal_mul,Complex.ofReal_mul] at ha
  have heq : p (empty,n) = ↑(rate b Δ z (base n) (base n)) *
      (if n then Complex.exp (θ * Complex.I) else 1) * f (base n) := by
    simp [p,weighted,link_twisted,base]
  rw [heq] at ha
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (empty_to_empty b Δ z n n).ne') hn)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)))
  linear_combination ha

end XXZ.AnnalsGibbs.Original
