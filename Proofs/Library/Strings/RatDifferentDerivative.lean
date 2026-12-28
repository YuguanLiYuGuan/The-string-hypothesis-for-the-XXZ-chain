import StringsIX.RatDifferentPlucker
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiate the Plücker identity in the real parameter b. For each
fixed spectral argument its neighborhood in b may be different. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {η : ℂ} {t : ℝ}

theorem real_exp_deriv (x : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => exp (y*x)) (exp (t*x)*x) t := by
  simpa using ((((hasDerivAt_id' t).ofReal_comp).mul_const x).cexp)

theorem differentiated {A B X W : ℝ → ℂ} {U V Y T f g : ℂ}
    (ha : HasDerivAt A U t) (hb : HasDerivAt B V t)
    (hx : HasDerivAt X Y t) (hw : HasDerivAt W T t)
    (he : ∀ᶠ u in 𝓝 t, W u * X u = A u * exp (u*f) + B u * exp (u*g)) :
    T * X t + W t * Y = (U + f * A t) * exp (t*f) + (V + g * B t) * exp (t*g) := by
  have h := (ha.fun_mul (real_exp_deriv f t)).fun_add (hb.fun_mul (real_exp_deriv g t))
  have hh := (hw.fun_mul hx).unique (h.congr_of_eventuallyEq he)
  linear_combination hh

namespace Impurity

structure Family (I : Impurity η) (t : ℝ) (f g : ℂ → ℂ) where
  Z : ℝ → ℕ → ℂ → ℂ
  at_t : Z t = I.Z
  deriv : ∀ i j : ℤ, i ≤ j → ∀ᶠ z in 𝓝[≠] (0:ℂ),
    HasDerivAt (fun u => minor (Z u) η i j z) (I.Fb i j z) t
  relation : ∀ d : ℕ, 0 < d → ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ᶠ u in 𝓝 t,
    minor (Z u) η (-1) 1 z * minor (Z u) η 0 d z =
      minor (Z u) η (-1) d z * exp (u*f z) + minor (Z u) η 1 d z * exp (u*g z)

theorem Family.plucker {I : Impurity η} (h : I.Family t f g) : I.Plucker f g (t:ℂ) where
  at_b := by
    intro d hd
    filter_upwards [h.relation d hd] with z hz
    have he := hz.self_of_nhds
    rw [h.at_t] at he
    exact he
  derivative := by
    intro d hd
    filter_upwards [h.relation d hd,h.deriv (-1) d (by omega),h.deriv 1 d (by omega),
      h.deriv 0 d (by omega),h.deriv (-1) 1 (by decide)] with z he hA hB hX hW
    have hh := differentiated (f:=f z) (g:=g z) hA hB hX hW he
    rw [h.at_t] at hh
    exact hh
end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.real_exp_deriv
#print axioms XXZ.AnnalsGibbs.Distinct.differentiated
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Family.plucker
end XXZ.AnnalsGibbs.Distinct
end
