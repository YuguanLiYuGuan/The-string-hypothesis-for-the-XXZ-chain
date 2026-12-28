import StringsIX.BoundaryProduct
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Nonstationarity at resonance. For open ends we differentiate
the difference of the two top coefficients and multiply by
(1+t)(1-t). For twists we differentiate the inverse power. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Complex Filter
open scoped Topology
set_option maxHeartbeats 800000
variable {s : ℕ} {t v k : ℂ}

def defect (s : ℕ) (v t : ℂ) :=
  coeff t v ^ s - coeff (-t) (-v) ^ s

theorem coeff_deriv (t v : ℂ) : HasDerivAt (fun u => coeff u v) ((1+v)/4) t := by
  simpa only [one_mul,coeff] using! (((hasDerivAt_id' t).const_add 1).mul_const (1+v)).div_const 4

theorem defect_ne (hs : 0 < s) (he : defect s v t = 0) (hn : coeff t v ≠ 0) :
    ∃ u : ℂ, HasDerivAt (defect s v) u t ∧ u ≠ 0 := by
  have h : HasDerivAt (fun x : ℂ => coeff (-x) (-v)) (-((1 + -v)/4)) t := by
    have hm := (coeff_deriv (-t) (-v)).comp t (hasDerivAt_id' t).neg
    rw [mul_neg_one] at hm
    exact hm
  refine ⟨_,((coeff_deriv t v).fun_pow s).sub (h.fun_pow s),?_⟩
  have hr : coeff (-t) (-v)^s = coeff t v ^ s := (sub_eq_zero.mp he).symm
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have H (x y : ℂ) : coeff x y^(s-1) * ((1+y)/4) * (1+x) = coeff x y^s := by
    rw [mul_assoc, show (1+y)/4*(1+x) = coeff x y by unfold coeff; ring,
        ← pow_succ,Nat.sub_add_cancel hs]
  intro hz
  apply mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hs') (pow_ne_zero s hn)
  linear_combination
    (1+t)*(1-t)*hz - s*(1-t)*H t v - s*(1+t)*H (-t) (-v) - s*(1+t)*hr

theorem twist_ne (hs : 0 < s) (ht : t ≠ 0) (hk : k ≠ 0) :
    ∃ u : ℂ, HasDerivAt (fun z : ℂ => k / z^s) u t ∧ u ≠ 0 := by
  refine ⟨_,(hasDerivAt_const t k).div ((hasDerivAt_id' t).fun_pow s) (pow_ne_zero s ht),?_⟩
  have h0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [zero_mul,zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hk
    (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero _ ht)) one_ne_zero))) (pow_ne_zero _ (pow_ne_zero _ ht))

#print axioms defect_ne
#print axioms twist_ne
end XXZ.StringsIX.Boundary
end
