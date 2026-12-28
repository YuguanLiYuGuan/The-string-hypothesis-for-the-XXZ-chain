import StringsIX.TerminalOrbit
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Odd source derivative of the extra-site closure. The
common interior multiplier cancels even when it has nonzero slope. -/
noncomputable section
namespace XXZ.StringsIX.Terminal
open Complex Filter
open scoped Topology
variable {s : ℕ} {η r : ℂ}

theorem orbit_deriv (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (r : ℂ) :
    DifferentiableAt ℂ (orbit s η) r := by
  simp_rw [funext (orbit_eq hs ho)]
  unfold arg0
  fun_prop

def ratio (s : ℕ) (η r ε : ℂ) := orbit s η (r-ε)/orbit s η r
theorem ratio_diff (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s) (r : ℂ) :
    HasDerivAt (ratio s η r) (-(deriv (orbit s η) r / orbit s η r)) 0 := by
  have h := ((orbit_deriv hs ho (r-0)).hasDerivAt.comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).const_sub r)).div_const (orbit s η r)
  rw [sub_zero,mul_neg_one,neg_div] at h
  exact h

def rhs (s : ℕ) (η r γ sign a : ℂ) (R T : ℂ → ℂ) (ε : ℂ) :=
  R ε * T ε + sign * (exp (-γ) + exp γ * ratio s η r ε) * a

theorem odd_closure (hs : 0 < s) (ho : IsPrimitiveRoot (exp (2*η)) s)
    (r γ sign a : ℂ) {R T U : ℂ → ℂ} {d t u : ℂ}
    (h : HasDerivAt R d 0) (hr : R 0 = 1)
    (ht : HasDerivAt T t 0) (hu : HasDerivAt U u 0) (he : T 0 = U 0) :
    HasDerivAt (rhs s η r γ sign a R T - rhs s η r (-γ) sign a R U)
      (t-u - 2*sign*sinh γ*(deriv (orbit s η) r / orbit s η r)*a) 0 := by
  have hd (y : ℂ) := ((((ratio_diff hs ho r).const_mul (exp y)).const_add
    (exp (-y))).const_mul sign).mul_const a
  apply (((h.mul ht).add (hd γ)).sub ((h.mul hu).add (hd (-γ)))).congr_deriv
  rw [he,hr,sinh]
  ring

theorem cancel_even {A B C : ℂ → ℂ} {a b c : ℂ}
    (ha : HasDerivAt A a 0) (hb : HasDerivAt B b 0) (hc : HasDerivAt C c 0)
    (h : A 0 = 1) (he : B 0 = C 0) :
    HasDerivAt (A*B-A*C) (b-c) 0 := by
  apply ((ha.mul hb).sub (ha.mul hc)).congr_deriv
  rw [h,he]
  ring

#print axioms ratio_diff
#print axioms odd_closure
#print axioms cancel_even
end XXZ.StringsIX.Terminal
end
