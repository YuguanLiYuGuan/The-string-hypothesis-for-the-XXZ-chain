import StringsIX.ResonanceScalar
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Center w at the chosen observation point. The first variable is κ
and the second is the increment of w. The same branch is used on the
three lines (κ,0), (κ,κ), (κ,-κ). -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open Filter
open scoped Topology
abbrev Germ := ℂ × ℂ → ℂ
def horizontal (f : Germ) (z : ℂ) := f (z,0)
def plus (f : Germ) (z : ℂ) := f (z,z)
def minus (f : Germ) (z : ℂ) := f (z,-z)
def speed (f : Germ) := fderiv ℂ f 0 (1,0)
def slope (f : Germ) := fderiv ℂ f 0 (0,1)
def logSlope (f : Germ) := slope f / f 0

theorem horizontal_deriv {f : Germ} (h : DifferentiableAt ℂ f 0) :
    HasDerivAt (horizontal f) (speed f) 0 :=
  h.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (z,(0:ℂ))) (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ)))

theorem plus_deriv {f : Germ} (h : DifferentiableAt ℂ f 0) :
    HasDerivAt (plus f) (speed f + slope f) 0 := by
  have d := (hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
  have d' := h.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (z,z)) (0:ℂ) d
  rw [show ((1,1):ℂ × ℂ) = (1,0)+(0,1) by ext <;> simp, map_add] at d'
  exact d'

theorem minus_deriv {f : Germ} (h : DifferentiableAt ℂ f 0) :
    HasDerivAt (minus f) (speed f - slope f) 0 := by
  have d := (hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ)).neg
  have hp : HasFDerivAt f (fderiv ℂ f 0) ((0:ℂ),-(0:ℂ)) := by
    rw [neg_zero]; exact h.hasFDerivAt
  have d' := hp.comp_hasDerivAt (f:=fun z : ℂ => (z,-z)) (0:ℂ) d
  rw [show ((1,-1):ℂ × ℂ) = (1,0)-(0,1) by ext <;> simp, map_sub] at d'
  exact d'

theorem plus_ratio {f : Germ} (h : DifferentiableAt ℂ f 0) (hn : f 0 ≠ 0) :
    HasDerivAt (plus f / horizontal f) (logSlope f) 0 :=
  shifted (plus_deriv h) (horizontal_deriv h) rfl hn

theorem minus_ratio {f : Germ} (h : DifferentiableAt ℂ f 0) (hn : f 0 ≠ 0) :
    HasDerivAt (minus f / horizontal f) (-logSlope f) 0 := by
  rw [logSlope,← neg_div]
  exact shifted (by rw [← sub_eq_add_neg]; exact minus_deriv h)
    (horizontal_deriv h) (by simp [minus,horizontal]) hn

theorem sqrt_ratio {h : Germ} (hd : DifferentiableAt ℂ h 0) (hn : h 0 ≠ 0)
    {r : ℂ → ℂ} (hr : DifferentiableAt ℂ r 0) (hr0 : r 0 = 1)
    (hs : ∀ᶠ z in 𝓝 0, r z * r z = minus h z / horizontal h z) :
    HasDerivAt r (-logSlope h / 2) 0 :=
  root hr.hasDerivAt hr0 (minus_ratio hd hn) hs

#print axioms horizontal_deriv
#print axioms plus_deriv
#print axioms minus_deriv
#print axioms plus_ratio
#print axioms minus_ratio
#print axioms sqrt_ratio
end XXZ.StringsIX.Resonance
end
