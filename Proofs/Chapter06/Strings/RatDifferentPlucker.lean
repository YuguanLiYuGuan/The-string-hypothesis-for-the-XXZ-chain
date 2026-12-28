import StringsIX.RatDifferentImpurity
import StringsIX.RatDifferentChain

/-! The two Plücker identities used at fixed b, before and after
differentiation. The coefficients of the exponential sums come from
these identities, including the derivative of the common factor. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {η : ℂ} {d : ℕ}

def exponential (f g : ℂ → ℂ) (b z : ℂ) := exp (b * (f z - g z))

theorem exponential_mul (f g : ℂ → ℂ) (b z : ℂ) :
    exp (b * f z) = exp (b * g z) * exponential f g b z := by
  rw [exponential,← exp_add]
  congr 1
  ring

theorem scalar_split {A B U V X Y W T N L M E : ℂ} (hw : W ≠ 0)
    (h : W * X = A * (N * E) + B * N)
    (ht : T * X + W * Y = (U + L * A) * (N * E) + (V + M * B) * N) :
    X = N/W * (A*E+B) ∧
      Y = N/W * ((U+(L-M)*A)*E+V+(M-T/W)*(A*E+B)) := by
  constructor
  · rw [div_mul_eq_mul_div,eq_div_iff hw]
    linear_combination h
  field_simp
  linear_combination W * ht - T * h

namespace Impurity
variable {I : Impurity η}

/-- F_{0,d} and ∂_b F_{0,d}, with F_{0,1} and F_{-1,0} evaluated
by the d = 1 formula. The first identity also holds for d = 1. -/
structure Plucker (I : Impurity η) (f g : ℂ → ℂ) (b : ℂ) : Prop where
  at_b : ∀ d : ℕ, 0 < d → ∀ᶠ z in 𝓝[≠] (0:ℂ),
    I.F (-1) 1 z * I.F 0 d z =
      I.F (-1) d z * exp (b*f z) + I.F 1 d z * exp (b*g z)
  derivative : ∀ d : ℕ, 0 < d → ∀ᶠ z in 𝓝[≠] (0:ℂ),
    I.Fb (-1) 1 z * I.F 0 d z + I.F (-1) 1 z * I.Fb 0 d z =
      (I.Fb (-1) d z + f z * I.F (-1) d z) * exp (b*f z) +
      (I.Fb 1 d z + g z * I.F 1 d z) * exp (b*g z)

def common (I : Impurity η) (g : ℂ → ℂ) (b z : ℂ) := exp (b*g z) / I.F (-1) 1 z
def commonLog (I : Impurity η) (g : ℂ → ℂ) (z : ℂ) := g z - I.Fb (-1) 1 z / I.F (-1) 1 z

theorem common_ne (I : Impurity η) (g : ℂ → ℂ) (b : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), I.common g b z ≠ 0 := by
  filter_upwards [I.nonzero (show (-1:ℤ) < 1 by decide) (by decide) (by decide)] with z hz
  exact div_ne_zero (exp_ne_zero _) hz

theorem common_meromorphic (I : Impurity η) (hg : MeromorphicAt g 0) :
    MeromorphicAt (I.commonLog g) 0 :=
  hg.sub ((I.analytic_b (-1) 1 (by decide) (by decide) (by decide)).meromorphicAt.div
    (I.analytic (-1) 1 (by decide) (by decide) (by decide)).meromorphicAt)

theorem Plucker.split (h : I.Plucker f g b) (hm : MeromorphicAt (f-g) 0) (hd : 0 < d) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ),
      I.F 0 d z = I.common g b z * (I.form (f-g) hm d).eval (exponential f g b) z ∧
      I.Fb 0 d z = I.common g b z * ((I.form (f-g) hm d).dot (exponential f g b) z +
        I.commonLog g z * (I.form (f-g) hm d).eval (exponential f g b) z) := by
  filter_upwards [h.at_b d hd,h.derivative d hd,
    I.nonzero (show (-1:ℤ) < 1 by decide) (by decide) (by decide)] with z hv ht hw
  rw [exponential_mul f g] at hv ht
  simp only [Form.eval,Form.dot,form,max_eq_left (show 1 ≤ d from hd)]
  exact scalar_split hw hv ht

/-- Continuation to δ = -2η. The equations involving the previous
dimension are derived from the shifted indices, not assumed. -/
structure Region (p : Form) (η : ℂ) where
  U : Set ℂ
  connected : IsPreconnected U
  puncture : U ∈ 𝓝[≠] (0:ℂ)
  atShift : ∀ᶠ z in 𝓝[≠] (0:ℂ), z + -(2*η) ∈ U
  analytic : AnalyticOnNhd ℂ p.residual U

def Plucker.shift (h : I.Plucker f g b) (hm : MeromorphicAt (f-g) 0)
    (hg : MeromorphicAt g 0) (hs : MeromorphicAt (fun z => (f-g) (z + -(2*η))) 0)
    (hd : 2 ≤ d) (r : Region (I.form (f-g) hm (d+1)) η) :
    Form.Shift (I.form (f-g) hm d) (I.form (f-g) hm (d+1)) (exponential f g b) (-(2*η)) where
  domain := r.U
  connected := r.connected
  puncture := r.puncture
  atShift := r.atShift
  analytic := r.analytic
  mA := by
    simp only [I.shift_A]
    exact (I.analytic (-2) d (by omega) (by decide) (by omega)).meromorphicAt
  mU := by
    simp only [I.shift_U]
    exact (I.analytic_b (-2) d (by omega) (by decide) (by omega)).meromorphicAt.add
      (hs.mul (I.analytic (-2) d (by omega) (by decide) (by omega)).meromorphicAt)
  nzA := by
    simp only [I.shift_A]
    exact I.nonzero (by omega) (by decide) (by omega)
  C := I.common g b
  H := I.commonLog g
  mH := I.common_meromorphic hg
  nzC := I.common_ne g b
  previous := by
    simp only [I.shift_B]
    exact (h.split hm (show 0 < d by omega)).mono fun _ hz => hz.1
  previous_dot := by
    simp only [I.shift_V]
    exact (h.split hm (show 0 < d by omega)).mono fun _ hz => hz.2

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.scalar_split
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Plucker.split
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Plucker.shift
end XXZ.AnnalsGibbs.Distinct
end
