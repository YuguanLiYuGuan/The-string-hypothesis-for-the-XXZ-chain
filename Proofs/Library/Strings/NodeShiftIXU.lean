import StringsIX.NodeShiftIXScalar
import Mathlib.Analysis.Calculus.LogDeriv

/-! The (B* A') term in (N) on a fixed eigenline. Only the two
edge weights enter the denominator. The fixed-frame identity holds
even when one of the fused eigenvalues is zero. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
variable {τ : ℂ → ℂ} {v : ℂ}

def nodeU : c.Mat := (c.h 0 0*c.h 0 c.s)⁻¹ • (c.Bstar * derivM c.A)

theorem auxU_numerator (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i (c.Bstar * derivM c.A) =
      c.spec c.t (f i) 0 1 c.s * deriv (fun z => c.spec c.t (f i) z 0 c.s) 0 := by
  have hb (l : c.Site) : c.Bstar *ᵥ (V l).ofLp =
      c.spec c.t (f l) 0 1 c.s • (V l).ofLp := c.fixed_fused hf 0 l 1 c.s
  have ha : c.element V i (derivM c.A) =
      deriv (fun z => c.spec c.t (f i) z 0 c.s) 0 := c.fixed_diff hf i 0 c.s
  rw [c.left_factor hb,ha]

theorem auxU_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i ((c.h 0 0*c.h 0 c.s)⁻¹ • (c.Bstar * derivM c.A)) = c.auxU (f i) := by
  rw [map_smul,smul_eq_mul,c.auxU_numerator hf i,auxU,div_eq_inv_mul]

theorem nodeU_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i c.nodeU = c.auxU (f i) := c.auxU_element hf i

def shiftU (τ : ℂ → ℂ) (v : ℂ) :=
  if h : (c.w+v).re ≠ 0 then (c.observe (c.w+v) h).auxU τ else 0

theorem shiftU_zero (τ : ℂ → ℂ) : c.shiftU τ 0 = c.auxU τ := by
  rw [shiftU,dite_eq_left c.node_zero,c.observe_zero]

theorem shiftU_formula (τ : ℂ → ℂ) (hv : (c.w+v).re ≠ 0) :
    c.shiftU τ v =
      c.spec c.t τ v 1 c.s * deriv (fun z => c.spec c.t τ z 0 c.s) v /
        (c.h (0,v) 0 * c.h (0,v) c.s) := by
  rw [shiftU,dite_eq_left hv,auxU,c.observe_h_zero hv,c.observe_h_zero hv]
  rw [← c.observe_spec_zero hv τ,← c.observe_spec_deriv hv τ]
  rfl

theorem analytic_shiftU (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) : AnalyticAt ℂ (c.shiftU (f i)) v := by
  have h := c.node_fixed_analytic hf i hv
  apply (((h 1 c.s).mul (h 0 c.s).deriv).div
    ((c.node_h_analytic hv 0).mul (c.node_h_analytic hv c.s))
    (mul_ne_zero (c.node_h_ne hv 0) (c.node_h_ne hv c.s))).congr
  exact (c.node_away hv).mono fun z hz => (c.shiftU_formula (f i) hz).symm

theorem shiftU_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) :
    let d := c.observe (c.w+v) hv
    d.element V i d.nodeU = c.shiftU (f i) v := by
  rw [shiftU,dite_eq_left hv]
  exact (c.observe (c.w+v) hv).nodeU_element hf i

theorem observe_product (hv : (c.w+v).re ≠ 0) (τ : ℂ → ℂ) :
    (c.observe (c.w+v) hv).product τ =
      c.spec c.t τ v 0 c.s * c.spec c.t τ v 1 c.s /
        (c.h (0,v) 0 * c.h (0,v) c.s) := by
  rw [product_spec,c.observe_h_zero hv,c.observe_h_zero hv]
  rw [← c.observe_spec_zero hv τ 0,← c.observe_spec_zero hv τ 1]
  rfl

private theorem nodeU_clear (A B D h k : ℂ) :
    A * (B * D / (h*k)) = A * B / (h*k) * D := by ring

theorem auxU_cleared (τ : ℂ → ℂ) :
    c.spec c.t τ 0 0 c.s * c.auxU τ =
      c.product τ * deriv (fun z => c.spec c.t τ z 0 c.s) 0 := by
  rw [auxU,c.product_spec]
  exact nodeU_clear _ _ _ _ _

theorem auxU_logDeriv (hA : c.spec c.t τ 0 0 c.s ≠ 0) :
    c.auxU τ = c.product τ * logDeriv (fun z => c.spec c.t τ z 0 c.s) 0 := by
  rw [logDeriv_apply,← mul_div_assoc,← c.auxU_cleared τ,mul_div_cancel_left₀ _ hA]

private theorem nodeU_ratio {h k : ℂ} (hh : h ≠ 0) (hk : k ≠ 0) (A B D G : ℂ) :
    B * D / (h*k) = B/k * (D/h - A/h * (G/h)) + A*B/(h*k) * (G/h) := by
  field_simp
  ring

/-- The derivative of A/h removes the extensive factor h. There
is no division by A. This identity includes its zeros. -/
theorem auxU_normalized (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.auxU (f i) =
      c.spec c.t (f i) 0 1 c.s / c.h 0 c.s *
        deriv (fun z => c.spec c.t (f i) z 0 c.s / c.h (0,z) 0) 0 +
      c.product (f i)*logSlope c.base := by
  have ht := (node_quotient_deriv 1
    (c.node_fixed_analytic hf i c.node_zero 0 c.s).differentiableAt
    (c.node_h_analytic c.node_zero 0).differentiableAt (c.node_h_ne c.node_zero 0)).deriv
  simp only [one_mul] at ht
  rw [ht,c.product_spec,auxU,logSlope,slope_deriv]
  exact nodeU_ratio (c.h_ne 0) (c.h_ne c.s) _ _ _ _

#print axioms XXZ.StringsIX.Resonance.Model.auxU_numerator
#print axioms XXZ.StringsIX.Resonance.Model.auxU_element
#print axioms XXZ.StringsIX.Resonance.Model.nodeU_element
#print axioms XXZ.StringsIX.Resonance.Model.shiftU_formula
#print axioms XXZ.StringsIX.Resonance.Model.analytic_shiftU
#print axioms XXZ.StringsIX.Resonance.Model.shiftU_element
#print axioms XXZ.StringsIX.Resonance.Model.observe_product
#print axioms XXZ.StringsIX.Resonance.Model.auxU_cleared
#print axioms XXZ.StringsIX.Resonance.Model.auxU_logDeriv
#print axioms XXZ.StringsIX.Resonance.Model.auxU_normalized
end XXZ.StringsIX.Resonance.Model
end
