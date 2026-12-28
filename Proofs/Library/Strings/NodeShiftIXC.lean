import StringsIX.NodeShiftIXScalar
import StringsIX.LowerIXIdentify

/-! The lower term in (Nav). The spectral derivative in auxC' only
differentiates the numerator. The complex derivative of the actual
normalized lower term also differentiates the denominator. -/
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

def shiftC (τ : ℂ → ℂ) (v : ℂ) :=
  if h : (c.w+v).re ≠ 0 then (c.observe (c.w+v) h).auxC τ else 0

def shiftC' (τ : ℂ → ℂ) (v : ℂ) :=
  if h : (c.w+v).re ≠ 0 then (c.observe (c.w+v) h).auxC' τ else 0

theorem shiftC_zero (τ : ℂ → ℂ) : c.shiftC τ 0 = c.auxC τ := by
  rw [shiftC,dite_eq_left c.node_zero,c.observe_zero]

theorem shiftC'_zero (τ : ℂ → ℂ) : c.shiftC' τ 0 = c.auxC' τ := by
  rw [shiftC',dite_eq_left c.node_zero,c.observe_zero]

theorem shiftC_formula (τ : ℂ → ℂ) (hv : (c.w+v).re ≠ 0) :
    c.shiftC τ v = c.omega * c.spec c.t τ v 1 (c.s-1) / c.h (0,v) 0 := by
  rw [shiftC,dite_eq_left hv,auxC,c.observe_h_zero hv]
  rw [← c.observe_spec_zero hv τ]
  rfl

theorem shiftC'_formula (τ : ℂ → ℂ) (hv : (c.w+v).re ≠ 0) :
    c.shiftC' τ v =
      c.omega * deriv (fun z => c.spec c.t τ z 1 (c.s-1)) v / c.h (0,v) 0 := by
  rw [shiftC',dite_eq_left hv,auxC',c.observe_h_zero hv]
  rw [← c.observe_spec_deriv hv τ]
  rfl

theorem analytic_shiftC (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) : AnalyticAt ℂ (c.shiftC (f i)) v := by
  have hn := c.node_fixed_analytic hf i hv 1 (c.s-1)
  apply (((analyticAt_const (v:=c.omega)).mul hn).div
    (c.node_h_analytic hv 0) (c.node_h_ne hv 0)).congr
  exact (c.node_away hv).mono fun z hz => (c.shiftC_formula (f i) hz).symm

theorem analytic_shiftC' (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) : AnalyticAt ℂ (c.shiftC' (f i)) v := by
  have hn := c.node_fixed_analytic hf i hv 1 (c.s-1)
  apply (((analyticAt_const (v:=c.omega)).mul hn.deriv).div
    (c.node_h_analytic hv 0) (c.node_h_ne hv 0)).congr
  exact (c.node_away hv).mono fun z hz => (c.shiftC'_formula (f i) hz).symm

theorem shiftC_hasDerivAt (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) :
    HasDerivAt (c.shiftC (f i))
      (c.shiftC' (f i) v - c.shiftC (f i) v * logSlope (c.observe (c.w+v) hv).base) v := by
  rw [c.shiftC'_formula (f i) hv,c.shiftC_formula (f i) hv,c.observe_logSlope hv]
  have ht := node_quotient_deriv c.omega
    (c.node_fixed_analytic hf i hv 1 (c.s-1)).differentiableAt
    (c.node_h_analytic hv 0).differentiableAt (c.node_h_ne hv 0)
  exact ht.congr_of_eventuallyEq ((c.node_away hv).mono fun z hz => c.shiftC_formula (f i) hz)

theorem shiftC_deriv (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    deriv (c.shiftC (f i)) 0 = c.auxC' (f i) - c.auxC (f i)*logSlope c.base := by
  have h := (c.shiftC_hasDerivAt hf i c.node_zero).deriv
  rw [c.shiftC_zero,c.shiftC'_zero,c.observe_zero] at h
  exact h

theorem auxC'_eq (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.auxC' (f i) = deriv (c.shiftC (f i)) 0 + c.auxC (f i)*logSlope c.base := by
  rw [c.shiftC_deriv hf i,sub_add_cancel]

theorem cutC_at_zero : c.cutC 0 = (c.omega / c.h 0 0) • c.C 0 := by
  rw [cutC,leading,c.root_zero,mul_one,neg_zero,mul_inv,c.omega_inverse,div_eq_mul_inv]
  rfl

theorem cutC_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i (c.cutC 0) = c.auxC (f i) := by
  have e : c.element V i (c.C 0) = c.spec c.t (f i) 0 1 (c.s-1) :=
    c.element_eigen V i (c.fixed_fused hf 0 i 1 (c.s-1))
  rw [c.cutC_at_zero,map_smul,smul_eq_mul,e,div_mul_eq_mul_div,auxC]

theorem shiftC_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) :
    let d := c.observe (c.w+v) hv
    d.element V i (d.cutC 0) = c.shiftC (f i) v := by
  rw [shiftC,dite_eq_left hv]
  exact (c.observe (c.w+v) hv).cutC_element hf i

theorem auxC'_element (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.element V i ((c.omega / c.h 0 0) • derivM c.C) = c.auxC' (f i) := by
  have e : c.element V i (derivM c.C) =
      deriv (fun z => c.spec c.t (f i) z 1 (c.s-1)) 0 :=
    c.fixed_diff hf i 1 (c.s-1)
  rw [map_smul,smul_eq_mul,e,div_mul_eq_mul_div,auxC']

#print axioms XXZ.StringsIX.Resonance.Model.shiftC_formula
#print axioms XXZ.StringsIX.Resonance.Model.shiftC'_formula
#print axioms XXZ.StringsIX.Resonance.Model.analytic_shiftC
#print axioms XXZ.StringsIX.Resonance.Model.analytic_shiftC'
#print axioms XXZ.StringsIX.Resonance.Model.shiftC_hasDerivAt
#print axioms XXZ.StringsIX.Resonance.Model.shiftC_deriv
#print axioms XXZ.StringsIX.Resonance.Model.auxC'_eq
#print axioms XXZ.StringsIX.Resonance.Model.cutC_at_zero
#print axioms XXZ.StringsIX.Resonance.Model.cutC_element
#print axioms XXZ.StringsIX.Resonance.Model.shiftC_element
#print axioms XXZ.StringsIX.Resonance.Model.auxC'_element
end XXZ.StringsIX.Resonance.Model
end
