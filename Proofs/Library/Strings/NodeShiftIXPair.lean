import StringsIX.NodeShiftIXU

/-! The sum and difference of the two spectral derivatives in (split).
The common shift differentiates the denominator. The opposite shifts
hold it fixed. Their combination isolates B* A' at every eigenvalue. -/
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

def nodeDen (z : ℂ) := c.h (0,z) 0 * c.h (0,z) c.s

def shiftP (τ : ℂ → ℂ) (v : ℂ) :=
  if hv : (c.w+v).re ≠ 0 then (c.observe (c.w+v) hv).product τ else 0

def oppositeP (τ : ℂ → ℂ) (v : ℂ) :=
  c.spec c.t τ (v/2) 1 c.s * c.spec c.t τ (-v/2) 0 c.s / c.nodeDen 0

theorem nodeDen_analytic (hv : (c.w+v).re ≠ 0) : AnalyticAt ℂ c.nodeDen v :=
  (c.node_h_analytic hv 0).mul (c.node_h_analytic hv c.s)

theorem nodeDen_ne (hv : (c.w+v).re ≠ 0) : c.nodeDen v ≠ 0 :=
  mul_ne_zero (c.node_h_ne hv 0) (c.node_h_ne hv c.s)

theorem shiftP_formula (τ : ℂ → ℂ) (hv : (c.w+v).re ≠ 0) :
    c.shiftP τ v = c.spec c.t τ v 0 c.s * c.spec c.t τ v 1 c.s / c.nodeDen v := by
  rw [shiftP,dite_eq_left hv,c.observe_product hv,nodeDen]

theorem shiftP_zero (τ : ℂ → ℂ) : c.shiftP τ 0 = c.product τ := by
  rw [shiftP,dite_eq_left c.node_zero,c.observe_zero]

theorem oppositeP_zero (τ : ℂ → ℂ) : c.oppositeP τ 0 = c.product τ := by
  rw [oppositeP,neg_zero,zero_div,mul_comm,nodeDen,c.product_spec]
  rfl

theorem analytic_shiftP (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) : AnalyticAt ℂ (c.shiftP (f i)) v := by
  have h := c.node_fixed_analytic hf i hv
  apply (((h 0 c.s).mul (h 1 c.s)).div (c.nodeDen_analytic hv) (c.nodeDen_ne hv)).congr
  exact (c.node_away hv).mono fun _ hz => (c.shiftP_formula (f i) hz).symm

theorem analytic_oppositeP (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) : AnalyticAt ℂ (c.oppositeP (f i)) 0 := by
  have h := c.node_fixed_analytic hf i c.node_zero
  have hb := (h 1 c.s).comp_of_eq (f:=fun z : ℂ => z/2)
    (x:=(0:ℂ)) (by fun_prop) (by simp)
  have ha := (h 0 c.s).comp_of_eq (f:=fun z : ℂ => -z/2)
    (x:=(0:ℂ)) (by fun_prop) (by simp)
  exact (hb.mul ha).div analyticAt_const (c.nodeDen_ne c.node_zero)

private theorem opposite_scalar {A B : ℂ → ℂ} (hA : DifferentiableAt ℂ A 0)
    (hB : DifferentiableAt ℂ B 0) (D : ℂ) :
    deriv (fun z => B (z/2)*A (-z/2)/D) 0 =
      (A 0 * deriv B 0 - deriv A 0 * B 0)/(2*D) := by
  have ha := hA.hasDerivAt.comp_of_eq (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).neg.div_const 2) (by simp)
  have hb := hB.hasDerivAt.comp_of_eq (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).div_const 2) (by simp)
  have h := ((hb.fun_mul ha).div_const D).deriv
  simp only [Function.comp_apply,Pi.neg_apply,neg_zero,zero_div] at h
  rw [h]
  ring

private theorem common_scalar {A B D : ℂ → ℂ} (hA : DifferentiableAt ℂ A 0)
    (hB : DifferentiableAt ℂ B 0) (hD : DifferentiableAt ℂ D 0) (hn : D 0 ≠ 0) :
    deriv (fun z => A z * B z / D z) 0 + A 0*B 0/D 0 * logDeriv D 0 =
      (deriv A 0 * B 0 + A 0 * deriv B 0) / D 0 := by
  have h := (node_quotient_deriv 1 (g:=fun z => A z * B z) (hA.mul hB) hD hn).deriv
  simp only [one_mul] at h
  rw [h,logDeriv_apply,sub_add_cancel,(hA.hasDerivAt.fun_mul hB.hasDerivAt).deriv]

private theorem node_split_scalar {A B D : ℂ → ℂ} (hA : DifferentiableAt ℂ A 0)
    (hB : DifferentiableAt ℂ B 0) (hD : DifferentiableAt ℂ D 0) (hn : D 0 ≠ 0) :
    B 0 * deriv A 0 / D 0 =
      (deriv (fun z => A z * B z / D z) 0 + A 0*B 0/D 0 * logDeriv D 0)/2 -
        deriv (fun z => B (z/2)*A (-z/2)/D 0) 0 := by
  rw [common_scalar hA hB hD hn,opposite_scalar hA hB]
  ring

theorem oppositeP_deriv (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    deriv (c.oppositeP (f i)) 0 =
      (c.spec c.t (f i) 0 0 c.s * deriv (fun v => c.spec c.t (f i) v 1 c.s) 0 -
       deriv (fun v => c.spec c.t (f i) v 0 c.s) 0 * c.spec c.t (f i) 0 1 c.s) /
        (2*c.nodeDen 0) :=
  opposite_scalar (c.node_fixed_analytic hf i c.node_zero 0 c.s).differentiableAt
    (c.node_fixed_analytic hf i c.node_zero 1 c.s).differentiableAt _

theorem auxU_split (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.auxU (f i) =
      (deriv (c.shiftP (f i)) 0 + c.product (f i) * logDeriv c.nodeDen 0)/2 -
        deriv (c.oppositeP (f i)) 0 := by
  have he : c.shiftP (f i) =ᶠ[𝓝 (0:ℂ)]
      fun z => c.spec c.t (f i) z 0 c.s * c.spec c.t (f i) z 1 c.s / c.nodeDen z :=
    (c.node_away c.node_zero).mono fun _ hz => c.shiftP_formula (f i) hz
  have h := node_split_scalar
    (A:=fun z => c.spec c.t (f i) z 0 c.s) (B:=fun z => c.spec c.t (f i) z 1 c.s)
    (D:=c.nodeDen) (c.node_fixed_analytic hf i c.node_zero 0 c.s).differentiableAt
    (c.node_fixed_analytic hf i c.node_zero 1 c.s).differentiableAt
    (c.nodeDen_analytic c.node_zero).differentiableAt (c.nodeDen_ne c.node_zero)
  have h0 : c.h 0 0 * c.h 0 c.s = c.nodeDen 0 := rfl
  rw [he.deriv_eq,c.product_spec,auxU,h0]
  unfold oppositeP
  exact h

#print axioms XXZ.StringsIX.Resonance.Model.shiftP_formula
#print axioms XXZ.StringsIX.Resonance.Model.analytic_shiftP
#print axioms XXZ.StringsIX.Resonance.Model.analytic_oppositeP
#print axioms XXZ.StringsIX.Resonance.Model.oppositeP_deriv
#print axioms XXZ.StringsIX.Resonance.Model.auxU_split
end XXZ.StringsIX.Resonance.Model
end
