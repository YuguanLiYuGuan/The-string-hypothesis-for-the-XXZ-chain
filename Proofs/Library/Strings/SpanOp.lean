import StringsIX.SpanFused
import StringsIX.SampleIXNodes

/-! Boundary interpolation of the actual matrix N of the resonance
identity. The node set is independent of chain length and sector. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex Sampling
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Model) (a : ℕ → ℕ) {γ : ℂ → ℂ × ℂ}


theorem span_m : Family c.b (fun L x => (c.probe a L x).m) := by
  have H := c.span_h a (γ:=fun z => (z,-z)) (by fun_prop) (by simp) c.s
  apply (H.v.mul (c.span_horizontal_inv a).v).congr
  intro L x
  rw [← (c.probe a L x).U_zero,U,div_eq_mul_inv]
  rfl

theorem span_lambda : Family c.b (fun L x => (c.probe a L x).lambda) := by
  have H := c.span_h a (γ:=fun z => (z,-z)) (by fun_prop) (by simp) c.s
  apply (H.mul (c.span_horizontal_inv a)).d.congr
  intro L x
  rw [← (c.probe a L x).lambda_eq]
  change deriv _ _ = deriv _ _
  congr 1

theorem span_J : Family c.b (fun L x => logSlope (c.probe a L x).base) := by
  have H := c.span_h a (γ:=fun z => (0,z)) (by fun_prop) rfl 0
  apply (H.d.mul (c.span_horizontal_inv a).v).congr
  intro L x
  rw [logSlope,slope_deriv,div_eq_mul_inv]
  rfl

theorem span_op : Static (S:=fun L => Sector L (a L)) c.b
    (fun L x => (c.probe a L x).op) := by
  have F := c.span_fused a (γ:=fun z => (0,z)) (by fun_prop) rfl
  have H := c.span_h_inv a (γ:=fun z => (0,z)) (by fun_prop) rfl
  have P := (H 0).v.mul (H c.s).v
  have R := (c.span_omega a).mul (H 0).v
  have S := ((((Family.const (fun _ => 1)).add (c.span_m a)).mul
    (c.span_J a)).mul (Family.const (fun _ => 2⁻¹))).add (c.span_lambda a)
  have O : Static (S:=fun L => Sector L (a L)) c.b (fun _ _ => 1) :=
    Static.const (fun _ => 1)
  have A := F 0 c.s
  have B := F 1 c.s
  have C := F 1 (c.s-1)
  have lhs := (((A.val.mul B.val).scale P).mul
    (((c.span_M a).slope.sub (O.scale S)).sub (C.slope.scale R)))
  have rhs := (((B.val.mul A.slope).scale P).mul (O.add (C.val.scale R)))
  apply (lhs.add rhs).congr
  intro L x
  simp only [op,Resonance.N,div_eq_mul_inv,mul_inv]
  rfl

#print axioms span_m
#print axioms span_lambda
#print axioms span_op
end XXZ.StringsIX.Resonance.Model
end
