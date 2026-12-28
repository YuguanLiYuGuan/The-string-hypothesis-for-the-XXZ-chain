import StringsIX.SpanEdge
import StringsIX.AxisMotion

/-! Finite boundary span for every fused transfer, the scalar
normalization and its derivative. All lengths use the same space. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex Sampling
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Model) (a : ℕ → ℕ) {γ : ℂ → ℂ × ℂ}


theorem span_fused (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (i n : ℕ) :
    Moving (S:=fun L => Sector L (a L)) c.b
      (fun L x z => (c.probe a L x).fused (γ z) i n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Moving.const (fun _ => 0)
  | one => exact (Moving.const (fun _ => 1)).scale (c.span_h a hg h0 i)
  | more j h₀ h₁ =>
    exact (((c.span_T a hg h0 (i+j)).mul h₁).sub
      (h₀.scale (c.span_upper a hg h0 (i+j)))).scale (c.span_lower_inv a hg h0 (i+j))

theorem span_root_deriv : deriv c.root 0 = deriv c.ratio 0 * (1/2) := by
  have d := c.a_root.differentiableAt.hasDerivAt
  have hh : (c.root * c.root) =ᶠ[𝓝 0] c.ratio := c.root_sq
  have h := (d.mul d).deriv
  rw [hh.deriv_eq,c.root_zero,mul_one,one_mul] at h
  rw [h]
  ring

theorem span_horizontal : Jet c.b (fun L x z => (c.probe a L x).h (z,0) 0) :=
  c.span_h a (γ:=fun z => (z,0)) (by fun_prop) rfl 0

theorem span_horizontal_inv : Jet c.b (fun L x z => ((c.probe a L x).h (z,0) 0)⁻¹) :=
  c.span_h_inv a (γ:=fun z => (z,0)) (by fun_prop) rfl 0

theorem span_ratio : Jet c.b (fun L x => (c.probe a L x).ratio) := by
  apply ((c.span_h a (γ:=fun z => (z,-z)) (by fun_prop)
    (by simp) 0).mul (c.span_horizontal_inv a)).congr
  exact fun L x z => (div_eq_mul_inv _ _).symm

theorem span_root : Jet c.b (fun L x => (c.probe a L x).root) := by
  refine ⟨fun L x => (c.probe a L x).a_root.differentiableAt,
    (Family.const (fun _ => 1)).congr (fun L x => (c.probe a L x).root_zero.symm),?_⟩
  exact ((c.span_ratio a).d.mul (Family.const (fun _ => 1/2))).congr
    fun L x => (c.probe a L x).span_root_deriv.symm

theorem span_omega : Family c.b (fun L x => (c.probe a L x).omega) :=
  Family.const fun L => (c.withLength a L).omega

theorem span_leading_inv : Jet c.b (fun L x z => ((c.probe a L x).leading z)⁻¹) := by
  have h : Jet c.b (fun L x => (c.probe a L x).leading) :=
    ((Jet.const (fun L => (c.withLength a L).omega)).mul
      (c.span_horizontal a)).mul (c.span_root a)
  apply h.inv (fun L x => (c.probe a L x).leading_ne)
  apply ((Family.const (fun L => (c.withLength a L).omega⁻¹)).mul
    (c.span_horizontal_inv a).v).congr
  intro L x
  change (c.probe a L x).omega⁻¹ * ((c.probe a L x).h (0,0) 0)⁻¹ = _
  simp only [leading,root_zero,mul_one,mul_inv,base,horizontal]

theorem span_M : Moving (S:=fun L => Sector L (a L)) c.b
    (fun L x => (c.probe a L x).M) := by
  have hf := c.span_fused a (γ:=fun z => (z,-z)) (by fun_prop)
    (by simp)
  exact ((hf 0 (c.s+1)).sub (hf 1 (c.s-1))).scale (c.span_leading_inv a)

#print axioms span_fused
#print axioms span_M
end XXZ.StringsIX.Resonance.Model
end
