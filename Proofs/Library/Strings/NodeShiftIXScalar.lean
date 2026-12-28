import StringsIX.NodeExpansion
import StringsIX.AxisPointwise
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Move the observation point at fixed angle and fixed physical frame.
The derivative here is with respect to w. The two variable conventions
agree because a further shift z at w+v is the shift v+z at w. -/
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

theorem node_away (hv : (c.w+v).re ≠ 0) : ∀ᶠ z in 𝓝 v, (c.w+z).re ≠ 0 :=
  (show ContinuousAt (fun z : ℂ => (c.w+z).re) v by fun_prop).eventually_ne hv

theorem node_zero : (c.w+0).re ≠ 0 := by simpa only [add_zero] using c.hw

theorem observe_zero (hv : (c.w+0).re ≠ 0) : c.observe (c.w+0) hv = c := by
  simp [observe]

theorem observe_spec (hv : (c.w+v).re ≠ 0) (τ : ℂ → ℂ) (z : ℂ) (j n : ℕ) :
    (c.observe (c.w+v) hv).spec c.t τ z j n = c.spec c.t τ (v+z) j n := by
  simp only [observe,spec,x,ends,add_assoc]

theorem observe_h (hv : (c.w+v).re ≠ 0) (z : ℂ) (j : ℕ) :
    (c.observe (c.w+v) hv).h (0,z) j = c.h (0,v+z) j := by
  simp only [observe,h,R,u,B,eta,add_assoc]

theorem observe_spec_zero (hv : (c.w+v).re ≠ 0) (τ : ℂ → ℂ) (j n : ℕ) :
    (c.observe (c.w+v) hv).spec c.t τ 0 j n = c.spec c.t τ v j n := by
  rw [c.observe_spec hv,add_zero]

theorem observe_h_zero (hv : (c.w+v).re ≠ 0) (j : ℕ) :
    (c.observe (c.w+v) hv).h 0 j = c.h (0,v) j := by
  simpa only [add_zero] using! c.observe_h hv 0 j

theorem node_h_ne (hv : (c.w+v).re ≠ 0) (j : ℕ) : c.h (0,v) j ≠ 0 := by
  rw [← c.observe_h_zero hv]
  exact (c.observe (c.w+v) hv).h_ne j

private theorem translate_deriv {g k : ℂ → ℂ} (h : ∀ z, k z = g (v+z)) :
    deriv k 0 = deriv g v := by
  rw [show k = fun z => g (v+z) from funext h,deriv_comp_const_add,add_zero]

theorem observe_spec_deriv (hv : (c.w+v).re ≠ 0) (τ : ℂ → ℂ) (j n : ℕ) :
    deriv (fun z => (c.observe (c.w+v) hv).spec c.t τ z j n) 0 =
      deriv (fun z => c.spec c.t τ z j n) v :=
  translate_deriv fun z => c.observe_spec hv τ z j n

theorem observe_logSlope (hv : (c.w+v).re ≠ 0) :
    logSlope (c.observe (c.w+v) hv).base =
      deriv (fun z => c.h (0,z) 0) v / c.h (0,v) 0 := by
  rw [logSlope,slope_deriv,base,c.observe_h_zero hv]
  exact congrArg (fun r => r / c.h (0,v) 0) (translate_deriv
    (g:=fun z => c.h (0,z) 0) (v:=v)
    (k:=fun z => (c.observe (c.w+v) hv).h (0,z) 0) (fun z => c.observe_h hv z 0))

theorem node_spec_analytic (ht : ∀ u, AnalyticAt ℂ τ u) (hv : (c.w+v).re ≠ 0) (j n : ℕ) :
    AnalyticAt ℂ (fun z => c.spec c.t τ z j n) v := by
  have hx : AnalyticAt ℂ c.x v := by unfold x; fun_prop
  have hn : (c.x v).re ≠ 0 := by simpa [x] using hv
  unfold spec
  by_cases hp : c.per
  · simp only [ite_eq_left hp]
    exact (Twisted.spec_analytic c.t c.b hn ht c.L j n).comp hx
  simp only [ite_eq_right hp]
  exact ((c.ends c.t).spec_analytic hn ht c.L j n).comp hx

theorem node_h_analytic (hv : (c.w+v).re ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun z => c.h (0,z) j) v := by
  have he : (fun z => c.h (0,z) j) =
      (fun z => (c.observe (c.w+v) hv).h (0,z-v) j) := by
    funext z
    rw [c.observe_h hv,show v+(z-v) = z by ring]
  rw [he]
  exact ((c.observe (c.w+v) hv).a_h j).comp_of_eq
    (f:=fun z : ℂ => (0,z-v)) (by fun_prop) (by simp)

theorem node_fixed_analytic (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hv : (c.w+v).re ≠ 0) (j n : ℕ) :
    AnalyticAt ℂ (fun z => c.spec c.t (f i) z j n) v :=
  c.node_spec_analytic (hf.analytic i) hv j n

theorem node_quotient_deriv {g k : ℂ → ℂ} (x : ℂ)
    (hg : DifferentiableAt ℂ g v) (hk : DifferentiableAt ℂ k v) (hn : k v ≠ 0) :
    HasDerivAt (fun z => x * g z / k z)
      (x * deriv g v / k v - x * g v / k v * (deriv k v / k v)) v := by
  have h := (hg.hasDerivAt.const_mul x).fun_div hk.hasDerivAt hn
  convert h using 1
  field_simp

#print axioms XXZ.StringsIX.Resonance.Model.observe_spec
#print axioms XXZ.StringsIX.Resonance.Model.observe_spec_deriv
#print axioms XXZ.StringsIX.Resonance.Model.observe_logSlope
#print axioms XXZ.StringsIX.Resonance.Model.node_h_ne
#print axioms XXZ.StringsIX.Resonance.Model.node_h_analytic
#print axioms XXZ.StringsIX.Resonance.Model.node_fixed_analytic
#print axioms XXZ.StringsIX.Resonance.Model.node_quotient_deriv
end XXZ.StringsIX.Resonance.Model
end
