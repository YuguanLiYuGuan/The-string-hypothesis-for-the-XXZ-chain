import StringsIX.NodeShiftIXPair
import StringsIX.NodeShiftIXC
import StringsIX.NodeSplit

/-! The common spectral shift in (split) for D = s. The endpoint
multiplier need not be constant in w at open ends. Its logarithmic
derivative is independent of L. Thus the two edge weights have the
same extensive logarithmic derivative, and the cycle can be
differentiated without dividing by any fused eigenvalue.

Uses Mathlib.Analysis.Calculus.LogDeriv (lines 39, 82 and 88) and
Deriv.Mul in leanprover-community/mathlib4, Apache-2.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Lean 4.36.0. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Filter
open scoped Topology
set_option maxHeartbeats 650000
variable (c : Model)
variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

/-- The inverse of the multiplier at the shifted observation point. -/
def nodeRatio (v : ℂ) := c.h (0,v) 0 / c.h (0,v) c.s

theorem nodeRatio_at {v : ℂ} (hv : (c.w+v).re ≠ 0) :
    c.nodeRatio v = (c.observe (c.w+v) hv).m⁻¹ := by
  rw [nodeRatio,← c.observe_h_zero hv,← c.observe_h_zero hv]
  exact (c.observe (c.w+v) hv).m_inv_ratio.symm

theorem nodeRatio_zero : c.nodeRatio 0 = c.m⁻¹ := c.m_inv_ratio.symm

theorem nodeRatio_per (hp : c.per) : logDeriv c.nodeRatio 0 = 0 := by
  have he : c.nodeRatio =ᶠ[𝓝 0] (fun _ => c.m⁻¹) := by
    filter_upwards [c.node_away c.node_zero] with v hv
    rw [c.nodeRatio_at hv]
    simp [observe,m,hp]
  rw [(logDeriv_congr_nhds he).eq_of_nhds,logDeriv_const,Pi.zero_apply]

theorem nodeRatio_slope : logDeriv c.nodeRatio 0 = logDeriv c.noSites.nodeRatio 0 := by
  cases hp : c.per
  · have he : c.nodeRatio =ᶠ[𝓝 0] c.noSites.nodeRatio := by
      filter_upwards [c.node_away c.node_zero] with v hv
      rw [c.nodeRatio_at hv,c.noSites.nodeRatio_at (v:=v) hv]
      exact congrArg Inv.inv ((c.observe (c.w+v) hv).m_open_length hp 0 0).symm
    exact (logDeriv_congr_nhds he).eq_of_nhds
  rw [c.nodeRatio_per hp,c.noSites.nodeRatio_per hp]

theorem nodeRatio_deriv : HasDerivAt c.nodeRatio (c.m⁻¹ * logDeriv c.noSites.nodeRatio 0) 0 := by
  have hd : DifferentiableAt ℂ c.nodeRatio 0 :=
    ((c.node_h_analytic c.node_zero 0).div
      (c.node_h_analytic c.node_zero c.s) (c.node_h_ne c.node_zero c.s)).differentiableAt
  rw [← c.nodeRatio_slope,logDeriv_apply,c.nodeRatio_zero,mul_div_cancel₀ _ (inv_ne_zero c.m_ne)]
  exact hd.hasDerivAt

theorem nodeDen_log :
    logDeriv c.nodeDen 0 / 2 = logSlope c.base - logDeriv c.nodeRatio 0 / 2 := by
  have h₀ := (c.node_h_analytic c.node_zero 0).differentiableAt
  have hs := (c.node_h_analytic c.node_zero c.s).differentiableAt
  have hn := c.node_h_ne c.node_zero
  rw [c.edge_slope]
  unfold base nodeDen nodeRatio
  rw [logDeriv_fun_mul (f:=fun z => c.h (0,z) 0) (g:=fun z => c.h (0,z) c.s)
      0 (hn 0) (hn c.s) h₀ hs,
    logDeriv_fun_div (f:=fun z => c.h (0,z) 0) (g:=fun z => c.h (0,z) c.s)
      0 (hn 0) (hn c.s) h₀ hs]
  ring

/-- The finite boundary correction to half the logarithmic derivative
of the product h₀ hₛ. Evaluate the two factors without site powers. -/
def nodeWall := logDeriv c.noSites.nodeDen 0 / 2

theorem nodeWall_eq : c.nodeWall = logDeriv c.wall 0 - logDeriv c.noSites.nodeRatio 0 / 2 := by
  rw [nodeWall,c.noSites.nodeDen_log,c.noSites.edge_slope]
  rfl

theorem nodeWall_periodic (hp : c.per) : c.nodeWall = 0 := by
  have h : c.wall = (fun _ => 1) := by
    funext v
    simp [wall,noSites,base,h,hp]
  rw [c.nodeWall_eq,c.noSites.nodeRatio_per hp,h,logDeriv_const,Pi.zero_apply,zero_div,sub_zero]

theorem nodeDen_split (m : ℕ → ℕ) (L : ℕ) :
    logDeriv (c.withLength m L).nodeDen 0 / 2 =
      c.multiplicity*(L:ℂ)*c.jSite + c.nodeWall := by
  rw [nodeDen_log,c.site_split,(c.withLength m L).nodeRatio_slope,c.nodeWall_eq]
  rw [show (c.withLength m L).noSites = c.noSites from rfl]
  ring

theorem nodeDen_error (m : ℕ → ℕ) (L : ℕ) :
    ‖logDeriv (c.withLength m L).nodeDen 0 / 2 -
      c.multiplicity*(L:ℂ)*c.jSite‖ = ‖c.nodeWall‖ := by
  rw [c.nodeDen_split,add_sub_cancel_left]

theorem shiftP_cycle (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.shiftP (f i) =ᶠ[𝓝 0]
      fun v => (1 + c.shiftC (f i) v) * (1 + c.nodeRatio v * c.shiftC (f i) v) := by
  filter_upwards [c.node_away c.node_zero] with v hv
  rw [shiftP,shiftC,dite_eq_left hv,dite_eq_left hv,c.nodeRatio_at hv]
  exact (c.observe (c.w+v) hv).product_C hf i

/-- Both constant summands disappear under differentiation. The open
boundary contributes the term with the derivative of the inverse ratio. -/
theorem shiftP_deriv (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    deriv (c.shiftP (f i)) 0 =
      deriv (c.shiftC (f i)) 0 * (1 + c.m⁻¹ * c.auxC (f i)) +
      (1 + c.auxC (f i)) * (c.m⁻¹ * logDeriv c.noSites.nodeRatio 0 * c.auxC (f i) +
        c.m⁻¹ * deriv (c.shiftC (f i)) 0) := by
  have hd := (c.analytic_shiftC hf i c.node_zero).differentiableAt.hasDerivAt
  have he := ((hd.const_add 1).fun_mul ((c.nodeRatio_deriv.fun_mul hd).const_add 1)).deriv
  rw [(c.shiftP_cycle hf i).deriv_eq,he,c.shiftC_zero,c.nodeRatio_zero]

#print axioms XXZ.StringsIX.Resonance.Model.nodeRatio_at
#print axioms XXZ.StringsIX.Resonance.Model.nodeRatio_slope
#print axioms XXZ.StringsIX.Resonance.Model.nodeRatio_deriv
#print axioms XXZ.StringsIX.Resonance.Model.nodeDen_log
#print axioms XXZ.StringsIX.Resonance.Model.nodeWall_eq
#print axioms XXZ.StringsIX.Resonance.Model.nodeWall_periodic
#print axioms XXZ.StringsIX.Resonance.Model.nodeDen_split
#print axioms XXZ.StringsIX.Resonance.Model.nodeDen_error
#print axioms XXZ.StringsIX.Resonance.Model.shiftP_cycle
#print axioms XXZ.StringsIX.Resonance.Model.shiftP_deriv
end XXZ.StringsIX.Resonance.Model
end
