import StringsIX.AxisWeights

/-! Holomorphic entries for the actual transfer matrices and the
coefficients of the fusion recurrence in the fixed spin sector.
The same complex η enters both the site factors and the ratios of
the two boundary fields. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000
namespace Model
variable (c : Model)
attribute [local fun_prop] analyticAt_fst analyticAt_snd

abbrev Mat := Matrix c.Site c.Site ℂ

def upper (z : ℂ × ℂ) (j : ℕ) :=
  if c.per then sinh (c.u z (j+1))^c.L
  else sinh (2*c.u z (j+1)) * c.B z.1 (c.u z j) * sinh (c.u z (j+1))^(2*c.L) /
    sinh (2*c.u z j + c.eta z.1)
def lower (z : ℂ × ℂ) (j : ℕ) :=
  if c.per then Q.twist c.b * sinh (c.u z j)^c.L
  else sinh (2*c.u z j) * c.B z.1 (-c.u z (j+1)) * sinh (c.u z j)^(2*c.L) /
    sinh (2*c.u z j + c.eta z.1)

def fieldRatio (g : ℝ) (z : ℂ × ℂ) := -(2*(g:ℂ)) / sinh (c.eta z.1)

def T (z : ℂ × ℂ) (j : ℕ) : c.Mat :=
  if c.per then ABA.transfer c.N (chain c.L) (c.eta z.1) 0 (Q.twist c.b) (c.u z j)
  else Open.transfer c.N (List.finRange c.L) (c.eta z.1) 0 (c.fieldRatio c.b z)
    (c.fieldRatio c.d z) (c.u z j)

theorem upper_at (r : ℝ) (v : ℂ) (j : ℕ) :
    c.upper (c.atW r v) j = if c.per then Twisted.upper r c.L (c.x v) j
      else (c.ends r).upper c.L (c.x v) j := by
  simp only [upper,u_at,show (c.atW r v).1 = c.arc r from rfl,B_at,eta_arc]
  rfl

theorem lower_at (r : ℝ) (v : ℂ) (j : ℕ) :
    c.lower (c.atW r v) j = if c.per then Twisted.lower r c.b c.L (c.x v) j
      else (c.ends r).lower c.L (c.x v) j := by
  simp only [lower,u_at,show (c.atW r v).1 = c.arc r from rfl,B_at,eta_arc]
  rfl

theorem T_at (r : ℝ) (v : ℂ) (j : ℕ) :
    c.T (c.atW r v) j =
      Selection.transfer c.per c.L c.N r c.b c.d ((c.ends r).u (c.x v) j) := by
  simp only [T,u_at,fieldRatio,show (c.atW r v).1 = c.arc r from rfl,eta_arc]
  cases hp : c.per <;> rfl

theorem lower_ne (j : ℕ) : c.lower 0 j ≠ 0 := by
  rw [← c.atW0,lower_at]
  split
  · exact Twisted.lower_ne _ _ c.x0_off _ _
  exact (c.ends _).lower_ne c.x0_off _ _

theorem pivot_ne (j : ℕ) : sinh (2*c.u 0 j + c.eta 0) ≠ 0 := by
  have hn := (c.ends c.t).pivot_ne c.x0_off j
  rw [← c.u_at,c.atW0] at hn
  rw [eta_zero]
  exact hn

theorem a_upper (j : ℕ) : AnalyticAt ℂ (fun z => c.upper z j) 0 := by
  have h1 := c.a_u (j+1)
  have h := c.a_u j
  have he : AnalyticAt ℂ (fun z : ℂ × ℂ => c.eta z.1) 0 := by unfold eta; fun_prop
  have hu : AnalyticAt ℂ (fun z => sinh (c.u z (j+1))) 0 := by fun_prop
  have hs : AnalyticAt ℂ (fun z => sinh (2*c.u z (j+1))) 0 := by fun_prop
  have ha : AnalyticAt ℂ (fun z => sinh (2*c.u z j + c.eta z.1)) 0 := by fun_prop
  unfold upper
  by_cases hp : c.per
  · simp only [ite_eq_left hp]; exact hu.pow _
  simp only [ite_eq_right hp]
  exact ((hs.mul (c.a_B h)).mul (hu.pow _)).div ha (c.pivot_ne j)

theorem a_lower (j : ℕ) : AnalyticAt ℂ (fun z => c.lower z j) 0 := by
  have h := c.a_u j
  have he : AnalyticAt ℂ (fun z : ℂ × ℂ => c.eta z.1) 0 := by unfold eta; fun_prop
  have hu : AnalyticAt ℂ (fun z => sinh (c.u z j)) 0 := by fun_prop
  have hs : AnalyticAt ℂ (fun z => sinh (2*c.u z j)) 0 := by fun_prop
  have ha : AnalyticAt ℂ (fun z => sinh (2*c.u z j + c.eta z.1)) 0 := by fun_prop
  unfold lower
  by_cases hp : c.per
  · simp only [ite_eq_left hp]; exact analyticAt_const.mul (hu.pow _)
  simp only [ite_eq_right hp]
  exact ((hs.mul (c.a_B (c.a_u (j+1)).neg)).mul (hu.pow _)).div ha (c.pivot_ne j)

theorem a_field (g : ℝ) : AnalyticAt ℂ (c.fieldRatio g) 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ × ℂ => sinh (c.eta z.1)) 0 := by unfold eta; fun_prop
  have k : AnalyticAt ℂ (fun _ : ℂ × ℂ => -(2*(g:ℂ))) 0 := analyticAt_const
  have hn : sinh (c.eta 0) ≠ 0 := by rw [eta_zero]; exact c.hn
  unfold fieldRatio
  exact k.div h hn

theorem a_T (j : ℕ) (l m : c.Site) :
    AnalyticAt ℂ (fun z => c.T z j l m) 0 := by
  have he : AnalyticAt ℂ (fun z : ℂ × ℂ => c.eta z.1) 0 := by unfold eta; fun_prop
  unfold T
  by_cases hp : c.per
  · simp only [ite_eq_left hp]
    exact ABA.analytic_transfer_joint (θ:=fun _ => 0) (z:=fun _ => Q.twist c.b)
      he (fun _ => analyticAt_const) analyticAt_const (c.a_u j) c.N (chain c.L) l m
  simp only [ite_eq_right hp]
  exact Open.analytic_transfer_joint (θ:=fun _ => 0) he (fun _ => analyticAt_const)
    (c.a_field c.b) (c.a_field c.d) (c.a_u j) c.N (List.finRange c.L) l m

#print axioms XXZ.StringsIX.Resonance.Model.T_at
#print axioms XXZ.StringsIX.Resonance.Model.lower_ne
#print axioms XXZ.StringsIX.Resonance.Model.a_upper
#print axioms XXZ.StringsIX.Resonance.Model.a_lower
#print axioms XXZ.StringsIX.Resonance.Model.a_T
end Model
end XXZ.StringsIX.Resonance
end
