import StringsIX.AxisExtension

/-! The edge factors of the two physical chains. The same analytic
function of κ and the increment of w is used for the spectral and
anisotropy derivatives. Its square root normalization at zero is
fixed by the value h itself. -/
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

def atW (r : ℝ) (z : ℂ) : ℂ × ℂ := (c.arc r,z)
def ends (r : ℝ) : Ends := ⟨r,c.b,c.d⟩
def x (z : ℂ) := (c.w + z)/2

theorem x0 : c.x 0 = c.w/2 := by rw [x,add_zero]
theorem x0_off : (c.x 0).re ≠ 0 := by simp [x,c.hw]
theorem x_ne : ∀ᶠ z in 𝓝 (0:ℂ), (c.x z).re ≠ 0 :=
  (show ContinuousAt (fun z => (c.x z).re) 0 by unfold x; fun_prop).eventually_ne c.x0_off

theorem atW0 : c.atW c.t 0 = 0 := by rw [atW,arc_zero]; rfl
theorem u_at (r : ℝ) (z : ℂ) (j : ℕ) :
    c.u (c.atW r z) j = (c.ends r).u (c.x z) j := by
  simp only [u,atW,c.eta_arc]; rfl

def B (κ : ℂ) := Q.ends sinh cosh (c.eta κ) c.b c.d
def R (z : ℂ × ℂ) (j : ℕ) :=
  ∏ k ∈ Finset.range j, c.B z.1 (c.u z k)/c.B z.1 (-c.u z k)
def h (z : ℂ × ℂ) (j : ℕ) :=
  if c.per then (Q.twist c.b ^ j)⁻¹ * sinh (c.u z j)^c.L
  else (c.R z j * sinh (2*c.u z j) / c.B z.1 (-c.u z j)) * sinh (c.u z j)^(2*c.L)

theorem B_at (r : ℝ) : c.B (c.arc r) = (c.ends r).B := by rw [B,eta_arc]; rfl
theorem R_at (r : ℝ) (z : ℂ) (j : ℕ) :
    c.R (c.atW r z) j = (c.ends r).r (c.x z) j := by
  unfold R
  simp only [u_at,show (c.atW r z).1 = c.arc r from rfl,B_at]
  rfl

theorem h_at (r : ℝ) (z : ℂ) (j : ℕ) :
    c.h (c.atW r z) j = if c.per then Twisted.edge r c.b c.L (c.x z) j
      else (c.ends r).edge c.L (c.x z) j := by
  rw [h,u_at,R_at,show (c.atW r z).1 = c.arc r from rfl,B_at]
  rfl

theorem h_ne (j : ℕ) : c.h 0 j ≠ 0 := by
  rw [← c.atW0,c.h_at]
  split
  · exact Twisted.edge_ne _ _ c.x0_off _ _
  exact (c.ends _).edge_ne c.x0_off _ _

theorem a_eta : AnalyticAt ℂ c.eta 0 := by unfold eta; fun_prop
attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem a_u (j : ℕ) : AnalyticAt ℂ (fun z => c.u z j) 0 := by unfold u eta; fun_prop

theorem a_B {v : ℂ × ℂ → ℂ} (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => c.B z.1 (v z)) 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ × ℂ => sinh (c.eta z.1)) 0 := by unfold eta; fun_prop
  have hn : sinh (c.eta 0) ≠ 0 := by rw [eta_zero]; exact c.hn
  have hc (b : ℝ) : AnalyticAt ℂ (fun z : ℂ × ℂ =>
      Q.boundary sinh cosh (c.eta z.1) b (v z)) 0 := by
    unfold Q.boundary
    exact (show AnalyticAt ℂ (fun z => cosh (v z)) 0 by fun_prop).sub
      ((show AnalyticAt ℂ (fun z => 2*(b:ℂ)*sinh (v z)) 0 by fun_prop).div ha hn)
  exact (hc c.b).mul (hc c.d)

theorem B_neg_ne (j : ℕ) : c.B 0 (-c.u 0 j) ≠ 0 := by
  have hn := (c.ends c.t).reflected_ne c.x0_off j
  rw [← c.B_at,← c.u_at,c.atW0,c.arc_zero] at hn
  exact hn

theorem a_R (j : ℕ) : AnalyticAt ℂ (fun z => c.R z j) 0 := by
  unfold R
  apply Finset.analyticAt_fun_prod
  intro k _
  exact (c.a_B (c.a_u k)).div (c.a_B (c.a_u k).neg) (c.B_neg_ne k)

theorem a_h (j : ℕ) : AnalyticAt ℂ (fun z => c.h z j) 0 := by
  have hu := c.a_u j
  have hs : AnalyticAt ℂ (fun z => sinh (c.u z j)) 0 := by fun_prop
  have ht : AnalyticAt ℂ (fun z => sinh (2*c.u z j)) 0 := by fun_prop
  unfold h
  by_cases he : c.per
  · simp only [ite_eq_left he]
    exact analyticAt_const.mul (hs.pow _)
  simp only [ite_eq_right he]
  exact (((c.a_R j).mul ht).div (c.a_B hu.neg) (c.B_neg_ne j)).mul (hs.pow _)

def base : Germ := fun z => c.h z 0
def ratio (κ : ℂ) := minus c.base κ / horizontal c.base κ
def root (κ : ℂ) := exp (log (c.ratio κ) / 2)
def U (κ : ℂ) := c.h (κ,-κ) c.s / c.h (κ,0) 0

theorem a_minus (j : ℕ) : AnalyticAt ℂ (fun z : ℂ => c.h (z,-z) j) 0 :=
  (c.a_h j).comp_of_eq (f:=fun z : ℂ => (z,-z)) (by fun_prop) (by simp)

theorem a_base : AnalyticAt ℂ (horizontal c.base) 0 :=
  (c.a_h 0).comp_of_eq (f:=fun z : ℂ => (z,0)) (by fun_prop) rfl

theorem a_U : AnalyticAt ℂ c.U 0 := (c.a_minus c.s).div c.a_base (c.h_ne 0)

theorem a_ratio : AnalyticAt ℂ c.ratio 0 := (c.a_minus 0).div c.a_base (c.h_ne 0)

theorem ratio_zero : c.ratio 0 = 1 := by
  rw [ratio,minus,horizontal,neg_zero]
  exact div_self (c.h_ne 0)

theorem a_root : AnalyticAt ℂ c.root 0 :=
  ((c.a_ratio.clog (by rw [ratio_zero]; exact one_mem_slitPlane)).div_const (c:=(2:ℂ))).cexp

theorem root_zero : c.root 0 = 1 := by simp [root,ratio_zero]

theorem root_sq : ∀ᶠ z in 𝓝 (0:ℂ), c.root z * c.root z = c.h (z,-z) 0 / c.h (z,0) 0 := by
  filter_upwards [c.a_ratio.continuousAt.eventually_ne
    (show c.ratio 0 ≠ 0 by rw [ratio_zero]; exact one_ne_zero)] with z hz
  rw [root,← Complex.exp_add,add_halves,Complex.exp_log hz]
  rfl

#print axioms XXZ.StringsIX.Resonance.Model.a_h
#print axioms XXZ.StringsIX.Resonance.Model.a_U
#print axioms XXZ.StringsIX.Resonance.Model.a_root
#print axioms XXZ.StringsIX.Resonance.Model.root_sq
end Model
end XXZ.StringsIX.Resonance
end
