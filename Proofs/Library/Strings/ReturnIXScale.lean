import StringsIX.ReturnIXSite
import StringsIX.AxisMatrices

/-! Remove the site powers from the global square root in M.
The two holomorphic square roots agree locally because their
squares and nonzero starting values agree. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)

def degree := if c.per then c.L else 2*c.L
def cap (z : ℂ × ℂ) :=
  if c.per then (1:ℂ) else sinh (2*c.u z 0)/c.B z.1 (-c.u z 0)
def capRatio (κ : ℂ) := c.cap (κ,-κ)/c.cap (κ,0)
def capRoot (κ : ℂ) := c.cap (κ,0)*exp (log (c.capRatio κ)/2)

theorem h_head (κ z : ℂ) : c.h (κ,z) 0 =
    c.cap (κ,z)*sinh ((c.w+z)/2)^c.degree := by
  unfold h cap degree
  have hu : c.u (κ,z) 0 = (c.w+z)/2 := by simp [u]
  simp only [R,Finset.range_zero,Finset.prod_empty,one_mul,pow_zero,inv_one,hu]
  cases c.per <;> simp

theorem cap_ne : c.cap 0 ≠ 0 := by
  intro h
  have hh := c.h_ne 0
  apply hh
  change c.h (0,0) 0 = 0
  rw [c.h_head,show c.cap (0,0) = 0 from h,zero_mul]

theorem a_cap : AnalyticAt ℂ c.cap 0 := by
  have hu := c.a_u 0
  have hv : AnalyticAt ℂ (fun z => sinh (2*c.u z 0)) 0 := by fun_prop
  unfold cap
  by_cases hp : c.per
  · simp only [ite_eq_left hp]; exact analyticAt_const
  simp only [ite_eq_right hp]
  exact hv.div (c.a_B hu.neg) (c.B_neg_ne 0)

theorem a_cap_h : AnalyticAt ℂ (fun κ : ℂ => c.cap (κ,0)) 0 :=
  c.a_cap.comp_of_eq (f:=fun κ : ℂ => (κ,0)) (by fun_prop) rfl

theorem a_capRatio : AnalyticAt ℂ c.capRatio 0 :=
  (c.a_cap.comp_of_eq (f:=fun κ : ℂ => (κ,-κ)) (by fun_prop) (by simp)).div
    c.a_cap_h c.cap_ne

theorem capRatio_zero : c.capRatio 0 = 1 := by
  rw [capRatio,neg_zero]
  exact div_self c.cap_ne

theorem capRoot_zero : c.capRoot 0 = c.cap 0 := by
  rw [capRoot,capRatio_zero,log_one,zero_div,exp_zero,mul_one]
  rfl

theorem a_capRoot : AnalyticAt ℂ c.capRoot 0 := c.a_cap_h.mul
  ((c.a_capRatio.clog (by rw [capRatio_zero]; exact one_mem_slitPlane)).div_const
    (c:=(2:ℂ))).cexp

theorem capRoot_sq : ∀ᶠ κ in 𝓝 (0:ℂ),
    c.capRoot κ ^ 2 = c.cap (κ,0)*c.cap (κ,-κ) := by
  filter_upwards [c.a_capRatio.continuousAt.eventually_ne
    (show c.capRatio 0 ≠ 0 by rw [capRatio_zero]; exact one_ne_zero),
    c.a_cap_h.continuousAt.eventually_ne
    (show c.cap (0,0) ≠ 0 from c.cap_ne)] with κ hr hh
  rw [capRoot,mul_pow,pow_two (exp _),← Complex.exp_add,add_halves,Complex.exp_log hr,capRatio]
  rw [pow_two,mul_assoc,mul_div_cancel₀ _ hh]

theorem head_sq : ∀ᶠ κ in 𝓝 (0:ℂ), (horizontal c.base κ*c.root κ)^2 =
    (c.capRoot κ * c.scale κ^c.degree)^2 := by
  filter_upwards [c.root_sq,c.scale_sq,c.capRoot_sq,c.a_base.continuousAt.eventually_ne
    (show horizontal c.base 0 ≠ 0 from c.h_ne 0)] with κ hr hs hc hn
  change c.h (κ,0) 0 ≠ 0 at hn
  change (c.h (κ,0) 0*c.root κ)^2 = _
  rw [mul_pow,pow_two (c.root κ),hr,pow_two,mul_assoc,mul_div_cancel₀ _ hn,
    mul_pow,hc,pow_right_comm,pow_two (c.scale κ),hs,mul_pow,h_head,h_head,add_zero,
    ← sub_eq_add_neg]
  ring

theorem leading_factor : ∀ᶠ κ in 𝓝 (0:ℂ),
    c.leading κ = c.omega * c.capRoot κ * c.scale κ^c.degree := by
  have hz : c.capRoot 0 * c.scale 0^c.degree = horizontal c.base 0 := by
    change _ = c.h (0,0) 0
    rw [capRoot_zero,scale_zero,h_head,add_zero]
    rfl
  have ha := (c.a_base.mul c.a_root).add (c.a_capRoot.mul (c.a_scale.pow c.degree))
  have hn : horizontal c.base 0*c.root 0 + c.capRoot 0*c.scale 0^c.degree ≠ 0 := by
    rw [c.root_zero,mul_one,hz,← two_mul]
    exact mul_ne_zero two_ne_zero (c.h_ne 0)
  filter_upwards [c.head_sq,ha.continuousAt.eventually_ne hn] with κ hs hm
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (fun e => hm
    (eq_neg_iff_add_eq_zero.mp e))
  rw [leading,mul_assoc,he,← mul_assoc]

theorem periodic_cap (hp : c.per) (κ : ℂ) : c.capRoot κ = 1 := by
  simp [capRoot,capRatio,cap,hp]

#print axioms XXZ.StringsIX.Resonance.Model.a_capRoot
#print axioms XXZ.StringsIX.Resonance.Model.leading_factor
#print axioms XXZ.StringsIX.Resonance.Model.periodic_cap
end XXZ.StringsIX.Resonance.Model
end
