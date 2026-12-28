import StringsIX.AxisWeights

/-! The multiplier and its variation follow from the endpoint
identity of the actual weights. Both site powers in the open case
cancel. In the periodic case the remaining ratio is constant in κ.
No nonvanishing assumption on a fused eigenvalue is used. -/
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

def omega := if c.per then (-1:ℂ)^(c.p*c.N) else 1
def m := if c.per then (-1:ℂ)^(c.p*c.L) / Q.twist c.b ^ c.s
  else (c.ends c.t).r (c.w/2) c.s

def boundaryRatio (κ : ℂ) :=
  if c.per then (-1:ℂ)^(c.p*c.L) / Q.twist c.b ^ c.s else c.R (κ,-κ) c.s

def lambda := deriv c.boundaryRatio 0

theorem sign : c.omega^2 = 1 := by
  unfold omega
  split
  · rw [pow_right_comm,neg_one_sq,one_pow]
  exact one_pow _

theorem omega_ne : c.omega ≠ 0 := fun h => by simpa [h] using c.sign

theorem resonance_m (hr : ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d) :
    c.m = 1 := by
  unfold m
  split
  next hp => simpa only [Nonresonant,hp,ite_true,not_not] using hr
  next hp =>
    have hw : (c.w/2).re ≠ 0 := by rw [← c.x0]; exact c.x0_off
    by_contra he
    apply hr
    rw [Nonresonant,ite_eq_right hp]
    exact ⟨_,hw,he⟩

theorem shift (κ : ℂ) :
    (c.s:ℂ)*c.eta κ = c.p*(Real.pi:ℂ)*I + κ/2 := by
  have hc : (c.s:ℂ)*c.t = c.p*(Real.pi:ℂ) := by exact_mod_cast c.hp
  have hs : (c.s:ℂ) ≠ 0 := by exact_mod_cast c.hs.ne'
  rw [eta,← hc]
  field_simp

theorem u_shift (κ z : ℂ) (j : ℕ) :
    c.u (κ,z) (j+c.s) = c.u (κ,z+κ) j + c.p*(Real.pi:ℂ)*I := by
  simp only [u,Nat.cast_add,add_mul,c.shift]
  ring

theorem B_shift (κ z : ℂ) :
    c.B κ (z+c.p*(Real.pi:ℂ)*I) = c.B κ z := by
  have hh (b : ℝ) :
      Q.boundary sinh cosh (c.eta κ) b (z+c.p*(Real.pi:ℂ)*I) =
        (-1:ℂ)^c.p * Q.boundary sinh cosh (c.eta κ) b z := by
    rw [Q.boundary,Q.boundary,Ends.sinh_period,Twisted.cosh_period]
    ring
  unfold B Q.ends
  rw [hh,hh,mul_mul_mul_comm,← pow_two,pow_right_comm,neg_one_sq,one_pow,one_mul]

theorem B_neg_shift (κ z : ℂ) :
    c.B κ (-(z+c.p*(Real.pi:ℂ)*I)) = c.B κ (-z) := by
  have h := c.B_shift κ (-(z+c.p*(Real.pi:ℂ)*I))
  rw [show -(z+c.p*(Real.pi:ℂ)*I)+c.p*(Real.pi:ℂ)*I = -z by ring] at h
  exact h.symm

theorem double_shift (z : ℂ) :
    sinh (2*(z+c.p*(Real.pi:ℂ)*I)) = sinh (2*z) := by
  rw [show 2*(z+c.p*(Real.pi:ℂ)*I) =
    (2*z+c.p*(Real.pi:ℂ)*I)+c.p*(Real.pi:ℂ)*I by ring,
    Ends.sinh_period,Ends.sinh_period,← mul_assoc,← pow_two,pow_right_comm,
    neg_one_sq,one_pow,one_mul]

theorem endpoint (κ : ℂ) :
    c.h (κ,-κ) c.s = c.boundaryRatio κ * c.h (κ,0) 0 := by
  have hs := c.u_shift κ (-κ) 0
  rw [zero_add,neg_add_cancel] at hs
  unfold h boundaryRatio
  rw [hs,Ends.sinh_period]
  by_cases hp : c.per
  · simp only [ite_eq_left hp,mul_pow,pow_zero,inv_one,one_mul,pow_mul]
    ring
  simp only [ite_eq_right hp,c.double_shift,c.B_neg_shift,mul_pow,
    pow_mul ((-1:ℂ)^c.p) 2 c.L,pow_right_comm _ c.p 2,neg_one_sq,one_pow,one_mul,
    show c.R (κ,0) 0 = 1 by simp [R]]
  ring

theorem ratio_at_zero : c.boundaryRatio 0 = c.m := by
  have he := c.R_at c.t 0 c.s
  rw [c.atW0,c.x0] at he
  rw [boundaryRatio,neg_zero,m,show ((0:ℂ), (0:ℂ)) = 0 from rfl,he]

theorem U_eq : c.U =ᶠ[𝓝 0] c.boundaryRatio := by
  filter_upwards [c.a_base.continuousAt.eventually_ne (show horizontal c.base 0 ≠ 0 from c.h_ne 0)]
    with κ hk
  rw [U,endpoint,mul_div_cancel_right₀ _ (show c.h (κ,0) 0 ≠ 0 from hk)]

theorem U_zero : c.U 0 = c.m := c.U_eq.eq_of_nhds.trans c.ratio_at_zero

theorem lambda_eq : deriv c.U 0 = c.lambda := c.U_eq.deriv_eq

theorem lambda_periodic (h : c.per) : c.lambda = 0 := by
  unfold lambda boundaryRatio
  simp only [ite_eq_left h,deriv_const]

theorem edge_relation : c.h 0 c.s = c.m * c.h 0 0 := by
  have h := c.endpoint 0
  rw [neg_zero,c.ratio_at_zero] at h
  exact h

#print axioms XXZ.StringsIX.Resonance.Model.resonance_m
#print axioms XXZ.StringsIX.Resonance.Model.endpoint
#print axioms XXZ.StringsIX.Resonance.Model.U_zero
#print axioms XXZ.StringsIX.Resonance.Model.lambda_eq
#print axioms XXZ.StringsIX.Resonance.Model.lambda_periodic
end Model
end XXZ.StringsIX.Resonance
end
