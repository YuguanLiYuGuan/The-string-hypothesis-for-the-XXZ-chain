import StringsIX.ReturnIXSite

/-! Evaluate the two diagonal boundary weights of the open chain.
The cyclic products of the plus field each acquire a single sign.
These cancel in the ratio, and the sign of the numerator of the
prefactor cancels against the remaining shifted product. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open Finset

abbrev ends₀ := c.ends c.t
abbrev v₀ := c.w/2

theorem off_v₀ : c.v₀.re ≠ 0 := by simpa only [x0] using! c.x0_off

def leg (g : ℝ) (r : Bool) (j : ℕ) :=
  c.ends₀.b g (if r then -c.ends₀.u c.v₀ j else c.ends₀.u c.v₀ j)
def legs (g : ℝ) (r : Bool) := ∏ j ∈ range c.s, c.leg g r j

theorem leg_ne (g : ℝ) (r : Bool) (j : ℕ) : c.leg g r j ≠ 0 := by
  have hn : (c.ends₀.u c.v₀ j).re ≠ 0 := by rw [Ends.u_re]; exact c.off_v₀
  apply Ends.b_ne
  split
  · simpa using hn
  exact hn

theorem legs_ne (g : ℝ) (r : Bool) : c.legs g r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => c.leg_ne g r j

theorem end_shift : c.ends₀.u c.v₀ c.s = c.ends₀.u c.v₀ 0 + c.p*(Real.pi:ℂ)*I := by
  have h := c.ends₀.shift_period (D:=c.s) (q:=c.p) c.hp c.v₀ 0
  rwa [zero_add] at h

theorem shifted_b (g : ℝ) (z : ℂ) :
    c.ends₀.b g (z+c.p*(Real.pi:ℂ)*I) = c.phase * c.ends₀.b g z := by
  rw [Ends.b,Q.boundary,Q.boundary,Ends.sinh_period,Twisted.cosh_period,phase]
  ring

theorem leg_cycle (g : ℝ) (r : Bool) : c.leg g r c.s = c.phase*c.leg g r 0 := by
  rw [leg,leg,c.end_shift]
  cases r
  · exact c.shifted_b g _
  let z := c.ends₀.u c.v₀ 0
  let t : ℂ := c.p*Real.pi*I
  have eq : c.ends₀.b g (-z) = c.phase*c.ends₀.b g (-(z+t)) := by
    have h := c.shifted_b g (-(z+t))
    rw [show -(z+t)+c.p*Real.pi*I = -z by unfold t; ring] at h
    exact h
  change c.ends₀.b g (-(z+t)) = c.phase*c.ends₀.b g (-z)
  rw [eq,← mul_assoc,c.phase_sq,one_mul]

theorem shifted_legs (g : ℝ) (r : Bool) :
    (∏ j ∈ range c.s, c.leg g r (j+1)) = c.phase * c.legs g r := by
  apply mul_right_cancel₀ (c.leg_ne g r 0)
  rw [← Finset.prod_range_succ',Finset.prod_range_succ,c.leg_cycle,legs]
  ring

theorem reflected_legs (g : ℝ) :
    (∏ j ∈ range c.s, c.leg g true (c.s-j)) = c.phase * c.legs g true := by
  rw [← c.shifted_legs,← Finset.prod_range_reflect (fun i => c.leg g true (i+1)) c.s]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show c.s-1-j+1 = c.s-j by omega]

theorem outer_full : c.ends₀.outer c.v₀ 0 c.s c.s = c.legs c.b true / c.legs c.b false := by
  simp only [Ends.outer,zero_add,Finset.prod_div_distrib]
  change (∏ j ∈ range c.s, c.leg c.b true (c.s-j)) /
    (∏ j ∈ range c.s, c.leg c.b false (j+1)) = _
  have hn : c.phase ≠ 0 := fun h => by simpa [h] using c.phase_sq
  rw [c.reflected_legs,c.shifted_legs,mul_div_mul_left _ _ hn]

theorem inner_full : c.ends₀.inner c.v₀ 0 c.s c.s = c.legs c.d true / c.legs c.d false := by
  simp only [Ends.inner,zero_add,Finset.prod_div_distrib]
  change c.legs c.d true / (∏ j ∈ range c.s, c.leg c.d false (c.s-1-j)) = _
  rw [Finset.prod_range_reflect (c.leg c.d false) c.s]
  rfl

theorem r_full : c.ends₀.r c.v₀ c.s =
    (c.legs c.b false*c.legs c.d false)/(c.legs c.b true*c.legs c.d true) := by
  simp only [Ends.r,Ends.B,Q.ends,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rfl

theorem last_B : c.ends₀.B (-c.ends₀.u c.v₀ c.s) = c.ends₀.B (-c.ends₀.u c.v₀ 0) := by
  change c.leg c.b true c.s * c.leg c.d true c.s = c.leg c.b true 0 * c.leg c.d true 0
  rw [c.leg_cycle,c.leg_cycle,mul_mul_mul_comm,c.phase_sq,one_mul]

theorem prefactor_sign {t : ℂ} (ht : t*t = 1) (r u v w x y : ℂ) :
    r * (t*u) * (w * (t*v)) / (x*y) = (v*w / x) * (r*u/y) := by
  rw [show r * (t*u) * (w * (t*v)) = t*t*(r*u*(v*w)) by ring,ht,one_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem prefactor_s : c.ends₀.prefactor c.v₀ 0 c.s =
    c.ends₀.r c.v₀ c.s * c.ends₀.coeff c.v₀ 0 := by
  have he : (c.s:ℂ)*c.ends₀.η = c.p*Real.pi*I := by
    have h := c.orbit
    rw [eta_zero] at h
    exact h
  rw [Ends.prefactor,c.r_full,Ends.coeff,he,Ends.sinh_period]
  simp only [zero_add,Finset.prod_mul_distrib,Finset.prod_range_succ,c.last_B]
  have hb : (∏ j ∈ range c.s, c.ends₀.B (-c.ends₀.u c.v₀ j)) =
      c.legs c.b true * c.legs c.d true := by
    simp only [Ends.B,Q.ends,Finset.prod_mul_distrib]; rfl
  have hu : (∏ j ∈ range c.s, c.ends₀.b c.ends₀.plus (c.ends₀.u c.v₀ (j+1))) =
      c.phase * c.legs c.b false := c.shifted_legs c.b false
  have hd : (∏ j ∈ range c.s, c.ends₀.b c.ends₀.minus (c.ends₀.u c.v₀ j)) =
      c.legs c.d false := rfl
  rw [hb,hu,hd,show (-1:ℂ)^c.p = c.phase from rfl]
  exact prefactor_sign c.phase_sq _ _ _ _ _ _

theorem open_weights (a : Bool) :
    c.ends₀.weight c.v₀ 0 c.s (c.terminal a) (c.terminal a) / c.ends₀.coeff c.v₀ 0 =
      if a then 1 else c.ends₀.r c.v₀ c.s := by
  have hc := c.ends₀.coeff_ne c.off_v₀ 0
  rw [Ends.weight,c.prefactor_s]
  cases a
  · simp [terminal,Ends.outer,Ends.inner,hc]
  simp only [terminal,ite_true,Fin.val_last,c.outer_full,c.inner_full,c.r_full]
  have hp := c.legs_ne c.b true
  have hm := c.legs_ne c.d true
  have hp' := c.legs_ne c.b false
  have hm' := c.legs_ne c.d false
  field_simp

#print axioms XXZ.StringsIX.Resonance.Model.prefactor_s
#print axioms XXZ.StringsIX.Resonance.Model.outer_full
#print axioms XXZ.StringsIX.Resonance.Model.inner_full
#print axioms XXZ.StringsIX.Resonance.Model.open_weights
end XXZ.StringsIX.Resonance.Model
end
