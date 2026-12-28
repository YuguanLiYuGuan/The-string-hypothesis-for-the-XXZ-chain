import StringsIX.ResonanceLine

/-! A resonant branch on which the cycle factor vanishes.
Keep the two separated terms before multiplying through by A.
No division by A, its spectral derivative, or the cycle product occurs. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Line
open XXZ.AnnalsGibbs.Inversion Filter
open scoped Topology
set_option maxHeartbeats 1400000

variable {s : ℕ} {ω : ℂ} (d : Line s ω)

def nextQ (v : ℂ × ℂ) := d.q v 1

theorem vertical_deriv {f : Germ} (h : DifferentiableAt ℂ f 0) :
    HasDerivAt (fun z => f (0,z)) (slope f) 0 :=
  h.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z)) (0:ℂ)
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ)))

/-- At a zero of the common factor of the cycle, differentiate the
first split in the spectral direction. This controls A' even if A
vanishes identically. -/
theorem zero_slope (hp : ∀ z, d.q (0,z) s = ω*d.q (0,z) 0)
    (hz : ω*d.H 0 + d.f 1 s 0 = 0) :
    slope (d.f 0 s) * d.nextQ 0 = (ω*slope d.H + slope (d.f 1 s)) * d.Q 0 := by
  have hq : DifferentiableAt ℂ d.Q 0 := d.dq 0 (by omega)
  have hy : DifferentiableAt ℂ d.nextQ 0 := d.dq 1 (by omega)
  have hh : DifferentiableAt ℂ d.H 0 := d.dh 0 (by omega)
  have h : ∀ᶠ z in 𝓝 (0:ℂ), d.f 0 s (0,z) * d.nextQ (0,z) =
      (ω*d.H (0,z)+d.f 1 s (0,z))*d.Q (0,z) := by
    filter_upwards [(vertical_deriv hq).continuousAt.eventually_ne (d.hq 0 (by omega)),
      (vertical_deriv hy).continuousAt.eventually_ne (d.hq 1 (by omega))] with z h0 h1
    rw [add_mul]
    exact split_first (d.h (0,z)) d.hs h0 h1 (hp z)
  have ia : d.f 0 s 0 = 0 := by
    apply (mul_eq_zero.mp (show d.f 0 s 0 * d.nextQ 0 = 0 from
      h.self_of_nhds.trans (by change (ω*d.H 0 + d.f 1 s 0) * d.Q 0 = 0; rw [hz,zero_mul]))).resolve_right
    exact d.hq 1 (by omega)
  have ha := (vertical_deriv (d.df 0 s (by omega) (by omega))).mul (vertical_deriv hy)
  have hc := (((vertical_deriv hh).const_mul ω).add
    (vertical_deriv (d.df 1 s (by omega) (by omega)))).mul (vertical_deriv hq)
  have he := ha.unique (hc.congr_of_eventuallyEq h)
  change slope (d.f 0 s) * d.nextQ 0 + d.f 0 s 0 * _ =
    (ω*slope d.H + slope (d.f 1 s)) * d.Q 0 + (ω*d.H 0+d.f 1 s 0)*_ at he
  simpa only [ia,hz,zero_mul,add_zero] using he

theorem before_eliminating :
    ∀ᶠ t in 𝓝 0, d.M t*d.r t*horizontal d.H t*horizontal d.Q t =
      d.U t*horizontal d.H t*minus d.Q t + horizontal d.H t*plus d.Q t +
      ω*((minus (d.f 0 s) t-horizontal (d.f 0 s) t)*horizontal d.nextQ t+
        (horizontal (d.f 1 s) t-minus (d.f 1 s) t)*horizontal d.Q t) := by
  have hn : ω ≠ 0 := fun e => by simpa [e] using d.sign
  filter_upwards [d.period,d.dr.continuousAt.eventually_ne
    (show d.r 0 ≠ 0 by rw [d.r0]; exact one_ne_zero),
    (horizontal_deriv (d.dh 0 (by omega))).continuousAt.eventually_ne d.hh,
    (horizontal_deriv (d.dq 0 (by omega))).continuousAt.eventually_ne (d.hq 0 (by omega)),
    (horizontal_deriv (d.dq 1 (by omega))).continuousAt.eventually_ne (d.hq 1 (by omega))]
    with t ht hr hh h0 h1
  change d.h (t,0) 0 ≠ 0 at hh
  have hA := split_first (q:=d.q (t,0)) (d.h (t,0)) d.hs h0 h1 ht.1
  have hD := split_last (q:=d.q (t,0)) (v:=d.q (t,-t)) (d.h (t,-t))
    d.hs d.sign h0 h1 ht.2.1 ht.2.2
  simp only [M,U,minus,horizontal,plus,nextQ,Q,H,f]
  field_simp
  linear_combination hD + hA -
    ((F (d.q (t,-t)) (d.h (t,-t)) 0 s - F (d.q (t,0)) (d.h (t,0)) 0 s)*d.q (t,0) 1 +
      (F (d.q (t,0)) (d.h (t,0)) 1 s - F (d.q (t,-t)) (d.h (t,-t)) 1 s)*d.q (t,0) 0)*d.sign

/-- Here only Q at the sampled arguments is required to be nonzero.
When m = 1 the eigenvalue derivative at a cycle zero is the derivative
of the boundary ratio. -/
theorem resonant_zero (hp : ∀ z, d.q (0,z) s = ω*d.q (0,z) 0)
    (hz : ω*d.H 0 + d.f 1 s 0 = 0) (hm : d.U 0 = 1) :
    deriv d.M 0 = deriv d.U 0 := by
  have hq : DifferentiableAt ℂ d.Q 0 := d.dq 0 (by omega)
  have hy : DifferentiableAt ℂ d.nextQ 0 := d.dq 1 (by omega)
  have hh : DifferentiableAt ℂ d.H 0 := d.dh 0 (by omega)
  have ha := d.df 0 s (by omega) (by omega)
  have hc := d.df 1 s (by omega) (by omega)
  have dr := sqrt_ratio hh d.hh d.dr d.r0 d.sq
  have l := ((d.dM.hasDerivAt.mul dr).mul (horizontal_deriv hh)).mul (horizontal_deriv hq)
  have r := (((d.dU.hasDerivAt.mul (horizontal_deriv hh)).mul (minus_deriv hq)).add
    ((horizontal_deriv hh).mul (plus_deriv hq))).add
    ((((minus_deriv ha).sub (horizontal_deriv ha)).mul (horizontal_deriv hy)).add
      (((horizontal_deriv hc).sub (minus_deriv hc)).mul (horizontal_deriv hq)) |>.const_mul ω)
  have he := l.unique (r.congr_of_eventuallyEq d.before_eliminating)
  simp only [Pi.mul_apply,Pi.sub_apply,horizontal,minus,plus,neg_zero,
    d.M0,d.r0,hm,sub_self,zero_mul,add_zero] at he
  have hh0 : d.H 0 ≠ 0 := d.hh
  have hq0 : d.Q 0 ≠ 0 := d.hq 0 (by omega)
  have hlog : logSlope d.H*d.H 0 = slope d.H := div_mul_cancel₀ _ hh0
  have e : -slope (d.f 0 s)*d.nextQ 0 + slope (d.f 1 s)*d.Q 0 = -ω*slope d.H*d.Q 0 := by
    linear_combination -(d.zero_slope hp hz)
  apply mul_right_cancel₀ hq0
  apply mul_right_cancel₀ hh0
  linear_combination he + ω*e + d.Q 0*hlog - slope d.H*d.Q 0*d.sign

#print axioms XXZ.StringsIX.Resonance.Line.zero_slope
#print axioms XXZ.StringsIX.Resonance.Line.before_eliminating
#print axioms XXZ.StringsIX.Resonance.Line.resonant_zero
end XXZ.StringsIX.Resonance.Line
end
