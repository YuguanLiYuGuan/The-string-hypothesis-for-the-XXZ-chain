import StringsIX.WronskianAvoid

/-! Propagate over an entire period without dividing by either Q.
Even if a particular orbit hits zeros the conclusion holds as an identity. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Complex Finset
variable {n m r s : ℕ} {A B P R : ℂ → ℂ} {η : ℂ}
set_option maxHeartbeats 1200000

theorem orbit_eq (hp : Span n P) (hr : Span m R)
    (hv : exp (s*η)^2 = 1) (he : ∀ u, A u * P (u+η) * R u = B u * P u * R (u+η)) (u : ℂ) :
    (exp (s*η)^n * orbit A η s u - exp (s*η)^m * orbit B η s u) *
      (orbit P η s u * orbit R η s u) = 0 := by
  have h : (orbit A η s u * orbit (fun x => P (x+η)) η s u * orbit R η s u) =
      (orbit B η s u * orbit P η s u * orbit (fun x => R (x+η)) η s u) := by
    unfold orbit
    simp only [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => he _
  rw [orbit_step hp hv,orbit_step hr hv] at h
  linear_combination h

theorem resonance (hp : Span n P) (hr : Span m R) (ha : Span r A) (hb : Span r B)
    (hp' : Hit P) (hr' : Hit R)
    (hv : exp (s*η)^2 = 1) (he : ∀ u, A u * P (u+η) * R u = B u * P u * R (u+η))
    (u : ℂ) : exp (s*η)^(n+m) * orbit A η s u = orbit B η s u := by
  let d := exp (s*η)
  have h : d^n * orbit A η s u = d^m * orbit B η s u := by
    by_contra hc
    have hn := joint (((ha.orbit η s).smul (d^n)).sub ((hb.orbit η s).smul (d^m)))
      ((hp.orbit η s).mul (hr.orbit η s)) ⟨u,sub_ne_zero.mpr hc⟩
      (joint (hp.orbit η s) (hr.orbit η s) (hp'.orbit hp η s) (hr'.orbit hr η s))
    obtain ⟨x,hx⟩ := hn
    exact hx (orbit_eq hp hr hv he x)
  have hm : d^m*d^m = 1 := by rw [← sq,← pow_mul,mul_comm m 2,pow_mul]; exact (congrArg (· ^ m) hv).trans (one_pow m)
  change d^(n+m) * _ = _
  rw [pow_add,mul_comm (d^n),mul_assoc,h,← mul_assoc,hm,one_mul]

theorem wronskian_nonzero {c : ℂ} {D : ℂ → ℂ}
    (hp : Span n (fun u => P (2*u+ -η))) (hr : Span m (fun u => R (2*u+ -η)))
    (ha : Span r A) (hb : Span r B)
    (hp' : Hit (fun u => P (2*u+ -η))) (hr' : Hit (fun u => R (2*u+ -η)))
    (hv : exp (s*η)^2 = 1) (he : ∀ u, W P R A B η u = c * D u)
    (hno : ∃ u, exp (s*η)^(n+m) * orbit A η s u ≠ orbit B η s u) : c ≠ 0 := by
  rintro rfl
  obtain ⟨u,hu⟩ := hno
  apply hu
  refine resonance hp hr ha hb hp' hr' hv ?_ u
  intro y
  have h := he y
  rw [zero_mul,W,sub_eq_zero] at h
  rw [show 2*(y+η)+ -η = 2*y+η by ring,← sub_eq_add_neg]
  exact h

#print axioms resonance
#print axioms wronskian_nonzero
end XXZ.StringsIX.Wronskian
end
