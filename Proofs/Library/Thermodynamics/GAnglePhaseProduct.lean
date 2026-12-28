import XXZ.PhaseFourGAnglePhaseRatio

/-! Step 68, step68_jacobian.md (6),(14) and Step 70,
step70_assignment.md §6. Multiply the finite factors at spacing 2ia,
keeping the signs of the self and adjacent terms. The punctured
identity determines the logarithmic derivative after cancellation. -/
noncomputable section
open Real Set Filter Finset
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {u : ℕ} {h q : ℕ → ℂ}

theorem shift_one (hh : ∀ i ≤ u, h i ≠ 0) :
    (∏ i ∈ range u, h (i+1)/h i) = h u/h 0 := by
  induction u with
  | zero => simp [hh 0 le_rfl]
  | succ u ih =>
    rw [prod_range_succ,ih (fun i hi => hh i (by omega))]
    field_simp [hh u (by omega)]

theorem shift_two (hq : ∀ i ≤ u+1, q i ≠ 0) :
    (∏ i ∈ range u, q i/q (i+2)) = (q 0*q 1)/(q u*q (u+1)) := by
  induction u with
  | zero => simp [hq 0 (by omega), hq 1 (by omega)]
  | succ u ih =>
    rw [prod_range_succ,ih (fun i hi => hq i (by omega))]
    field_simp [hq u (by omega),hq (u+1) (by omega),hq (u+2) (by omega)]

theorem row_sign (hu : 0 < u) : (-1:ℂ)^(u-1) * (-1)^u = -1 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [Nat.succ_sub_one,pow_succ,← mul_assoc,← mul_pow]
  simp

def fullProduct (h q : ℕ → ℂ) (u : ℕ) :=
  (-1:ℂ)^(u-1) * ∏ i ∈ range u, (-1)*(h (i+1)/h i)*(q i/q (i+2))

def endRatio (h q : ℕ → ℂ) (u : ℕ) := (h 0/h u)*(q u*q (u+1)/(q 0*q 1))

theorem fullProduct_eq (hu : 0 < u) (hh : ∀ i ≤ u, h i ≠ 0) (hq : ∀ i ≤ u+1, q i ≠ 0) :
    fullProduct h q u = -1 / endRatio h q u := by
  rw [fullProduct,prod_mul_distrib,prod_mul_distrib,prod_const,card_range,
    shift_one hh,shift_two hq,← mul_assoc,← mul_assoc,row_sign hu,endRatio]
  field_simp [hh 0 (by omega),hh u le_rfl,hq 0 (by omega),hq 1 (by omega),
    hq u (by omega),hq (u+1) le_rfl]

def reducedRatio (h q : ℕ → ℂ) (u : ℕ) (b c : ℂ) :=
  h 0/h u * (c*q (u+1)/(q 0*b))

theorem cancel_endRatio {a b c : ℂ} (ha : a ≠ 0)
    (hb : q 1 = a*b) (hc : q u = a*c) :
    endRatio h q u = reducedRatio h q u b c := by
  rw [endRatio,reducedRatio,hb,hc]
  congr 1
  rw [show a*c*q (u+1) = a*(c*q (u+1)) by ring,
    show q 0*(a*b) = a*(q 0*b) by ring,mul_div_mul_left _ _ ha]

variable {f g : ℂ → ℂ} {z : ℂ}

theorem logDeriv_punctured (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (h : f =ᶠ[𝓝[≠] z] g) :
    logDeriv f z = logDeriv g z := by
  have h0 : f z = g z :=
    tendsto_nhds_unique_of_eventuallyEq hf.continuousAt.continuousWithinAt
      hg.continuousAt.continuousWithinAt h
  have he := eventuallyEq_nhds_of_eventuallyEq_nhdsNE h h0
  rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,h0]

theorem fullProduct_logDeriv (hu : 0 < u) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hgne : g z ≠ 0)
    (he : ∀ᶠ w in 𝓝[≠] z, ∃ (H Q : ℕ → ℂ) (b c : ℂ),
       (∀ i ≤ u, H i ≠ 0) ∧ (∀ i ≤ u+1, Q i ≠ 0) ∧
       Q 1 = (w-z)*b ∧ Q u = (w-z)*c ∧
       f w = fullProduct H Q u ∧ g w = reducedRatio H Q u b c) :
    logDeriv f z = -logDeriv g z := by
  rw [← Assignment.negative_reciprocal hgne hg]
  apply logDeriv_punctured hf ((differentiableAt_const _).div hg hgne)
  filter_upwards [he,self_mem_nhdsWithin] with w hw hne
  obtain ⟨H,Q,b,c,hH,hQ,hb,hc,hu',hv⟩ := hw
  rw [hu',fullProduct_eq hu hH hQ,
    cancel_endRatio (sub_ne_zero.mpr (show w ≠ z from hne)) hb hc,Pi.div_apply,hv]

end XXZ.Step70.Angles.Phase
end

/-! The shifted differences in the product above come from
X(w) = sinh(w/2)². The same-string adjacent quotient and the
independent-string quotient have opposite signs after cancellation. -/
noncomputable section
namespace XXZ.Step70.Angles.Phase

def X (w : ℂ) := Complex.sinh (w/2)^2
def siteH (C : ℂ → ℂ) (w : ℂ) := Complex.tanh (w/2)*C (X w)

theorem X_detX (x θ : ℝ) : X ((x:ℂ)+θ*Complex.I) = detX x θ := rfl

theorem X_sub (w v : ℂ) :
    X w-X v = Complex.sinh ((w-v)/2) * Complex.sinh ((w+v)/2) := by
  rw [X,X,diff_sinh_sq,sub_div,add_div]

theorem X_plus (w b : ℂ) :
    X (w+2*b)-X w = Complex.sinh b * Complex.sinh (w+b) := by
  rw [X_sub,show (w+2*b-w)/2 = b by ring,show (w+2*b+w)/2 = w+b by ring]

theorem X_minus (w b : ℂ) :
    X (w-2*b)-X w = -Complex.sinh b * Complex.sinh (w-b) := by
  rw [X_sub,show (w-2*b-w)/2 = -b by ring,show (w-2*b+w)/2 = w-b by ring,
    Complex.sinh_neg]

theorem X_scale (w : ℂ) : 1+X w = Complex.cosh (w/2)^2 := by
  rw [X,Complex.cosh_sq,add_comm]

theorem sinh_half (w : ℂ) :
    Complex.sinh w = 2*Complex.sinh (w/2)*Complex.cosh (w/2) := by
  have h := Complex.sinh_two_mul (w/2)
  rw [show 2*(w/2) = w by ring] at h
  exact h

theorem self_ratio {w b : ℂ} (hb : Complex.sinh b ≠ 0) :
    (X (w-2*b)-X w)/(X (w+2*b)-X w) =
      -(Complex.sinh (w-b)/Complex.sinh (w+b)) := by
  rw [X_plus,X_minus,neg_mul,neg_div,mul_div_mul_left _ _ hb]

theorem site_ratio (C : ℂ → ℂ) {w b : ℂ} (hb : Complex.sinh b ≠ 0)
    (h₁ : Complex.cosh ((w+b)/2) ≠ 0) (h₂ : Complex.cosh ((w-b)/2) ≠ 0)
    (h₃ : Complex.sinh ((w-b)/2) ≠ 0) (h₄ : C (X (w-b)) ≠ 0) :
    (C (X (w+b))*(1+X (w-b)))/(C (X (w-b))*(1+X (w+b))) *
      ((X (w+2*b)-X w)/(X (w-2*b)-X w)) = -(siteH C (w+b)/siteH C (w-b)) := by
  rw [X_plus,X_minus,X_scale,X_scale,sinh_half (w+b),sinh_half (w-b),
    siteH,siteH,Complex.tanh_eq_sinh_div_cosh,Complex.tanh_eq_sinh_div_cosh]
  field_simp

theorem adjacent_ratio (w v b : ℂ) (h : Complex.sinh ((w+2*b-v)/2) ≠ 0) :
    (X (w+2*b)-X v)/(X (v-2*b)-X w) =
      -(Complex.sinh ((w+v+2*b)/2)/Complex.sinh ((w+v-2*b)/2)) := by
  rw [X_sub,X_sub,show (v-2*b-w)/2 = -((w+2*b-v)/2) by ring,Complex.sinh_neg,
    show (w+2*b+v)/2 = (w+v+2*b)/2 by ring,
    show (v-2*b+w)/2 = (w+v-2*b)/2 by ring,neg_mul,div_neg,mul_div_mul_left _ _ h]

theorem independent_ratio (w v b : ℂ) (h : Complex.sinh ((w-v)/2) ≠ 0) :
    (X w-X v)/(X (w+2*b)-X (v+2*b)) =
      Complex.sinh ((w+v)/2)/Complex.sinh ((w+v)/2+2*b) := by
  rw [X_sub,X_sub,show (w+2*b-(v+2*b))/2 = (w-v)/2 by ring,
    show (w+2*b+(v+2*b))/2 = (w+v)/2+2*b by ring,mul_div_mul_left _ _ h]

end XXZ.Step70.Angles.Phase
end
