import StringsIX.PathInitial

/-! §3 to §5.1. To obtain a logarithmic rate it suffices to integrate
the antisymmetric derivative. The product is only used at the endpoint. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open Complex Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 890000

def imbalance (s : ℝ) (A B : ℂ → ℂ) (v : ℂ) : ℂ :=
  (logDeriv B v - logDeriv A v) / (4*(s:ℂ))

def contrast (s : ℝ) (A B : ℂ → ℂ) (v : ℂ) : ℝ :=
  (Real.log ‖A v‖ - Real.log ‖B v‖) / (2*s)

theorem vertical_log {A : ℂ → ℂ} {v : ℂ} {t : ℝ}
    (ha : DifferentiableAt ℂ A (vertical v t)) (hn : A (vertical v t) ≠ 0) :
    HasDerivAt (fun x => Real.log ‖A (vertical v x)‖)
      (-(logDeriv A (vertical v t)).im/2) t := by
  have hh := log_norm (f:=fun x => A (v+x*I/2))
    (ha.hasDerivAt.comp (t:ℂ) ((((hasDerivAt_id' (t:ℂ)).mul_const I).div_const 2).const_add v)) hn
  change HasDerivAt (fun x => Real.log ‖A (vertical v x)‖)
    (deriv A (vertical v t) * (1*I/2) / A (vertical v t)).re t at hh
  rw [show deriv A (vertical v t) * (1*I/2) / A (vertical v t) =
    logDeriv A (vertical v t)*I/2 by rw [logDeriv_apply];ring] at hh
  simpa only [div_ofNat_re,mul_I_re] using hh

theorem contrast_deriv {A B : ℂ → ℂ} {v : ℂ} {t : ℝ} (s : ℝ)
    (ha : DifferentiableAt ℂ A (vertical v t)) (hn : A (vertical v t) ≠ 0)
    (hb : DifferentiableAt ℂ B (vertical v t)) (hm : B (vertical v t) ≠ 0) :
    HasDerivAt (fun x => contrast s A B (vertical v x))
      (imbalance s A B (vertical v t)).im t := by
  have he (x : ℂ) : (x/(4*(s:ℂ))).im = x.im/(4*s) := by
    rw [show 4*(s:ℂ) = ((4*s:ℝ):ℂ) by norm_num,div_ofReal_im]
  unfold contrast imbalance
  rw [he,sub_im,show ((logDeriv B (vertical v t)).im - (logDeriv A (vertical v t)).im)/(4*s) =
      (-(logDeriv A (vertical v t)).im/2 - -(logDeriv B (vertical v t)).im/2)/(2*s) by ring]
  exact ((vertical_log ha hn).sub (vertical_log hb hm)).div_const (2*s)

theorem contrast_integral {A B : ℂ → ℂ} {v : ℂ} {y : ℝ} (s : ℝ)
    (hf : ∀ t ∈ uIcc 0 y, DifferentiableAt ℂ A (vertical v t) ∧ A (vertical v t) ≠ 0 ∧
      DifferentiableAt ℂ B (vertical v t) ∧ B (vertical v t) ≠ 0)
    (hc : IntervalIntegrable (fun t => (imbalance s A B (vertical v t)).im) volume 0 y)
    (hm : ‖A v‖ = ‖B v‖) :
    (∫ t in (0:ℝ)..y, (imbalance s A B (vertical v t)).im) = contrast s A B (vertical v y) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => contrast s A B (vertical v t)) (fun t ht =>
      contrast_deriv s (hf t ht).1 (hf t ht).2.1 (hf t ht).2.2.1 (hf t ht).2.2.2) hc]
  simp [contrast,vertical,hm]

#print axioms contrast_deriv
#print axioms contrast_integral
end XXZ.StringsIX.Segment.Plane.Origin
end
