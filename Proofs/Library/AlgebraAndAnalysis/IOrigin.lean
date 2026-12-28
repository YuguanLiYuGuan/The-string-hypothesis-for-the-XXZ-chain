import XXZ.Paper93BIBall
/-! For a regular centre fibre the constant coefficient cannot vanish. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 410000

theorem origin_of_regular {x : Values k 0}
    (hb : Function.Bijective (fderiv ℂ (auxiliaryMap k) x)) :
    (centerPolynomial x).eval 0 ≠ 0 := by
  by_cases hk : 0 < k
  · let i : Var k 0 := Sum.inl ⟨0,hk⟩
    have hi : eqIndex i = 0 := by simp [i,eqIndex]
    have ht (y : Values k 0) : (centerPolynomial y).eval 0 = y i ^ 2 := by
      have h : (first y).eval 0 = y i := by
        rw [←coeff_zero_eq_eval_zero,first_coeff]
        simp [Auxiliary.P,hk,i]
      rw [auxiliary_centre,centre]
      simp [h]
    have he (y : Values k 0) : auxiliaryMap k y i = y i ^ 2 := by
      change MvPolynomial.eval y (center i) = _
      rw [←centerPolynomial_low,hi,coeff_zero_eq_eval_zero,ht]
    intro hz
    rw [ht] at hz
    have hz' : x i = 0 := eq_zero_of_pow_eq_zero hz
    obtain ⟨v,hv⟩ := hb.2 1
    have hd := (centre_analytic x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_has_deriv x v) (by simp)
    rw [hv] at hd
    have h₁ : HasDerivAt (fun t : ℂ => (x+t • v) i ^ 2) 1 0 := by
      simpa only [Function.comp_apply,he,Pi.one_apply] using hasDerivAt_pi.mp hd i
    have h₂ := (hasDerivAt_pi.mp (line_has_deriv x v) i).pow 2
    have hc := h₁.unique h₂
    simp [hz'] at hc
  · have hz : k = 0 := by omega
    have hm : (centerPolynomial x).IsMonicOfDegree (2*k) := by
      obtain ⟨ht,he⟩ := coord_top (show k-0 ≤ k+0 by omega) (x:=x)
      exact ⟨by omega,ht⟩
    rw [show 2*k=0 by omega] at hm
    rw [isMonicOfDegree_zero_iff.mp hm]
    simp

theorem actual_origin (ha : CT.Attached A B m d R f P) (hm : 2 ≤ m)
    (hd : d.Coprime m) (i : Word n) : (f i).eval 0 ≠ 0 := by
  obtain ⟨k,w,x,a,hx,hlift,hr,_,he,_⟩ := ha i
  have h := congrArg (fun y : Param n m k 0 => y.2.1) hlift.initial
  change (a (angle d m)).2.1 = x.2.1 at h
  have ht := origin_of_regular (k:=k) (x:=(a (angle d m)).2.1)
    (centre_regular (k:=k) (w:=w) (p:=a (angle d m)) hm hd hx.bound hr)
  rw [h] at ht
  rw [he]
  exact ht

end XXZ.Paper93B.Centre
