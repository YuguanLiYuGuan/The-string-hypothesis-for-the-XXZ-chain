import XXZ.PhaseFourDetMatrices

/-! Step 65 (2) and (4) in the coefficient coordinates of (F).
The only outstanding column hypotheses here concern the unvaried
transfer equation, not the Sylvester or Jacobian matrices. -/
noncomputable section
open PowerSeries
namespace XXZ.Step65.Det
open Step37.FcWronskian
variable {n : ℕ} {z : ℂ} {x : Index n → ℂ} {F : S}

structure Exchange (z : ℂ) (x : Index n → ℂ) (F : S) : Prop where
  first : X^(2*(2*n)+1) ∣ Odd.flip (P z x) - F * P z x
  second : X^(2*(2*n)+1) ∣ Odd.flip (R z x) - F * R z x

theorem Exchange.variation (h : Exchange z x F) :
    Odd.Variation (alpha z) (nu z) (V z) F (Series.param (2*z)) (B x) (J z x) := by
  apply Odd.variation_of_exchange (p:=P z x) (q:=R z x)
    (fun j => dP z (direction j)) (fun j => dR z (direction j))
  · rw [← two_mul]; exact h.first
  · rw [← two_mul]; exact h.second
  · intro j
    rw [col_B,map_sub,map_mul,map_mul,Odd.bracket,R,dR,P,dP,← plus]
    ring
  · intro j
    rw [col_J,← column_deriv]
    unfold y m
    ring

theorem Exchange.det (h : Exchange z x F) (hz : z^2 ≠ 1) :
    (Odd.G (2*n) F (Series.param (2*z))).det * (B x).det =
      nu z ^ (2*n) * (J z x).det := by
  rw [two_mul n]
  exact h.variation.det (sub_ne_zero.mpr hz) (V_const z)

theorem P_ne (hz : z^2 ≠ 1) (hx : site n z x = Polynomial.X^(2*n)) : P z x ≠ 0 := by
  have hn : C (nu z) ≠ 0 := fun h => (show nu z ≠ 0 from sub_ne_zero.mpr hz)
    (by simpa using congrArg constantCoeff h)
  have hm : m z ≠ 0 := mul_ne_zero hn X_ne_zero
  have hy : y z ≠ 0 := right_ne_zero_of_mul (show d z * y z ≠ 0 by
    rw [d_y]; exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero))
  intro h
  have hh := column z x
  rw [hx,map_pow,Polynomial.aeval_X,h,map_zero,Odd.bracket,zero_mul,mul_zero,sub_zero] at hh
  have ht : (2:S) ≠ 0 := by
    intro h0
    have h2 := congrArg constantCoeff h0
    rw [←one_add_one_eq_two,map_add,map_one,map_zero] at h2
    norm_num at h2
  exact mul_ne_zero (mul_ne_zero ht hm) (pow_ne_zero _ hy) hh.symm

end XXZ.Step65.Det
