import XXZ.FcScale
import XXZ.FcPivots

/-! Leading comparison in the TQ identity of finite.tex (free ends).
The identity is needed on a positive real ray, not at the zeros of Q. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step37.FcWronskian

def common (n : ℕ) (η : ℂ) (u : ℝ) := rayScale η u ^ (n+n) * sinh η ^ (2*(2*n))

theorem a_scaled (n : ℕ) (x : Index n → ℂ) {η : ℂ} (hη : sinh η ≠ 0) :
    Tendsto (fun u : ℝ => common n η u * betheA n x η u)
      atTop (𝓝 (exp η ^ (n+n))) := by
  have hs := s_scaled η η
  rw [add_sub_cancel_right] at hs
  have h := (transfer_prefactor η).1.mul
    (input_scaled η hs (n+n) 1 (mapCoeff n (cosh η) x ∘ finSumFinEquiv.symm))
  rw [mul_one, one_mul] at h
  apply h.congr'
  filter_upwards with u
  simp only [common, betheA, site_reconstruct]
  have hh := pow_ne_zero (2*(2*n)) hη
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp

theorem d_scaled (n : ℕ) (x : Index n → ℂ) {η : ℂ} (hη : sinh η ≠ 0) :
    Tendsto (fun u : ℝ => common n η u * betheD n x η u)
      atTop (𝓝 ((exp η)⁻¹ ^ (n+n))) := by
  have hs := s_scaled η 0
  simp only [add_zero, zero_sub, exp_neg] at hs
  have h := (transfer_prefactor η).2.mul
    (input_scaled η hs (n+n) 1 (mapCoeff n (cosh η) x ∘ finSumFinEquiv.symm))
  rw [mul_one, one_mul] at h
  apply h.congr'
  filter_upwards with u
  simp only [common, betheD_eq, site_reconstruct]
  have hh := pow_ne_zero (2*(2*n)) hη
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp

theorem shift0 (η : ℂ) :
    Tendsto (fun u : ℝ => rayScale η u * s (u+η/2)) atTop (𝓝 1) := by
  simpa only [show η/2+η/2-η = 0 by ring, exp_zero] using s_scaled η (η/2)

theorem shiftM (η : ℂ) :
    Tendsto (fun u : ℝ => rayScale η u * s (u-η/2)) atTop (𝓝 ((exp η)⁻¹ ^ 2)) := by
  simpa only [show -(η/2)+ -(η/2)-η = -(η+η) by ring, exp_neg,
    exp_add, mul_inv, sq, sub_eq_add_neg] using s_scaled η (-(η/2))

theorem shiftP (η : ℂ) :
    Tendsto (fun u : ℝ => rayScale η u * s (u+3*η/2)) atTop (𝓝 (exp η ^ 2)) := by
  simpa only [show 3*η/2+3*η/2-η = η+η by ring, exp_add, sq] using s_scaled η (3*η/2)

private theorem pivot_eval {n : ℕ} {z : ℂ} (hz : z ≠ 0) (j : ℕ) (hj : j ≤ n) :
    z ^ (n+n) * (z⁻¹ ^ 2)^j = z ^ (2*n-2*j) ∧
    z⁻¹ ^ (n+n) * (z ^ 2)^j = (z ^ (2*n-2*j))⁻¹ := by
  rw [← pow_mul, ← pow_mul, ← two_mul, inv_pow, inv_pow,
    pow_sub₀ _ hz (Nat.mul_le_mul_left 2 hj), mul_inv, inv_inv]
  exact ⟨rfl,rfl⟩
theorem tau_scaled (n : ℕ) (x : Index n → ℂ) {η : ℂ} (hη : sinh η ≠ 0)
    (τ : ℝ → ℂ) (ht : ∀ᶠ u in atTop,
      τ u * betheDenominator n x η u = betheNumerator n x η u) :
    Tendsto (fun u => common n η u * τ u) atTop (𝓝 2) := by
  have hm := (a_scaled n x hη).mul (input_scaled η (shiftM η) n 1 (x ∘ Sum.inl))
  have hp := (d_scaled n x hη).mul (input_scaled η (shiftP η) n 1 (x ∘ Sum.inl))
  have h0 := input_scaled η (shift0 η) n 1 (x ∘ Sum.inl)
  obtain ⟨hm',hp'⟩ := pivot_eval (exp_ne_zero η) n (n := n) (le_refl _)
  rw [mul_one, hm', Nat.sub_self, pow_zero] at hm
  rw [mul_one, hp', Nat.sub_self, pow_zero, inv_one] at hp
  rw [one_pow, mul_one] at h0
  have h := (hm.add hp).div h0 one_ne_zero
  rw [one_add_one_eq_two, div_one] at h
  apply h.congr'
  filter_upwards [ht,h0.eventually_ne one_ne_zero] with u hu hne
  apply (div_eq_iff hne).mpr
  unfold betheNumerator betheDenominator Q at hu
  linear_combination -(common n η u * rayScale η u ^ n) * hu

/-- Only the terms of Q through order j are needed in this limit. -/
def low (n : ℕ) (x : Index n → ℂ) (j : Fin n) :=
  input j.val (x (.inl j)) (fun i => x (.inl (i.castLT (i.isLt.trans j.isLt))))

def remainderValue (n : ℕ) (η : ℂ) (x : Index n → ℂ) (τ : ℂ)
    (p : ℂ[X]) (u : ℝ) : ℂ :=
  τ * p.eval (s (u+η/2)) - betheA n x η u * p.eval (s (u-η/2)) -
    betheD n x η u * p.eval (s (u+3*η/2))

theorem low_limit (n : ℕ) (x : Index n → ℂ) {η : ℝ} (hη : 0 < η)
    (τ : ℝ → ℂ) (ht : ∀ᶠ u in atTop,
      τ u * betheDenominator n x η u = betheNumerator n x η u) (j : Fin n) :
    Tendsto (fun u => common n η u * rayScale η u ^ j.val *
      remainderValue n η x (τ u) (low n x j) u) atTop
      (𝓝 ((fcQPivot (Real.exp η) j : ℂ) * x (.inl j))) := by
  have hh : sinh (η : ℂ) ≠ 0 := by
    rw [← ofReal_sinh]
    exact ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hη).ne'
  let v : Fin j.val → ℂ := fun i => x (.inl (i.castLT (i.isLt.trans j.isLt)))
  let a := x (.inl j)
  have hm := (a_scaled n x hh).mul (input_scaled η (shiftM η) j.val a v)
  have hp := (d_scaled n x hh).mul (input_scaled η (shiftP η) j.val a v)
  have h0 := (tau_scaled n x hh τ ht).mul (input_scaled η (shift0 η) j.val a v)
  obtain ⟨hm',hp'⟩ := pivot_eval (exp_ne_zero η) j.val j.isLt.le
  rw [← mul_assoc, hm'] at hm
  rw [← mul_assoc, hp'] at hp
  rw [one_pow, one_mul] at h0
  simp only [fcQPivot, ofReal_sub, ofReal_ofNat, ofReal_pow, ofReal_exp, ofReal_inv, sub_mul]
  apply ((h0.sub hm).sub hp).congr'
  filter_upwards with u
  unfold remainderValue low
  dsimp [v,a]
  ring

end XXZ.Step37.FcWronskian
