import XXZ.PhaseThreePrimitiveInterpolate

/-! In the interpolation proof we may multiply by a fixed extra polynomial
K with K(0) = 1, including powers of 1-Y². This clears also the factors
of shift zero. Its inverse in the formal power series ring recovers the
required coefficients from the interpolated ones. -/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n j d H : ℕ} {D : List Factor} {S : Set ℂ} {P : ℕ → ℂ[X]}
    {K B : ℂ[X]} {p : ℕ → Line n}

theorem test_coeff (x : Line n) (j : ℕ) (D : List Factor) (k : Fin (4*(2*n)+1)) :
    test x j D k = PowerSeries.coeff (k.val + offset D) (expanded x j D) := by
  unfold test W
  dsimp only
  rw [ite_eq_left (by omega),show ((k:ℤ) - ↑(2*n) + ↑(2*n + offset D)).toNat =
    k.val + offset D by omega]

private theorem cancel_K (hK : K.coeff 0 = 1) (F : PowerSeries ℂ) :
    (K : PowerSeries ℂ)⁻¹ * ((K : PowerSeries ℂ) * F) = F := by
  rw [← mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_coe,hK]; exact one_ne_zero),
    one_mul]

private theorem shifted_coeff (B : ℂ[X]) (hH : H ≤ 2*n) (D : List Factor)
    (k : Fin (4*(2*n)+1)) :
    (X^(2*n+offset D-H)*B).coeff (k.val + offset D) =
      shifted B H ((k:ℤ)-↑(2*n)) := by
  rw [coeff_X_pow_mul',shifted]
  split
  · rw [ite_eq_left (by omega)]
    congr 1
    omega
  · rw [ite_eq_right (by omega)]

theorem test_tendsto (hS : S.Infinite) (hH : H ≤ 2*n) (hK : K.coeff 0 = 1)
    (hd : ∀ᶠ i in atTop, (P i).natDegree ≤ d)
    (hp : ∀ᶠ i in atTop,
      (P i : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded (p i) j D)
    (ht : ∀ z ∈ S, Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * (P i).eval z)
      atTop (𝓝 (K.eval z * (z^(2*n+offset D-H)*B.eval z))))
    (k : Fin (4*(2*n)+1)) :
    Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * test (p i) j D k) atTop
      (𝓝 (shifted B H ((k:ℤ)-↑(2*n)))) := by
  let R := fun i => C ((p i).q ^ (-(H:ℤ))) * P i
  let Q := K * (X^(2*n+offset D-H)*B)
  have hr : ∀ᶠ i in atTop, (R i).natDegree ≤ d :=
    hd.mono fun i hi => (natDegree_C_mul_le ..).trans hi
  have he : ∀ z ∈ S, Tendsto (fun i => (R i).eval z) atTop (𝓝 (Q.eval z)) := by
    simpa only [R,Q,eval_mul,eval_C,eval_pow,eval_X] using ht
  have hc (m : ℕ) : Tendsto (fun i => PowerSeries.coeff m (R i : PowerSeries ℂ)) atTop
      (𝓝 (PowerSeries.coeff m (Q : PowerSeries ℂ))) := by
    simp only [coeff_coe]
    exact interp_limit hS hr he m
  have h := series_limit (K : PowerSeries ℂ)⁻¹ hc (k.val + offset D)
  unfold Q at h
  rw [coe_mul,cancel_K hK,coeff_coe,shifted_coeff B hH] at h
  apply h.congr'
  filter_upwards [hp] with i hi
  unfold R
  rw [coe_mul,coe_C,hi,mul_left_comm (K : PowerSeries ℂ)⁻¹,cancel_K hK,PowerSeries.coeff_C_mul,test_coeff]

theorem test_bounded (hS : S.Infinite) (hK : K.coeff 0 = 1)
    (hd : ∀ᶠ i in atTop, (P i).natDegree ≤ d)
    (hp : ∀ᶠ i in atTop,
      (P i : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded (p i) j D)
    (ht : ∀ z ∈ S, ∃ c : ℝ, ∀ᶠ i in atTop, ‖(P i).eval z‖ ≤ c)
    (k : Fin (4*(2*n)+1)) :
    ∃ c : ℝ, ∀ᶠ i in atTop, ‖test (p i) j D k‖ ≤ c := by
  have h (m : ℕ) : ∃ c : ℝ, ∀ᶠ i in atTop, ‖PowerSeries.coeff m (P i : PowerSeries ℂ)‖ ≤ c := by
    simp only [coeff_coe]
    exact interp_bound hS hd ht m
  obtain ⟨c,hc⟩ := series_bound (K : PowerSeries ℂ)⁻¹ h (k.val + offset D)
  refine ⟨c,?_⟩
  filter_upwards [hp,hc] with i hi h
  rw [hi,cancel_K hK,← test_coeff] at h
  exact h

end XXZ.Step61.Fixed.Comparison.Fused
