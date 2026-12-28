import XXZ.PhaseFourDetEndpointJacobian

/-! Uniform integrability of branch log determinants given the two
entry estimates of step 70, determinant (2). No bound on a minor
or on a leading principal pivot is needed. -/
noncomputable section
open Real Matrix
namespace XXZ.Step65.Physical
open Det.Isotropic
variable {n : ℕ} {b : ℝ} {A D : Square n}

theorem det_upper (ha : ∀ i j, ‖A i j‖ ≤ exp (b*n)) :
    ‖A.det‖ ≤ exp ((4 + 2*b)*n^2) := by
  have hh := Matrix.det_le (A:=A) (abv:=NormedField.toAbsoluteValue ℂ)
    (x:=exp (b*n)) ha
  rw [nsmul_eq_mul,Fintype.card_fin] at hh
  refine le_trans hh ?_
  have he : ((n+n).factorial:ℝ) ≤ exp ((n:ℝ) + n) ^ (n+n) := by
    apply le_trans (b:=((↑(n+n):ℝ))^(n+n)) (by exact_mod_cast Nat.factorial_le_pow (n+n))
    exact pow_le_pow_left₀ (by positivity) (by push_cast;linarith [add_one_le_exp ((n:ℝ)+n)]) _
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  push_cast
  apply le_of_eq
  congr 1
  ring

theorem det_bound (hn : 0 < n) (ha : ∀ i j, ‖A i j‖ ≤ exp (b*n))
    (hd : ∀ i j, ‖D i j‖ ≤ exp (b*n)) (h : A*D = 1) :
    |log ‖A.det‖ / (n:ℝ)^2| ≤ 4 + 2*b := by
  have hh := congrArg Matrix.det h
  rw [det_mul,det_one] at hh
  have hp : A.det * D.det ≠ 0 := by rw [hh]; exact one_ne_zero
  have h1 := norm_pos_iff.mpr (left_ne_zero_of_mul hp)
  have h2 := norm_pos_iff.mpr (right_ne_zero_of_mul hp)
  have hl := congrArg (fun z : ℂ => log ‖z‖) hh
  rw [norm_mul,log_mul h1.ne' h2.ne',norm_one,log_one] at hl
  rw [abs_div,abs_of_pos (show (0:ℝ)<(n:ℝ)^2 by positivity),div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by linarith [(log_le_iff_le_exp h2).mpr (det_upper hd)],
    (log_le_iff_le_exp h1).mpr (det_upper ha)⟩

end XXZ.Step65.Physical
end
