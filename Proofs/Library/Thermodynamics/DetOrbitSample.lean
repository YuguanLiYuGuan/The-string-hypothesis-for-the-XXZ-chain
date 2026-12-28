import XXZ.PhaseFourDetOrbitLambda

/-! Step 65 orbit §2. Control the derivative at every point of the
actual shifted orbit, hence every denominator in the interpolation. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d : ℕ} {v : ℂ}

theorem sinh_upper (hv : 32 ≤ ‖exp (2*v)‖) (hv' : ‖exp (2*v)‖ ≤ 40) :
    ‖sinh (2*v)‖ ≤ 21 := by
  have hi : ‖(exp (2*v))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by linarith)
  rw [sinh,exp_neg,norm_div]
  norm_num
  linarith [norm_sub_le (exp (2*v)) (exp (2*v))⁻¹]

theorem sinh_lower (hm : 2 ≤ m) (hv : 32 ≤ ‖exp (2*v)‖) :
    21 * (4:ℝ)^m ≤ 4 * ‖sinh ((m:ℂ)*(2*v))‖ := by
  have h : 64 * (4:ℝ)^m ≤ ‖exp (2*v)‖^m := by
    apply le_trans (b:=(8:ℝ)^m*4^m)
    · exact mul_le_mul_of_nonneg_right ((by norm_num : (64:ℝ) ≤ 8^2).trans
        (pow_le_pow_right₀ (by norm_num) hm)) (by positivity)
    rw [←mul_pow,show (8:ℝ)*4=32 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) hv _
  have h₁ : 1 ≤ (4:ℝ)^m := one_le_pow₀ (by norm_num)
  have h₂ : ‖(exp (2*v)^m)⁻¹‖ ≤ 1 := by
    rw [norm_inv,norm_pow]
    exact inv_le_one_of_one_le₀ (by linarith)
  have ht := norm_sub_norm_le (exp (2*v)^m) (exp (2*v)^m)⁻¹
  rw [norm_pow] at ht
  rw [sinh,exp_neg,exp_nat_mul,norm_div,Complex.norm_ofNat]
  linarith

theorem line_derivative (hm : 2 ≤ m) (hv : 32 ≤ ‖exp (2*v)‖) (hv' : ‖exp (2*v)‖ ≤ 40) :
    1 ≤ ‖(derivative (orbitZ m)).eval (s v)‖ := by
  have he := congrArg norm (orbitB_eval m v)
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat] at he
  have hq : 21 ≤ ‖(orbitB m).eval (s v)‖ * ‖sinh (2*v)‖ := by
    rw [he,div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (sinh_lower hm hv)
  have ht := hq.trans (mul_le_mul_of_nonneg_left (sinh_upper hv hv') (norm_nonneg _))
  rw [orbit_derivative,eval_mul,eval_C,norm_mul,Complex.norm_natCast]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ m by omega)) (by linarith)

theorem samples (hm : 2 ≤ m) (hd : d.Coprime m)
    (hv : 32 ≤ ‖exp (2*v)‖) (hv' : ‖exp (2*v)‖ ≤ 40) :
    Samples (fun i : Fin m => s (v+(i.val:ℂ)*angle d m)) := by
  have hm' : 0 < m := by omega
  have hi := orbit_nodes (angle_re d m) (angle_regular hm' hd) (line_pos hv)
  have ht (i : Fin m) : ‖exp (2*(v+(i.val:ℂ)*angle d m))‖ = ‖exp (2*v)‖ :=
    line_shift (by simp [angle_re]) v
  refine ⟨hi,fun i => line_upper (by rwa [ht]) (by rwa [ht]),fun i => ?_⟩
  let f := fun i : Fin m => s (v+(i.val:ℂ)*angle d m)
  have hh := Lagrange.eval_nodal_derivative_eval_node_eq (v:=f) (mem_univ i)
  have hn : Lagrange.nodal univ f = orbitZ m-C ((orbitZ m).eval (s v)) :=
    orbit_complete hm' hd (line_pos hv)
  rw [hn,derivative_sub,derivative_C,sub_zero,Lagrange.eval_nodal] at hh
  change 1 ≤ ‖∏ j ∈ univ.erase i, (f i-f j)‖
  rw [←hh]
  exact line_derivative hm (by rwa [ht]) (by rwa [ht])

end XXZ.Step65.Orbits.Annulus
