import XXZ.Paper93BHRForward

/-! Euclidean norms in the monomial bases of Q and T, and the
induced operator norms on the two coefficient spaces of dimension 2n. -/
noncomputable section
open Real Matrix
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.HR
open Step37.FcWronskian Step65.Det Step65.Orbits Step65.Station
variable {n : ℕ} {x : ℂ} {K : ℝ} {w : Index n → ℂ}

private theorem matrix_bound (hn : 1 ≤ n) (hk : 0 ≤ K)
    {A : Matrix (Fin (n+n)) (Fin (n+n)) ℂ}
    (h : ∀ i j, ‖A i j‖ ≤ 384 * 256^n * K) :
    ‖Matrix.toEuclideanCLM (𝕜:=ℂ) A‖ ≤ exp (644*n)*K := by
  have hd : (Fintype.card (Fin (n+n)):ℝ)^2 ≤ exp (4*n) := by
    rw [Fintype.card_fin,Nat.cast_add,show (4:ℝ)*n=2*n+2*n by ring,exp_add,←pow_two]
    apply pow_le_pow_left₀ (by positivity)
    linarith [add_one_le_exp (2*(n:ℝ))]
  have he : 384 * (256:ℝ)^n ≤ exp (640*n) := by
    simpa using max_cost (b:=0) hn
  refine (op_le (by positivity) h).trans ?_
  refine (mul_le_mul hd (mul_le_mul_of_nonneg_right he hk) (by positivity)
    (exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←exp_add,show (4:ℝ)*n + 640*n = 644*n by ring]

theorem sum_bound (hn : 1 ≤ n) (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K)
    (hw : ∀ i, ‖w i‖ ≤ K)
    (hd : ∀ i j, ‖(J (x/2) w)⁻¹ i j‖ ≤ K) :
    Annulus.euclidean (Q n w) + Annulus.euclidean (T n w) +
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (J (x/2) w)‖ +
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) ((J (x/2) w)⁻¹)‖ ≤ exp (648*n)*K := by
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hl : (n+1:ℝ)*K ≤ exp (644*n)*K := by
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (add_one_le_exp (644*n))) hk'
  have hq := (input_euclidean (a:=1) (u:=w ∘ Sum.inl)
    (by simpa using hk) (fun i => hw _)).trans hl
  have ht := (input_euclidean (a:=0) (u:=w ∘ Sum.inr)
    (by simpa using hk') (fun i => hw _)).trans hl
  have hj := matrix_bound hn hk' (linear_entries hx hk hw)
  have hD : K ≤ 384 * (256:ℝ)^n * K :=
    le_mul_of_one_le_left hk' (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num)))
  have hi := matrix_bound hn hk' (fun i j => (hd i j).trans hD)
  refine (add_le_add (add_le_add (add_le_add hq ht) hj) hi).trans ?_
  have he : 4 ≤ exp (4*n) := le_trans
    (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) (add_one_le_exp _)
  refine le_trans (b:=4*(exp (644*n)*K)) (by linarith) ?_
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [←mul_assoc,←exp_add,show (4:ℝ)*n + 644*n = 648*n by ring]

end XXZ.Paper93B.HR
