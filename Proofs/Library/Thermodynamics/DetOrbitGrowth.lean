import XXZ.PhaseFourDetOrbitTransfer

/-! Step 65 orbit §2, upper bounds in (5), including the derivative. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m N a d : ℕ} {z : ℂ} {L R G P : ℂ[X]} {r g : Rows s} {A K δ : ℝ}

def coeffSum (P : ℂ[X]) := ∑ j ∈ P.support, ‖P.coeff j‖

theorem coeffSum_nonneg (P : ℂ[X]) : 0 ≤ coeffSum P := sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_power (hs : 0 < s) (z : ℂ) : ‖z‖ ≤ b s z^s := by
  rw [b_pow hs]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)

theorem growth (hs : 0 < s) (hP : P ≠ 0 → d + s*P.natDegree ≤ m) (z : ℂ) :
    b s z^d * ‖P.eval z‖ ≤ coeffSum P * b s z^m := by
  have hb := (b_pos s z).le
  rw [eval_eq_sum,Polynomial.sum,coeffSum,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hb _)).trans
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hp : P ≠ 0 := by intro he; simp [he] at hj
  have he := (Nat.add_le_add_left (Nat.mul_le_mul_left s
    (le_natDegree_of_ne_zero (mem_support_iff.mp hj))) d).trans (hP hp)
  rw [norm_mul,norm_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_power hs z) j)
    (pow_nonneg hb d)).trans
  rw [←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (one_b _ _) he

theorem growth_derivative (hs : 0 < s) (hP : P ≠ 0 → d + s*P.natDegree ≤ m) (z : ℂ) :
    (1+‖z‖) * (b s z^d * ‖P.derivative.eval z‖) ≤ 2*m*coeffSum P * b s z^m := by
  have hb := (b_pos s z).le
  have hn : 1+‖z‖ ≤ 2*b s z^s := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (one_b _ _)) (norm_le_power hs z)
  rw [derivative_eval,Polynomial.sum,coeffSum,Finset.mul_sum,Finset.sum_mul,←mul_assoc]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ (1+‖z‖)*(b s z^d))).trans
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hp : P ≠ 0 := by intro he; simp [he] at hj
  have he := (Nat.add_le_add_left (Nat.mul_le_mul_left s
    (le_natDegree_of_ne_zero (mem_support_iff.mp hj))) d).trans (hP hp)
  have hjm : j ≤ m := (Nat.le_mul_of_pos_left _ hs).trans ((Nat.le_add_left _ _).trans he)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  by_cases hj' : j = 0
  · rw [hj',Nat.cast_zero,mul_zero,zero_mul,mul_zero]
    positivity
  have ht : b s z^s * b s z^d * ‖z‖^(j-1) ≤ b s z^m := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_power hs z) (j-1)) (by positivity :
        0 ≤ b s z^s*b s z^d)).trans
    rw [←pow_mul,←pow_add,←pow_add,show s+d+s*(j-1)=d+s*j by
      rw [add_comm s d,add_assoc,add_comm s (s*(j-1)),←Nat.mul_succ,
        show (j-1).succ=j by omega]]
    exact pow_le_pow_right₀ (one_b _ _) he
  apply le_trans (b:=2*b s z^s * b s z^d *
    (‖P.coeff j‖*(m:ℝ) * ‖z‖^(j-1)))
  · gcongr
  apply le_trans (b:=2*m*‖P.coeff j‖ * (b s z^s * b s z^d * ‖z‖^(j-1)))
  · exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem Expanded.family_growth (h : Expanded L G g N) (hs : 0 < s) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ z (i : Fin s), b s z^i.val * ‖(g i).eval z‖ ≤ H*b s z^N := by
  refine ⟨∑ i, coeffSum (g i),sum_nonneg (fun _ _ => coeffSum_nonneg _),fun z i => ?_⟩
  apply (growth hs (h.bound i) z).trans
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun _ _ => coeffSum_nonneg _)
    (mem_univ i)) (pow_nonneg (b_pos _ _).le _)

end XXZ.Step65.Orbits.Annulus
