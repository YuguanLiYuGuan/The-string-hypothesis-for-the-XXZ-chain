import XXZ.PhaseThreeNearGate
import XXZ.PhaseThreeNearGram

/-! The words and trace matrix of step 14 on the unit circle in X.
Only entry bounds and the ordinary determinant expansion are used.
The numerical constant is deliberately coarse. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Arithmetic.Near
open Step33 Step37

variable {n : ℕ}

private theorem dim_le (n : ℕ) : (Fintype.card (Word n):ℝ) ≤ 2^(2*n) := by
  rw [show Fintype.card (Word n) = (2*n).choose n from sector_card _ _]
  exact_mod_cast Nat.choose_le_two_pow (2*n) n

private theorem mul_le (A B : Matrix (Word n) (Word n) ℂ) {a b : ℕ}
    (ha : ∀ u v, ‖A u v‖ ≤ 2^a) (hb : ∀ u v, ‖B u v‖ ≤ 2^b) (u v : Word n) :
    ‖(A*B) u v‖ ≤ (2:ℝ)^(2*n + (a+b)) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word n, ((2:ℝ)^a * 2^b) := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,pow_add,pow_add]
      exact mul_le_mul_of_nonneg_right (dim_le n) (by positivity)

private theorem word_le {x : ℂ} (hx : ‖x‖ = 1) (l : List ℕ) (u v : Word n) :
    ‖(l.map (fun j => (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) x))).prod u v‖ ≤
      (2:ℝ)^((12*n+2)*l.length) := by
  induction l generalizing u v with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply,List.length_nil,mul_zero,pow_zero]
    split <;> simp
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,
      show (12*n+2)*(l.length+1) = 2*n + ((10*n+2) + (12*n+2)*l.length) by ring]
    exact mul_le _ _ (transferCoeff_le n j hx) ih u v

private theorem trace_le (A B : Matrix (Word n) (Word n) ℂ) {a : ℕ}
    (ha : ∀ u v, ‖A u v‖ ≤ 2^a) (hb : ∀ u v, ‖B u v‖ ≤ 2^a) :
    ‖(A*B).trace‖ ≤ (2:ℝ)^(4*n+2*a) := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word n, (2:ℝ)^(2*n+(a+a)) :=
      sum_le_sum fun _ _ => mul_le _ _ ha hb _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,
        show 4*n+2*a = 2*n+(2*n+(a+a)) by omega,pow_add _ (2*n) (2*n+(a+a))]
      exact mul_le_mul_of_nonneg_right (dim_le n) (by positivity)

theorem integralGram_eval (l : WordIndex n → List ℕ) (x : ℂ) :
    (polyC (integralGram l)).eval x = traceGram (fun k =>
      ((l k).map (fun j => (transferCoeff n j).map
        (eval₂RingHom (algebraMap ℚ ℂ) x))).prod) := by
  have he : polyC (integralGram l) = ((integralGram l).map
      (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) =
      Int.castRingHom ℂ from Subsingleton.elim _ _]
    rfl
  rw [he,integralGram_map,eval_map]
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  change φ (traceGram (fun k => ((l k).map (transferCoeff n)).prod)) = _
  rw [← grm_traceGram_map]
  simp_rw [Upper.product_eval]
  rfl

theorem integralGram_le (l : WordIndex n → List ℕ) (hl : ∀ k, (l k).length ≤ 2*n)
    {x : ℂ} (hx : ‖x‖ = 1) :
    ‖(polyC (integralGram l)).eval x‖ ≤ (2:ℝ)^(62*n^2*((2*n).choose n)) := by
  let A := fun k => ((l k).map (fun j => (transferCoeff n j).map
    (eval₂RingHom (algebraMap ℚ ℂ) x))).prod
  let a := (12*n+2)*(2*n)
  have ha (k : WordIndex n) (u v : Word n) : ‖A k u v‖ ≤ 2^a :=
    (word_le hx (l k) u v).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ (hl k)))
  have hb := Matrix.det_le (A := Matrix.of fun i j => (A i * A j).trace)
    (abv := NormedField.toAbsoluteValue ℂ) (x := 2^(4*n+2*a))
    (fun i j => trace_le (A i) (A j) (ha i) (ha j))
  rw [nsmul_eq_mul,index_card] at hb
  rw [integralGram_eval]
  refine le_trans hb ?_
  have hf : (((2*n).choose n).factorial : ℝ) ≤ ((2:ℝ)^(2*n))^((2*n).choose n) := by
    exact_mod_cast ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (Nat.choose_le_two_pow (2*n) n) _))
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
  rw [← mul_pow,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.mul_le_mul_right
  unfold a
  by_cases h : n = 0
  · simp [h]
  · have : 1 ≤ n := by omega
    nlinarith

end XXZ.Arithmetic.Near
