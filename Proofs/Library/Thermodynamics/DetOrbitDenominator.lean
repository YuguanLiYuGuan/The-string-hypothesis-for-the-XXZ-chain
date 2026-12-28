import XXZ.PhaseFourDetOrbitExtract
import XXZ.PhaseFourDetOrbitSize

/-! Step 65 orbit §2. Bound an extracted R factor by its weighted
Euclidean norm. In a product only one factor needs this estimate. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d M N : ℕ} {P L R D : ℂ[X]} {r : Rows m} {z u : ℂ} {B : ℝ}

def rowNorm (r : Rows m) (z : ℂ) :=
  Real.sqrt (∑ i, (b m z^i.val * ‖(r i).eval z‖)^2)

theorem rowNorm_nonneg (r : Rows m) (z : ℂ) : 0 ≤ rowNorm r z := Real.sqrt_nonneg _

theorem entry_le (r : Rows m) (z : ℂ) (i : Fin m) :
    b m z^i.val * ‖(r i).eval z‖ ≤ rowNorm r z := by
  unfold rowNorm
  apply (Real.le_sqrt (mul_nonneg (pow_nonneg (b_pos _ _).le _) (norm_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _))).mpr
  exact single_le_sum (f:=fun j : Fin m => (b m z^j.val * ‖(r j).eval z‖)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem eval_growth (hd : P.natDegree ≤ M) (hb : 1 ≤ B) (hu : ‖u‖ ≤ B) :
    ‖P.eval u‖ ≤ coeffSum P * B^M := by
  rw [eval_eq_sum,Polynomial.sum,coeffSum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hu _).trans
  exact pow_le_pow_right₀ hb ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd)

theorem eval_shifted (hd : P.natDegree ≤ M) (hu : ‖u‖ ≤ 10*b m z) :
    ‖P.eval u‖ ≤ coeffSum P * 10^M * b m z^M := by
  rw [mul_assoc,←mul_pow]
  exact eval_growth hd (by linarith [one_b m z]) hu

theorem Expanded.weighted (hr : Expanded L R r M)
    (hu : ‖u‖ ≤ 10*b m z) (he : L.eval u = z) :
    ‖R.eval u‖ ≤ (m:ℝ)*10^m*rowNorm r z := by
  rw [hr.eq,eval_finsetSum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin m, (10:ℝ)^m*rowNorm r z)
  · refine sum_le_sum fun i _ => ?_
    rw [eval_mul,eval_pow,eval_X,eval_comp,he,norm_mul,norm_pow]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _)
      (norm_nonneg _)).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) i.isLt.le) (entry_le _ _ _)
      (mul_nonneg (pow_nonneg (b_pos _ _).le _) (norm_nonneg _)) (by positivity)
  simp [mul_assoc]

theorem weighted_W (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : Expanded (orbitLambda m d) R r M)
    (he : (orbitEll m d).eval u = z) (hu : ‖u‖ ≤ 10*b m z)
    (hD : D.natDegree ≤ N) (hb : ∀ i : Fin m, coeffSum (W (angle d m) D (X^i.val)) ≤ B) :
    ‖(W (angle d m) D R).eval u‖ ≤
      m*(B*10^(N+m))*rowNorm r z*b m z^N := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  have hpos := b_pos m z
  rw [extract hm hd hr,eval_finsetSum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin m, (B*10^(N+m))*rowNorm r z*b m z^N)
  · refine sum_le_sum fun i _ => ?_
    rw [eval_mul,eval_comp,he,norm_mul]
    have hl := (W_le hs D (X^i.val)).trans (Nat.add_le_add hD (natDegree_X_pow_le _))
    have ha := (coeffSum_nonneg _).trans (hb i)
    apply (mul_le_mul_of_nonneg_left (eval_shifted hl hu) (norm_nonneg _)).trans
    rw [pow_add (b m z)]
    apply le_trans (b:=coeffSum (W (angle d m) D (X^i.val))*10^(N+i.val)*
      (b m z^i.val*‖(r i).eval z‖)*b m z^N)
    · exact le_of_eq (by ring)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul (hb i) (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_left i.isLt.le N)) (by positivity) ha)
      (entry_le _ _ _) (by positivity) (by positivity)
  simp [mul_assoc]

end XXZ.Step65.Orbits.Annulus
