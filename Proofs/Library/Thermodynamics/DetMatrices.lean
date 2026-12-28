import XXZ.PhaseFourDetVariation

/-! The matrices in step 65 (4), in increasing degree with δQ first.
Mathlib's sylvester f g uses g in the first group of columns, so the
actual matrix is sylvester Q (-T). -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Det
open Step37 Step37.FcWronskian
variable {n : ℕ} (z : ℂ) (x : Index n → ℂ)

def B := sylvester (Q n x) (-T n x) n n
def J := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (WeightedMap.jacobianAt (coordinate z) x)
def direction (j : Fin (n+n)) : Index n → ℂ := Pi.single (finSumFinEquiv.symm j) 1

theorem det_B (hz : z^2 ≠ 1) (hx : site n z x = X^(2*n)) :
    (B x).det = (-1)^n * resultant (Q n x) (T n x) (Q n x).natDegree (T n x).natDegree ∧
    (B x).det ≠ 0 := by
  obtain ⟨he,hn⟩ := Homogeneous.det_sylvester hz hx
  have h : (B x).det = (-1)^n * (sylvester (Q n x) (T n x) n n).det := by
    have hc : -T n x = C (-1:ℂ) * T n x := by rw [C_neg,C_1,neg_one_mul]
    rw [B,hc]
    exact resultant_C_mul_right (Q n x) (T n x) n n (-1)
  exact ⟨h.trans (congrArg ((-1:ℂ)^n * ·) he),by rw [h]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn⟩

theorem det_J :
    (J z x).det = (WeightedMap.jacobianAt (coordinate z) x).det :=
  Matrix.det_reindex_self _ _

theorem input_single (j : Fin n) : input n 0 (Pi.single j 1) = X^j.val := by
  ext k
  rw [coeff_X_pow]
  rcases lt_trichotomy k n with h | rfl | h
  · let i : Fin n := ⟨k,h⟩
    change (input n 0 _).coeff i.val = if i.val = j.val then _ else _
    simp only [input_low,Pi.single_apply,Fin.ext_iff]
  · rw [input_top,ite_eq_right j.isLt.ne']
  · rw [input_high _ _ _ _ h,ite_eq_right (by omega)]

theorem input_zero : input n 0 (fun _ => 0) = 0 := by
  induction n with
  | zero => simp [input]
  | succ n ih => simp [input,ih]

theorem left_direction (j : Fin n) :
    dQ (direction (Fin.castAdd n j)) = X^j.val ∧ dT (direction (Fin.castAdd n j)) = 0 := by
  have h₁ : (direction (Fin.castAdd n j)) ∘ Sum.inl = Pi.single j 1 := by
    funext i
    simp [direction,Pi.single_apply]
  have h₂ : (direction (Fin.castAdd n j)) ∘ Sum.inr = fun _ => 0 := by
    funext i
    simp [direction]
  rw [dQ,dT,h₁,h₂,input_single,input_zero]
  trivial

theorem right_direction (j : Fin n) :
    dQ (direction (Fin.natAdd n j)) = 0 ∧ dT (direction (Fin.natAdd n j)) = X^j.val := by
  have h₁ : (direction (Fin.natAdd n j)) ∘ Sum.inr = Pi.single j 1 := by
    funext i
    simp only [Function.comp_apply,direction,finSumFinEquiv_symm_apply_natAdd,Pi.single_apply,Sum.inr.injEq]
  have h₂ : (direction (Fin.natAdd n j)) ∘ Sum.inl = fun _ => 0 := by
    funext i
    simp only [Function.comp_apply,direction,finSumFinEquiv_symm_apply_natAdd,Pi.single_apply,reduceCtorEq,ite_false]
  rw [dQ,dT,h₁,h₂,input_single,input_zero]
  trivial

theorem col_polynomial {k : ℕ} (M : Odd.Mat k) (j : Fin k) (p : Polynomial ℂ)
    (hd : p.natDegree < k) (hc : ∀ i, M i j = p.coeff i.val) (a : S) :
    Odd.col M j a = aeval a p := by
  have h := aeval_eq_sum_range' hd a
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [h,Odd.col]
  exact Finset.sum_congr rfl fun i _ => by rw [hc,Algebra.smul_def]; rfl

private theorem entry (p : Polynomial ℂ) (hp : p.natDegree ≤ n) (j : Fin n) (i : Fin (n+n)) :
    (if i.val ∈ Set.Icc j.val (j.val+n) then p.coeff (i.val-j.val) else 0) =
      (p*X^j.val).coeff i.val := by
  simp only [coeff_mul_X_pow',Set.mem_Icc]
  split_ifs with h h' h'
  · rfl
  · omega
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rfl

theorem col_B (j : Fin (n+n)) (a : S) :
    Odd.col (B x) j a =
      aeval a (Q n x * dT (direction j) - T n x * dQ (direction j)) := by
  have ht : (-T n x).natDegree ≤ n := by
    rw [natDegree_neg]
    exact natDegree_le_of_degree_le (T_degree_lt _ _).le
  have hq : (Q n x).natDegree ≤ n := (Q_leading n x).2.le
  induction j using Fin.addCases with
  | left j =>
    rw [(left_direction j).1,(left_direction j).2,mul_zero,zero_sub,← neg_mul]
    apply col_polynomial
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
    · intro i
      rw [B,sylvester,Matrix.of_apply,Fin.addCases_left]
      exact entry _ ht j i
  | right j =>
    rw [(right_direction j).1,(right_direction j).2,mul_zero,sub_zero]
    apply col_polynomial
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
    · intro i
      rw [B,sylvester,Matrix.of_apply,Fin.addCases_right]
      exact entry _ hq j i

theorem col_J (j : Fin (n+n)) (a : S) :
    Odd.col (J z x) j a = aeval a (dSite z x (direction j)) := by
  apply col_polynomial
  · by_cases he : dSite z x (direction j) = 0
    · rw [he,natDegree_zero]; exact Nat.zero_lt_of_lt j.isLt
    exact (natDegree_lt_iff_degree_lt he).mpr (by
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro i hi
      rcases hi.eq_or_lt with e | h
      · subst i; exact input_top _ _ _
      · exact input_high _ _ _ _ h)
  · intro i
    rw [dSite,input_low,Function.comp_apply,fderiv_mapCoeff,direction,
        Matrix.mulVec_single_one,J,Matrix.reindex_apply]
    rfl

end XXZ.Step65.Det
