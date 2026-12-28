import XXZ.PhaseThreeDoublePoly

/-! Step 61 rank, §§3–4. Two Laplace expansions isolate the leading
coefficient as the alternant with one pair removed, times a nonzero
constant. The two contributing permutations have opposite signs and
the two degrees have opposite parity. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Double
open Step37
variable {n b : ℕ}

def pairAlt (r : Fin (n+2) → ℕ) (x : Fin n → ℝ) : ℝ[X] :=
  (polyMatrix r (Fin.cons X (Fin.cons (-X) (fun i => C (x i))))).det

theorem pairAlt_eval (r : Fin (n+2) → ℕ) (x : Fin n → ℝ) (t : ℝ) :
    (pairAlt r x).eval t = alt r (Fin.cons t (Fin.cons (-t) x)) := by
  rw [pairAlt, polyMatrix_eval]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => cases i using Fin.cases <;> simp

private def term (r : Fin (n+2) → ℕ) (x : Fin n → ℝ) (j : Fin (n+2))
    (k : Fin (n+1)) : ℝ[X] :=
  C ((-1:ℝ)^j.val * (-1:ℝ)^k.val *
      alt (fun i => r (j.succAbove (k.succAbove i))) x) *
    (Chebyshev.S ℝ (r j : ℤ) * (Chebyshev.S ℝ (r (j.succAbove k) : ℤ)).comp (-X))

private theorem expand_pairAlt (r : Fin (n+2) → ℕ) (x : Fin n → ℝ) :
    pairAlt r x = ∑ j, ∑ k, term r x j k := by
  let A := polyMatrix r (Fin.cons X (Fin.cons (-X) (fun i => C (x i))))
  change A.det = _
  rw [det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [det_succ_row_zero, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hdet : ((A.submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove).det =
      C (alt (fun i => r (j.succAbove (k.succAbove i))) x) := by
    rw [alt, RingHom.map_det]
    congr 1
    ext i l
    simp only [A,submatrix_apply,polyMatrix,Matrix.of_apply,Fin.cons_succ,comp_C]
    rfl
  rw [hdet, term]
  simp only [A, submatrix_apply, polyMatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    comp_X, map_mul, map_pow, map_neg, map_one]
  ring

private theorem top_product (p q e : ℕ) (h : p + q ≤ e) :
    (Chebyshev.S ℝ (p : ℤ) * (Chebyshev.S ℝ (q : ℤ)).comp (-X)).coeff e =
      if p + q = e then (-1:ℝ)^q else 0 := by
  have hq : ((Chebyshev.S ℝ (q : ℤ)).comp (-X)).natDegree ≤ q :=
    natDegree_comp_le.trans (by rw [natDegree_S, natDegree_neg, natDegree_X, mul_one])
  split
  next he =>
    subst e
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_S p).le hq]
    have hp := (monic_S p).coeff_natDegree
    rw [natDegree_S] at hp
    have hq' := (Chebyshev.S ℝ (q : ℤ)).coeff_comp_degree_mul_degree
      (show (-X : ℝ[X]).natDegree ≠ 0 by simp)
    rw [natDegree_S, natDegree_neg, natDegree_X, mul_one,
      (monic_S q).leadingCoeff, leadingCoeff_neg, leadingCoeff_X, one_mul] at hq'
    rw [hp,one_mul,hq']
  next he =>
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_S]; omega)

private theorem term_coeff (r : Fin (n+2) → ℕ) (x : Fin n → ℝ) (j : Fin (n+2))
    (k : Fin (n+1)) (e : ℕ) (h : r j + r (j.succAbove k) ≤ e) :
    (term r x j k).coeff e =
    (-1:ℝ)^j.val * (-1:ℝ)^k.val *
      alt (fun i => r (j.succAbove (k.succAbove i))) x *
    (if r j + r (j.succAbove k) = e then (-1:ℝ)^r (j.succAbove k) else 0) := by
  rw [term, coeff_C_mul, top_product _ _ _ h]

private theorem term_zero (r : Fin (n+2) → ℕ) (x : Fin n → ℝ) (j : Fin (n+2))
    (k : Fin (n+1)) (e : ℕ) (h : r j + r (j.succAbove k) < e) :
    (term r x j k).coeff e = 0 := by
  rw [term_coeff _ _ _ _ _ h.le, ite_eq_right h.ne, mul_zero]

theorem Degrees.first {r : Fin (n+2) → ℕ} (hr : Degrees (b+1) r) :
    r 0 = r (0 : Fin (n+1)).succ + 1 :=
  hr.pair _ _ (by simp) (by simp) rfl

theorem pairAlt_coeff {r : Fin (n+2) → ℕ} (x : Fin n → ℝ)
    (hr : Degrees (b+1) r) (E : ℕ) (hE : r 0 ≤ E+1) :
    (pairAlt r x).coeff (E+1+E) =
      if r 0 = E+1 then
        (((-1:ℝ)^E - (-1:ℝ)^(E+1)) * alt (fun i => r i.succ.succ) x)
      else 0 := by
  have hpair := hr.first
  have ht (i : Fin n) : r i.succ.succ < r (0 : Fin (n+1)).succ :=
    hr.anti (by simp only [Fin.lt_def,Fin.val_succ,Fin.val_zero]; omega)
  have hz (j : Fin (n+2)) : r j ≤ r 0 := hr.anti.antitone (Fin.zero_le j)
  rw [expand_pairAlt, finsetSum_coeff, Fin.sum_univ_succ]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  have hrest : ∀ j : Fin n,
      (∑ k, term r x j.succ.succ k).coeff (E+1+E) = 0 := by
    intro j
    rw [finsetSum_coeff]
    exact sum_eq_zero fun k _ => term_zero _ _ _ _ _ (by
      have := hz (j.succ.succ.succAbove k)
      have := ht j
      omega)
  rw [sum_eq_zero (fun j _ => hrest j),add_zero,finsetSum_coeff,finsetSum_coeff]
  have h0 : (∑ k, (term r x 0 k).coeff (E+1+E)) =
      (term r x 0 0).coeff (E+1+E) := by
    rw [Fin.sum_univ_succ]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro k _
    apply term_zero
    rw [Fin.zero_succAbove]
    have := ht k
    omega
  have h1 : (∑ k, (term r x (0 : Fin (n+1)).succ k).coeff (E+1+E)) =
      (term r x (0 : Fin (n+1)).succ 0).coeff (E+1+E) := by
    rw [Fin.sum_univ_succ]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro k _
    apply term_zero
    rw [Fin.succ_succAbove_succ, Fin.zero_succAbove]
    have := ht k
    omega
  rw [h0, h1]
  by_cases h : r 0 = E+1
  · have he : r (0 : Fin (n+1)).succ = E := by omega
    have he0 : r 0 + r ((0 : Fin (n+2)).succAbove 0) = E+1+E := by
      rw [Fin.zero_succAbove]; omega
    have he1 : r (0 : Fin (n+1)).succ + r ((0 : Fin (n+1)).succ.succAbove 0) = E+1+E := by
      rw [Fin.succ_succAbove_zero]; omega
    rw [term_coeff _ _ _ _ _ he0.le, term_coeff _ _ _ _ _ he1.le,
      ite_eq_left he0, ite_eq_left he1, ite_eq_left h]
    simp only [Fin.val_zero, Fin.val_succ, Fin.zero_succAbove, Fin.succ_succAbove_zero,
      Fin.succ_succAbove_succ, pow_zero, zero_add, pow_one, he, h]
    ring
  · rw [term_zero _ _ _ _ _ (by rw [Fin.zero_succAbove]; omega),
      term_zero _ _ _ _ _ (by rw [Fin.succ_succAbove_zero]; omega), ite_eq_right h, add_zero]

end XXZ.Step61.Fixed.Double
