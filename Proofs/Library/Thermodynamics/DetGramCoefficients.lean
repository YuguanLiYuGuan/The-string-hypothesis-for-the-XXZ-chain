import XXZ.PhaseFourDetGram
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Polynomial multiplication, with the initial d and final h coefficients
listed as separate row blocks. Evaluation at d zeros annihilates it. -/
noncomputable section
open Matrix Complex Polynomial Finset
namespace XXZ.Step70.Volume
variable {d h q N : ℕ} {F : ℂ[X]}

def firstRows (d h : ℕ) (F : ℂ[X]) : Matrix (Fin d) (Fin h) ℂ :=
  Matrix.of fun i j => (F*X^j.val).coeff i.val

def finalRows (d h : ℕ) (F : ℂ[X]) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j => (F*X^j.val).coeff (d+i.val)

def multiply (d h : ℕ) (F : ℂ[X]) := fromRows (firstRows d h F) (finalRows d h F)

def evaluate (y : Fin d → ℂ) (h : ℕ) : Matrix (Fin d) (Fin d ⊕ Fin h) ℂ :=
  fromCols (vandermonde y) (Matrix.of fun i j => y i ^ (d+j.val))

theorem last_det (hF : F.IsMonicOfDegree d) (h : ℕ) :
    (finalRows d h F).det=1 := by
  have h₁ : (finalRows d h F).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_mul_X_pow _ hF.2.ne_zero,hF.1]
    exact Nat.add_lt_add_left hj _
  have h₂ (i : Fin h) : finalRows d h F i i=1 := by
    have hh := (hF.2.mul (monic_X_pow i.val)).coeff_natDegree
    rw [natDegree_mul_X_pow _ hF.2.ne_zero,hF.1] at hh
    exact hh
  rw [det_of_isUpperTriangular h₁]
  simp [h₂]

theorem evaluate_mul (hd : F.natDegree ≤ d) (h : ℕ) (y : Fin d → ℂ)
    (hy : ∀ i, F.IsRoot (y i)) : evaluate y h * multiply d h F=0 := by
  ext i j
  have hb : (F*X^j.val).natDegree<d+h := by
    exact (natDegree_mul_le_of_le hd (natDegree_X_pow_le _)).trans_lt
      (Nat.add_lt_add_left j.isLt _)
  have hh : (F*X^j.val).eval (y i)=0 := by rw [eval_mul,show F.eval (y i)=0 from hy i,zero_mul]
  rw [eval_eq_sum_range' hb,sum_range_add] at hh
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,evaluate,multiply,firstRows,finalRows,
    fromRows_apply_inl,fromRows_apply_inr,fromCols_apply_inl,fromCols_apply_inr,
    Matrix.of_apply,vandermonde_apply,Matrix.zero_apply]
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at hh
  simpa only [mul_comm _ (y i ^ _)] using hh

theorem evaluate_rows (hF : F.IsMonicOfDegree d) (h : ℕ)
    (y : Fin d → ℂ) (hy : ∀ i, F.IsRoot (y i)) :
    rows (evaluate y h) = ‖(vandermonde y).det‖ * columns (multiply d h F) :=
  output _ _ _ _ (last_det hF h) (evaluate_mul hF.1.le h y hy)

/-- As in PhaseThreeDiscPairs.twice, swap the two indices to pass from
unordered pairs to all off-diagonal entries. -/
theorem twice (a : Fin q → Fin q → ℝ) (ha : ∀ i j, a i j=a j i) :
    (∏ i : Fin q, ∏ j ∈ Ioi i, a i j)^2 =
    ∏ i : Fin q, ∏ j : Fin q, if i=j then 1 else a i j := by
  have he (i : Fin q) : Ioi i=univ.filter (fun j => i<j) := by ext;simp
  have hf : (∏ i : Fin q, ∏ j : Fin q, if i<j then a i j else 1)=
      (∏ i : Fin q, ∏ j : Fin q, if j < i then a i j else 1) := by
    rw [prod_comm]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [ha j i]
  simp only [he,prod_filter,sq]
  conv_lhs => rhs;rw [hf]
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,h.ne]
  · subst j;simp
  simp [h,h.not_gt,h.ne']

theorem det_square (r : Fin q → ℂ) :
    ‖(vandermonde r).det‖^2 =
      ∏ i : Fin q, ∏ j : Fin q, if i=j then 1 else ‖r i-r j‖ := by
  simp only [det_vandermonde,norm_prod]
  rw [twice (fun i j => ‖r j-r i‖) (fun _ _ => norm_sub_rev _ _)]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [norm_sub_rev]

theorem det_unorder (e : Fin N ≃ Fin q × Bool) (u : Fin q × Bool → ℂ) :
    ‖(vandermonde (u ∘ e)).det‖^2 =
    ∏ i : Fin q, ∏ j : Fin q, ∏ t : Bool, ∏ r : Bool,
      if (i,t)=(j,r) then 1 else ‖u (i,t)-u (j,r)‖ := by
  have hh (i : Fin q × Bool) : (∏ j, if i=e j then 1 else ‖u i-u (e j)‖) =
      ∏ j, if i=j then 1 else ‖u i-u j‖ :=
    e.prod_comp (fun j => if i=j then 1 else ‖u i-u j‖)
  have ht : (∏ i : Fin N, ∏ j, if e i=j then 1 else ‖u (e i)-u j‖) =
      ∏ i, ∏ j, if i=j then 1 else ‖u i-u j‖ :=
    e.prod_comp (fun i => ∏ j, if i=j then 1 else ‖u i-u j‖)
  rw [det_square]
  simp only [Function.comp_apply,←e.injective.eq_iff,hh,ht]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fintype.prod_prod_type]
  rw [prod_comm]

theorem eval_columns (A : Matrix (Fin q) (Fin q) ℂ) (r : Fin q → ℂ) (i j : Fin q) :
    (vandermonde r*A) i j=∑ k : Fin q, A k j * r i ^ k.val := by
  simp only [Matrix.mul_apply,vandermonde_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem eval_low (P : Fin q → ℂ[X]) (r : Fin q → ℂ)
    (hp : ∀ i, (P i).degree<q) (i j : Fin q) :
    (vandermonde r*Matrix.of (fun k l : Fin q => (P l).coeff k.val)) i j=(P j).eval (r i) := by
  rw [eval_columns,eval_eq_sum,←sum_fin (fun k a => a*r i^k) (by simp) (hp j)]
  rfl

theorem diagonal_data (A : Matrix (Fin q) (Fin q) ℂ) (r c : Fin q → ℂ)
    (he : vandermonde r*A=diagonal c) :
    ‖(vandermonde r).det‖*‖A.det‖=∏ i, ‖c i‖ := by
  rw [←norm_mul,←det_mul,he,det_diagonal,norm_prod]

theorem diag_root (A : Matrix (Fin q) (Fin q) ℂ) (r c : Fin q → ℂ)
    (hr : Function.Injective r)
    (he : vandermonde r*A=diagonal (fun i => -c i * ∏ j ∈ univ.erase i, (r i-r j))) :
    ‖A.det‖=‖(vandermonde r).det‖*(∏ i, ‖c i‖) := by
  have hv := norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
  apply mul_left_cancel₀ hv
  rw [diagonal_data _ _ _ he,←mul_assoc,←sq,det_square,mul_comm]
  simp only [norm_mul,norm_neg,norm_prod]
  rw [prod_mul_distrib]
  apply congrArg (fun b => (∏ i, ‖c i‖)*b)
  refine prod_congr rfl fun i _ => ?_
  have h : univ.erase i=univ.filter (fun j => i≠j) := by
    ext j
    simp [ne_comm]
  rw [h,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i=j <;> simp [h]

end XXZ.Step70.Volume
