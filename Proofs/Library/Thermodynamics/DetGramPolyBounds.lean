import XXZ.PhaseFourDetGramBounds
import XXZ.PhaseFourDetGramCoefficients

/-! Step70_det (13). The required lower bound for polynomial multiples
is left as a norm inequality here and will be supplied by the Mahler
measure bound. The matrix part uses no estimate on a minor. -/
noncomputable section
open Real Polynomial Finset Matrix
namespace XXZ.Step70.Volume
variable {h d : ℕ} {F : ℂ[X]}

def coeffPolynomial (v : Fin h → ℂ) := ∑ i, C (v i)*X^i.val
def euclid (P : ℂ[X]) := Real.sqrt (∑ j ∈ P.support, ‖P.coeff j‖^2)

theorem poly_coeff (v : Fin h → ℂ) (j : ℕ) :
    (coeffPolynomial v).coeff j = if hj : j<h then v ⟨j,hj⟩ else 0 := by
  rw [coeffPolynomial,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  split
  next hj =>
    rw [sum_eq_single_of_mem ⟨j,hj⟩ (mem_univ _)]
    · simp
    intro i _ hi
    simp [show j ≠ i.val from fun e => hi (Fin.ext e.symm)]
  next hj =>
    exact sum_eq_zero (fun i _ => by simp [show j ≠ i.val by omega])

theorem poly_degree (v : Fin h → ℂ) : (coeffPolynomial v).degree<h := by
  rw [degree_lt_iff_coeff_zero]
  exact fun i hi => by rw [poly_coeff,dite_eq_right hi.not_gt]

theorem poly_monic {v : Fin h → ℂ} {j : Fin h} (hv : topUnit j v) : (coeffPolynomial v).Monic := by
  have he : (coeffPolynomial v).coeff j.val=1 := by rw [poly_coeff,dite_eq_left j.isLt,hv.1]
  have hd : (coeffPolynomial v).natDegree=j.val := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (he.trans_ne one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [poly_coeff]
    split
    · exact hv.2 _ hi
    rfl
  rw [Monic,leadingCoeff,hd,he]

theorem norm_range {P : ℂ[X]} (hp : P.degree<h) :
    euclid P = Real.sqrt (∑ i ∈ range h, ‖P.coeff i‖^2) := by
  unfold euclid
  apply congrArg Real.sqrt
  change P.sum (fun _ a => ‖a‖^2) = _
  rw [←sum_fin (fun _ a => ‖a‖^2) (by simp) hp]
  exact Fin.sum_univ_eq_sum_range (fun i => ‖P.coeff i‖^2) h

theorem euclid_shift (P : ℂ[X]) (j : ℕ) : euclid (P*X^j)=euclid P := by
  have he (Q : ℂ[X]) : euclid (Q*X)=euclid Q := by
    have hQ : Q.degree < ↑(Q.natDegree+1) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    have hX : (Q*X).degree < ↑(Q.natDegree+1+1) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((natDegree_mul_le_of_le le_rfl natDegree_X_le).trans_lt (Nat.lt_succ_self _)))
    rw [norm_range hX,norm_range hQ,sum_range_succ']
    simp only [coeff_mul_X,coeff_mul_X_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,←mul_assoc,he,ih]

theorem euclid_rows {P : ℂ[X]} (hp : P.degree<↑(d+h)) :
    size (Sum.elim (fun i : Fin d => P.coeff i.val) (fun j : Fin h => P.coeff (d+j.val))) =
      euclid P := by
  rw [norm_range hp,sum_range_add,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,
    size,Fintype.sum_sum_type]
  rfl

theorem size_product (hd : F.natDegree ≤ d) (v : Fin h → ℂ) :
    size (multiply d h F *ᵥ v) = euclid (F*coeffPolynomial v) := by
  have hp : (F*coeffPolynomial v).degree<↑(d+h) := by
    rw [degree_mul,Nat.cast_add]
    exact (add_le_add (degree_le_of_natDegree_le hd) le_rfl).trans_lt
      (WithBot.add_lt_add_left WithBot.coe_ne_bot (poly_degree v))
  rw [←euclid_rows hp]
  apply congrArg size
  have he (k : ℕ) : (F*coeffPolynomial v).coeff k =
      ∑ j, (F*X^j.val).coeff k * v j := by
    rw [coeffPolynomial,Finset.mul_sum,finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,coeff_C_mul,mul_comm]
  funext i
  rcases i with i|i <;> exact (he _).symm

theorem size_column (hd : F.natDegree ≤ d) (j : Fin h) :
    size (fun i => multiply d h F i j) = euclid F := by
  have hp : (F*X^j.val).degree<↑(d+h) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr ((natDegree_mul_le_of_le hd (natDegree_X_pow_le _)).trans_lt
      (Nat.add_lt_add_left j.isLt _)))
  rw [←euclid_shift F j.val,←euclid_rows hp]
  apply congrArg size
  funext i
  rcases i with i|i <;> rfl

theorem multiply_estimates {p b : ℝ} (hd : F.natDegree ≤ d) (h : ℕ) (hp : 0 < p)
    (hl : ∀ P : ℂ[X], P.Monic → p ≤ euclid (F*P))
    (hu : euclid F ≤ b) :
    p^h ≤ columns (multiply d h F) ∧ columns (multiply d h F) ≤ b^h := by
  refine estimates _ hp (fun j v hv => ?_) (fun j => ?_)
  · rw [size_product hd]
    exact hl _ (poly_monic hv)
  rw [size_column hd]
  exact hu

end XXZ.Step70.Volume
