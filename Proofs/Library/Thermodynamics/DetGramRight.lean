import XXZ.PhaseFourDetGramLeft

/-! Step70_det §4.1. Undo the two-row transformations, then use
Lagrange interpolation into the lowest coefficient positions. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step70.Volume
variable {q b p a d h : ℕ} {r : Fin q → ℂ}

def lagrange (r : Fin q → ℂ) :=
  differential r (fun _ => -1) * diagonal (fun i => (denominator r i)⁻¹)

theorem denominator_ne (hr : Function.Injective r) (i : Fin q) : denominator r i ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hj =>
    sub_ne_zero.mpr (hr.ne (Ne.symm (mem_erase.mp hj).1)))

theorem eval_lagrange (hr : Function.Injective r) :
    vandermonde r * lagrange r=1 := by
  rw [lagrange,←Matrix.mul_assoc,eval_diff,diagonal_mul_diagonal]
  simp [denominator,show ∀ i, (∏ j ∈ univ.erase i, (r i-r j)) ≠ 0 from denominator_ne hr]

theorem lagrange_apply (r : Fin q → ℂ) (i j : Fin q) :
    lagrange r i j=(leave r j).coeff i.val * (denominator r j)⁻¹ := by
  simp [lagrange,mul_diagonal,differential,columnPoly]

theorem coeff_product (r : Fin q → ℂ) (S : Finset (Fin q)) (k : ℕ) :
    ‖(∏ j ∈ S, (X-C (r j))).coeff k‖ ≤ ∏ j ∈ S, (1+‖r j‖) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty,Polynomial.coeff_one];split <;> simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sub_mul,coeff_sub,coeff_C_mul,add_mul,one_mul]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · cases k with
      | zero => rw [coeff_X_mul_zero,norm_zero];positivity
      | succ k => rw [coeff_X_mul];exact ih k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)

theorem leave_bound {K : ℝ} (hK : 1 ≤ K) (hr : ∀ i, 1+‖r i‖ ≤ K) (i : Fin q) (j : ℕ) :
    ‖(leave r i).coeff j‖ ≤ K^q := by
  apply (coeff_product r (univ.erase i) j).trans
  apply le_trans (b:=∏ _ ∈ univ.erase i, K)
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => hr k)
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ hK (Nat.sub_le _ _)

theorem lagrange_bound {K H : ℝ} (hK : 1 ≤ K) (hr : ∀ i, 1+‖r i‖ ≤ K)
    (hd : ∀ i, ‖(denominator r i)⁻¹‖ ≤ H) :
    Entry (lagrange r) (K^q * H) := by
  intro i j
  rw [lagrange_apply,norm_mul]
  exact mul_le_mul (leave_bound hK hr j i.val) (hd j) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans hK) _)

def unmix (e : OrderPairs p a d) (γ : Fin p → ℂ) :=
  let A := diagonal (fun i => (γ i)⁻¹)
  reindex e e (fromBlocks (fromBlocks A 0 A (-1:Matrix (Fin p) (Fin p) ℂ))
    0 0 (1:Matrix (Fin a) (Fin a) ℂ))

theorem mix_unmix (e : OrderPairs p a d) {γ : Fin p → ℂ} (hγ : ∀ i, γ i ≠ 0) :
    mix e γ * unmix e γ=1 := by
  have he : diagonal γ * diagonal (fun i => (γ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hγ]
  simp only [mix,unmix,reindex_apply,submatrix_mul_equiv,fromBlocks_multiply]
  simp [he]

theorem unmix_bound (e : OrderPairs p a d) {γ : Fin p → ℂ} {H : ℝ} (hH : 1 ≤ H)
    (hγ : ∀ i, ‖(γ i)⁻¹‖ ≤ H) : Entry (unmix e γ) H := by
  have hv : 0 ≤ H := zero_le_one.trans hH
  intro i j
  simp only [unmix,reindex_apply,submatrix_apply]
  rcases e.symm i with (i|i)|i <;> rcases e.symm j with (j|j)|j <;>
    simp [diagonal_apply,Matrix.one_apply,hv] <;> split <;>
    first | exact hγ _
          | simpa only [norm_one,norm_zero,norm_neg] using hH
          | simpa only [norm_one,norm_zero,norm_neg] using hv

def restore (e : OrderPairs p a d) (γ : Fin p → ℂ) (h : ℕ) (y c : Fin d → ℂ) :=
  fromRows (lagrange y * diagonal (fun i => -c i) * unmix e γ) (0:Matrix (Fin h) (Fin d) ℂ)

theorem target_restore (e : OrderPairs p a d) {γ : Fin p → ℂ} (hγ : ∀ i, γ i ≠ 0)
    (h : ℕ) {y c : Fin d → ℂ} (hy : Function.Injective y) (hc : ∀ i, c i ≠ 0) :
    target e γ h y c * restore e γ h y c=1 := by
  rw [target,restore,Matrix.mul_assoc,Matrix.mul_assoc,evaluate,fromCols_mul_fromRows,
    Matrix.mul_zero,add_zero,←Matrix.mul_assoc (vandermonde y),←Matrix.mul_assoc (vandermonde y),eval_lagrange hy,
    Matrix.one_mul,←Matrix.mul_assoc (normalize c),normalize,diagonal_cancel _ (by simpa using hc),
    Matrix.one_mul,mix_unmix e hγ]

theorem restore_bound (e : OrderPairs p a d) {γ : Fin p → ℂ} {K H : ℝ} (hK : 1 ≤ K)
    (hH : 1 ≤ H) (hγ : ∀ i, ‖(γ i)⁻¹‖ ≤ H) (h : ℕ)
    {y c : Fin d → ℂ} (hy : ∀ i, 1+‖y i‖ ≤ K) (hc : ∀ i, ‖c i‖ ≤ H)
    (hd : ∀ i, ‖(denominator y i)⁻¹‖ ≤ H) :
    Entry (restore e γ h y c) (d * ((K^d*H*H)*H)) := by
  have h1 : 0 ≤ H := by linarith
  have h2 : 0 ≤ K := by linarith
  have hl : Entry (lagrange y * diagonal (fun i => -c i)) (K^d*H*H) := by
    intro i j
    rw [mul_diagonal,norm_mul,norm_neg]
    exact mul_le_mul (lagrange_bound hK hy hd i j) (hc j) (norm_nonneg _) (by positivity)
  have he := hl.prod (unmix_bound e hH hγ)
  rw [Fintype.card_fin] at he
  intro i j
  rcases i with i|i
  · exact he i j
  rw [restore,fromRows_apply_inr,Matrix.zero_apply,norm_zero]
  positivity

namespace Window
variable {n : ℕ} (w : Window n q b p a)

def right : Matrix (Fin (n+n)) (Fin (2*q)) ℂ :=
  (restore w.pairs w.γ (2*b) w.yvals w.cvals).submatrix w.vi (Equiv.refl _)

theorem mul_right (hγ : ∀ i, w.γ i ≠ 0) (hy : Function.Injective w.yvals)
    (hc : ∀ i, w.cvals i ≠ 0) : w.targetMatrix*w.right=1 := by
  rw [right,targetMatrix,submatrix_mul_equiv,target_restore w.pairs hγ _ hy hc]
  simp

theorem right_bound {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H) (hγ : ∀ i, ‖(w.γ i)⁻¹‖ ≤ H)
    (hy : ∀ i, 1+‖w.yvals i‖ ≤ K) (hc : ∀ i, ‖w.cvals i‖ ≤ H)
    (hd : ∀ i, ‖(denominator w.yvals i)⁻¹‖ ≤ H) :
    Entry w.right ((↑(2*q):ℝ) * ((K^(2*q)*H*H)*H)) :=
  fun i j => restore_bound w.pairs hK hH hγ (2*b) hy hc hd (w.vi i) j

end Window
end XXZ.Step70.Volume
