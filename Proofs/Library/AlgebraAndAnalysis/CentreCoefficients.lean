import XXZ.Paper93BCentreConfluent
import XXZ.PhaseFourDetIsotropic

/-!
# Coefficient Jacobian in Lemma 7.3

Take the first k columns in the coefficients of P and the last k in
the coefficients of S. After the output change, the lower right block
vanishes. The determinant can thus be read off without computing the
upper left block.
-/

noncomputable section
open Finset Polynomial Matrix Lagrange
open XXZ.Step70.Volume
namespace XXZ.Paper93B.Centre

variable {k : ℕ} {x : Fin k → ℂ} {P S : ℂ[X]}

/-- First variation in the centre equation. -/
def change (P S U V : ℂ[X]) : ℂ[X] :=
  2 * P * U + X * (derivative U * S + derivative P * V - U * derivative S - P * derivative V)

theorem centre_expand (P S U V : ℂ[X]) (t : ℂ) :
    centre (P + Polynomial.C t * U) (S + Polynomial.C t * V) =
      centre P S + Polynomial.C t * change P S U V + Polynomial.C (t^2) * centre U V := by
  simp only [centre, change, derivative_add, derivative_mul, derivative_C,
    zero_mul, zero_add, map_pow]
  ring

theorem change_coeff (P S U V : ℂ[X]) (n : ℕ) :
    HasDerivAt (fun t : ℂ => (centre (P + Polynomial.C t * U)
      (S + Polynomial.C t * V)).coeff n) ((change P S U V).coeff n) 0 := by
  have h := hasDerivAt_id' (0:ℂ)
  have a := ((h.mul_const ((change P S U V).coeff n)).const_add ((centre P S).coeff n)).add
    ((h.pow 2).mul_const ((centre U V).coeff n))
  simpa only [centre_expand, coeff_add, coeff_C_mul, one_mul, zero_pow (by decide : 1 ≠ 0),
    Nat.reduceSub, mul_zero, zero_mul, add_zero] using! a

def varyP (k : ℕ) : Blocks k → ℂ[X] := Sum.elim (fun j => X^j.val) (fun _ => 0)
def varyS (k : ℕ) : Blocks k → ℂ[X] := Sum.elim (fun _ => 0) (fun j => X^j.val)

def columnsF (P S : ℂ[X]) (k : ℕ) (j : Blocks k) :=
  change P S (varyP k j) (varyS k j)

def coefficientJacobian (P S : ℂ[X]) (k : ℕ) : Matrix (Blocks k) (Blocks k) ℂ :=
  variations (columnsF P S k) k

/-- Every entry is the derivative of the indicated output coefficient
    along one of the 2k coefficient directions. -/
theorem coefficientJacobian_entry (P S : ℂ[X]) (i j : Blocks k) :
    coefficientJacobian P S k i j =
      deriv (fun t : ℂ => (centre (P + Polynomial.C t * varyP k j)
        (S + Polynomial.C t * varyS k j)).coeff (degrees k i).val) 0 :=
  (change_coeff P S (varyP k j) (varyS k j) (degrees k i).val).deriv.symm

private theorem change_degree (hp : P.natDegree ≤ k) (hs : S.natDegree ≤ k)
    {U V : ℂ[X]} (hu : U.natDegree < k) (hv : V.natDegree < k) :
    (change P S U V).natDegree < 2*k := by
  have e (A : ℂ[X]) : (X * derivative A).natDegree ≤ A.natDegree := by
    by_cases h : derivative A = 0
    · simp [h]
    rw [natDegree_X_mul h]
    have ho : A.natDegree ≠ 0 := fun he => h (Polynomial.derivative_eq_zero.mpr he)
    have ha := natDegree_derivative_le A
    omega
  have h : change P S U V = 2 * P * U +
      ((X * derivative U) * S + (X * derivative P) * V -
       U * (X * derivative S) - P * (X * derivative V)) := by unfold change; ring
  have hprod {A B : ℂ[X]} (ha : A.natDegree + B.natDegree < 2*k) :
      (A * B).natDegree < 2*k := natDegree_mul_le.trans_lt ha
  have e₁ := e P
  have e₂ := e S
  have e₃ := e U
  have e₄ := e V
  rw [h]
  refine (natDegree_add_le ..).trans_lt (max_lt (hprod ?_)
    ((natDegree_sub_le ..).trans_lt (max_lt
      ((natDegree_sub_le ..).trans_lt (max_lt
        ((natDegree_add_le ..).trans_lt (max_lt (hprod (by omega)) (hprod (by omega))))
          (hprod (by omega)))) (hprod (by omega)))))
  have ht := natDegree_mul_le (p := (2:ℂ[X])) (q := P)
  rw [natDegree_ofNat] at ht
  omega

private theorem column_degree_lt (hp : P.natDegree ≤ k) (hs : S.natDegree ≤ k)
    (j : Blocks k) : (columnsF P S k j).natDegree < 2*k := by
  apply change_degree hp hs
  · rcases j with j|j
    · simpa only [varyP, Sum.elim_inl, natDegree_X_pow] using j.isLt
    · simpa only [varyP, Sum.elim_inr, natDegree_zero] using (Nat.zero_lt_of_lt j.isLt)
  · rcases j with j|j
    · simpa only [varyS, Sum.elim_inl, natDegree_zero] using (Nat.zero_lt_of_lt j.isLt)
    · simpa only [varyS, Sum.elim_inr, natDegree_X_pow] using j.isLt

theorem centre_eval_root (x : Fin k → ℂ) (S : ℂ[X]) (i : Fin k) :
    (centre (nodal univ x) S).eval (x i) =
      x i * (derivative (nodal univ x)).eval (x i) * S.eval (x i) := by
  simp [centre, eval_nodal_at_node (v := x) (mem_univ i), mul_assoc]

private theorem change_V (P S V : ℂ[X]) :
    change P S 0 V = X * (derivative P * V - P * derivative V) := by
  simp [change]

private theorem change_V_zero {r : ℂ} (hr : P.eval r = 0)
    (hf : (centre P S).eval r ≠ 0) (V : ℂ[X]) :
    deriv (fun t => (change P S 0 V).eval t / (centre P S).eval t) r = 0 := by
  rw [(((change P S 0 V).hasDerivAt r).fun_div ((centre P S).hasDerivAt r) hf).deriv,
    change_V]
  simp only [centre, pow_two, derivative_add, derivative_sub, derivative_mul, derivative_X,
    eval_mul, eval_add, eval_sub, eval_X, eval_one, hr]
  apply div_eq_zero_iff.mpr
  left
  ring

/-- Minus the quotient derivative rows belonging to the P coefficients. -/
def quotientP (x : Fin k → ℂ) (S : ℂ[X]) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => -deriv (fun t =>
    (change (nodal univ x) S (X^j.val) 0).eval t / (centre (nodal univ x) S).eval t) (x i)

/-- The same rows on root variations. -/
def rootBlock (x : Fin k → ℂ) (S : ℂ[X]) := quotientP x S * differential x 1

def valueP (x : Fin k → ℂ) (S : ℂ[X]) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => (change (nodal univ x) S (X^j.val) 0).eval (x i)

def valueS (x : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  diagonal (fun i => x i * (derivative (nodal univ x)).eval (x i)) * vandermonde x

theorem coefficient_blocks (hs : S.natDegree ≤ k)
    (hf : ∀ i, (centre (nodal univ x) S).eval (x i) ≠ 0) :
    outputChange x (centre (nodal univ x) S) * coefficientJacobian (nodal univ x) S k =
      fromBlocks (valueP x S) (valueS x) (-quotientP x S) 0 := by
  have hp : (nodal univ x).natDegree ≤ k := by simp [natDegree_nodal]
  rw [coefficientJacobian, outputChange_mul _ _ hf _ (column_degree_lt hp hs)]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · simp [columnsF, varyP, varyS, change_V, valueS, diagonal_mul, vandermonde_apply,
      eval_nodal_at_node (v := x) (mem_univ i), mul_assoc]
  · simp [columnsF, varyP, varyS, quotientP]
  · exact change_V_zero (eval_nodal_at_node (mem_univ i)) (hf i) (X^j.val)

private theorem determinant_blocks (A B H : Matrix (Fin k) (Fin k) ℂ) :
    (fromBlocks A B (-H) 0).det = B.det * H.det := by
  let U : Matrix (Blocks k) (Blocks k) ℂ := fromBlocks 1 (-1) 0 1
  let V : Matrix (Blocks k) (Blocks k) ℂ := fromBlocks 1 0 1 1
  have hu : U.det = 1 := by simp [U]
  have hv : V.det = 1 := by simp [V]
  have he : fromBlocks A B (-H) 0 * (U * V * U) = fromBlocks B (-A) 0 H := by
    simp [U, V, fromBlocks_multiply]
  have h := congrArg Matrix.det he
  simpa only [det_mul, hu, hv, mul_one, det_fromBlocks_zero₂₁] using h

open XXZ.Step65.Det.Isotropic (res res_prod)

private theorem resultant_nodal (x : Fin k → ℂ) (S : ℂ[X]) :
    res (nodal univ x) S = ∏ i, S.eval (x i) := by
  have he : (nodal univ x).roots = univ.val.map x := by
    rw [nodal_eq, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (univ.val.map x)
  rw [res_prod nodal_monic, he, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

private theorem product_derivative (x : Fin k → ℂ) :
    (∏ i, ‖(derivative (nodal univ x)).eval (x i)‖) = ‖(vandermonde x).det‖^2 := by
  rw [XXZ.Step70.Volume.det_square]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal, Complex.norm_prod]
  have h : univ.erase i = univ.filter (fun j => i ≠ j) := by ext; simp [ne_comm]
  rw [h, prod_filter]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

private theorem product_value (x : Fin k → ℂ) :
    (∏ i, ‖x i * (derivative (nodal univ x)).eval (x i)‖) =
      ‖(nodal univ x).eval 0‖ * ‖(vandermonde x).det‖^2 := by
  simp only [norm_mul, prod_mul_distrib, product_derivative, eval_nodal, zero_sub,
    Complex.norm_prod, norm_neg]

private theorem product_centre (x : Fin k → ℂ) (S : ℂ[X]) :
    (∏ i, ‖(centre (nodal univ x) S).eval (x i)‖) =
      ‖(nodal univ x).eval 0‖ * ‖(vandermonde x).det‖^2 * ‖res (nodal univ x) S‖ := by
  rw [resultant_nodal, Complex.norm_prod, ← product_value, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [centre_eval_root, norm_mul]

/-- Exact determinant relation in root coordinates. The root block
    is defined by the coefficient variation, not by a determinant condition. -/
theorem coefficient_resultant (hx : Function.Injective x) (hs : S.natDegree ≤ k)
    (hf : ∀ i, (centre (nodal univ x) S).eval (x i) ≠ 0) :
    ‖(coefficientJacobian (nodal univ x) S k).det‖ =
      ‖res (nodal univ x) S‖ * ‖(nodal univ x).eval 0‖^2 * ‖(rootBlock x S).det‖ := by
  have h := congrArg Matrix.det (coefficient_blocks hs hf)
  rw [det_mul, determinant_blocks] at h
  have hn := congrArg norm h
  have hv : ‖(vandermonde x).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have hc : (∏ i, ‖(centre (nodal univ x) S).eval (x i)‖) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hf i)
  rw [norm_mul, norm_outputChange, div_mul_eq_mul_div, norm_mul, valueS, det_mul,
    norm_mul, det_diagonal, Complex.norm_prod, product_value, div_eq_iff hc,
    product_centre] at hn
  rw [rootBlock, det_mul, norm_mul, differential_det hx]
  simp only [Pi.one_apply, norm_one, prod_const_one, mul_one]
  apply mul_left_cancel₀ (pow_ne_zero 4 hv)
  rw [hn]
  ring

end XXZ.Paper93B.Centre
end
