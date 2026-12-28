import XXZ.PhaseFourDetGramCoefficients
import Mathlib.Algebra.Polynomial.BigOperators

/-! Step70_det §4.3. The column belonging to a selected root has
polynomial part −ξᵢ ∏ⱼ≠ᵢ(X−rⱼ). In the other input block only the
first q coefficients vary. -/
noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step70.Volume
variable {q b : ℕ}

def leave (r : Fin q → ℂ) (i : Fin q) : ℂ[X] := ∏ j ∈ univ.erase i, (X-C (r j))
def columnPoly (r ξ : Fin q → ℂ) (i : Fin q) := C (-ξ i)*leave r i
def differential (r ξ : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => (columnPoly r ξ j).coeff i.val

theorem leave_degree (r : Fin q → ℂ) (i : Fin q) : (leave r i).natDegree=q-1 := by
  rw [leave,natDegree_prod _ _ (fun j _ => (monic_X_sub_C (r j)).ne_zero)]
  simp

theorem column_degree (r ξ : Fin q → ℂ) (i : Fin q) : (columnPoly r ξ i).degree<q := by
  have h := i.isLt
  apply degree_le_natDegree.trans_lt
  refine WithBot.coe_lt_coe.mpr ((natDegree_C_mul_le _ _).trans_lt ?_)
  rw [leave_degree]
  exact (show q-1<q by omega)

theorem eval_diff (r ξ : Fin q → ℂ) :
    vandermonde r*differential r ξ =
      diagonal (fun i => -ξ i * ∏ j ∈ univ.erase i, (r i-r j)) := by
  ext i j
  rw [differential,eval_low _ _ (column_degree r ξ)]
  simp only [columnPoly,leave,eval_mul,eval_C,eval_prod,eval_sub,eval_X,diagonal_apply]
  by_cases h : i=j
  · subst j;simp
  rw [ite_eq_right h,prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩) (sub_self _),mul_zero]

theorem differential_det {r : Fin q → ℂ} (hr : Function.Injective r) (ξ : Fin q → ℂ) :
    ‖(differential r ξ).det‖=‖(vandermonde r).det‖*(∏ i, ‖ξ i‖) :=
  diag_root _ _ _ hr (eval_diff r ξ)

def interpolation (r t : Fin q → ℂ) := (vandermonde r)⁻¹ * diagonal t

theorem interpolate {r : Fin q → ℂ} (hr : Function.Injective r) (t : Fin q → ℂ) :
    vandermonde r*interpolation r t=diagonal t := by
  rw [interpolation,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hr)),Matrix.one_mul]

theorem interpolation_det {r t : Fin q → ℂ} (hr : Function.Injective r)
    (ht : ∀ i, t i ≠ 0) : (interpolation r t).det ≠ 0 := by
  have hh := congrArg Matrix.det (interpolate hr t)
  rw [det_mul,det_diagonal] at hh
  exact right_ne_zero_of_mul (hh.trans_ne (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)))

theorem det_pair {r : Fin q → ℂ} (hr : Function.Injective r) (ξ t : Fin q → ℂ) :
    ‖(differential r ξ).det‖*‖(interpolation r t).det‖=∏ i, ‖ξ i*t i‖ := by
  rw [differential_det hr,mul_comm ‖(vandermonde r).det‖,mul_assoc,
    diagonal_data _ _ _ (interpolate hr t),←prod_mul_distrib]
  simp only [norm_mul]

def source (b : ℕ) (F : ℂ[X]) (r ξ t : Fin q → ℂ) (L : Matrix (Fin q) (Fin q) ℂ) :=
  fromBlocks (multiply b q F*differential r ξ) 0 (fromRows L (0:Matrix (Fin b) (Fin q) ℂ))
    (fromRows (interpolation r t) (0:Matrix (Fin b) (Fin q) ℂ))

theorem input_formula (b : ℕ) (F : ℂ[X]) {r t : Fin q → ℂ} (hr : Function.Injective r)
    (ht : ∀ i, t i ≠ 0) (ξ : Fin q → ℂ) (L : Matrix (Fin q) (Fin q) ℂ) :
    columns (source b F r ξ t L) = columns (multiply b q F)*∏ i, ‖ξ i*t i‖ := by
  rw [source,input_any _ _ _ _ (interpolation_det hr ht),mul_assoc,det_pair hr]

def powers (q h : ℕ) (z : ℂ) : Fin q ⊕ Fin h → ℂ :=
  Sum.elim (fun i => z^i.val) (fun j => z^(q+j.val))

theorem eval_vector {P : ℂ[X]} (hd : P.degree < q) (x : Fin q → ℂ)
    (hp : ∀ i : Fin q, P.coeff i.val=x i) (z : ℂ) :
    ∑ i, x i * z^i.val=P.eval z := by
  rw [eval_eq_sum,←sum_fin (fun k c => c*z^k) (by simp) hd]
  simp only [hp]

theorem eval_multiply {F : ℂ[X]} (hd : F.natDegree ≤ b) (x : Fin q → ℂ) (z : ℂ) :
    ∑ i, (multiply b q F *ᵥ x) i * powers b q z i =
        F.eval z * ∑ j, x j * z^j.val := by
  have he (j : Fin q) :
      ∑ i, multiply b q F i j * powers b q z i=(F*X^j.val).eval z := by
    have hh := (natDegree_mul_le_of_le hd (natDegree_X_pow_le j.val (R:=ℂ))).trans_lt
      (Nat.add_lt_add_left j.isLt b)
    rw [eval_eq_sum_range' hh,sum_range_add,←Fin.sum_univ_eq_sum_range,
      ←Fin.sum_univ_eq_sum_range,Fintype.sum_sum_type]
    rfl
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_right_comm _ (x j),←Finset.sum_mul,he,eval_mul,eval_pow,eval_X]
  ring

theorem input_columns {F : ℂ[X]} (hd : F.natDegree ≤ b) (r ξ : Fin q → ℂ) (j : Fin q)
    (z : ℂ) : ∑ i, (multiply b q F*differential r ξ) i j * powers b q z i =
      F.eval z * (-ξ j * ∏ k ∈ univ.erase j, (z-r k)) := by
  have hh := eval_multiply hd (fun i => differential r ξ i j) z
  rw [eval_vector (column_degree r ξ j) (fun i => differential r ξ i j) (fun _ => rfl) z,columnPoly,leave,eval_mul,eval_C,
    eval_prod] at hh
  simp only [eval_sub,eval_X,eval_C] at hh
  exact hh

end XXZ.Step70.Volume
