import XXZ.PhaseThreePrimitiveTests
import XXZ.PhaseThreeFreeTest
import XXZ.PhaseThreeBounds

/-! Matrix integrality in cusp24 and step 26, §3. Use the coefficient
matrices of the actual two sweeps. After the substitution x = q + q⁻¹,
one power q^(2L) suffices to clear every coefficient in the t-polynomial.
The degree in t follows from the crossing expansion of step 14. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 Step37.Reduce Step60.Free

variable {n : ℕ}

theorem transfer_degree (s t : Word n) :
    (transferPoly n s t).natDegree ≤ 2*(2*n) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply eq_of_infinite_eval_eq
  apply (fc_infinite_x.image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨_,⟨η,hη,rfl⟩,rfl⟩
  obtain ⟨B,_,he⟩ := exists_inversion (2*n) n (Set.mem_Ioi.mp hη)
  have hm : Matches n η B := he
  have hd := forward_degree (2*n) (2 * Complex.cosh η) B s t
  rw [hm.poly_eq (Set.mem_Ioi.mp hη)] at hd
  have hz := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)
  simp only [sitePoly, Matrix.map_apply, coeff_map, coe_eval₂RingHom] at hz
  simp only [Set.mem_ofPred_eq, Polynomial.map_zero, eval_zero, eval_map,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cosh]
  exact hz

abbrev Sq (n : ℕ) (R : Type) := Matrix (Word n) (Word n) R

def numeric (q : ℚ) : ℤ[X] →+* ℚ :=
  (Polynomial.evalRingHom q).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

def op (n j : ℕ) (q : ℚ) : Sq n ℚ :=
  (transferCoeff n j).map (Polynomial.evalRingHom (q+q⁻¹))

def integralOp (n j : ℕ) : Sq n ℤ[X] :=
  (transferOver n ℤ).map fun P => Comparison.lift (2*(2*n)) (P.coeff j)

theorem integralOp_map {q : ℚ} (hq : q ≠ 0) {j : ℕ} (hj : j ≤ 2*(2*n)) :
    (integralOp n j).map (numeric q) = q^(2*(2*n)) • op n j q := by
  apply Matrix.ext
  intro s t
  have h := congrArg (fun P : ℚ[X][X] => P.coeff j)
    (transferOver_map (Int.castRingHom ℚ) s t)
  simp only [coeff_map, coe_mapRingHom] at h
  change ((transferOver n ℤ s t).coeff j).map (Int.castRingHom ℚ) = transferCoeff n j s t at h
  change ((Comparison.lift (2*(2*n)) _).map (Int.castRingHom ℚ)).eval q = _
  rw [map_lift, h, eval_lift ((transferCoeff_natDegree_le n j s t).trans hj) hq]
  rfl

theorem op_sum (n : ℕ) (q z : ℚ) :
    (∑ j ∈ range (2*(2*n)+1), z^j • op n j q) =
      (transferPoly n).map (tr_ev (q+q⁻¹) z) := by
  apply Matrix.ext
  intro s t
  rw [Matrix.map_apply, tr_ev_apply,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (transfer_degree s t)), Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.smul_apply, smul_eq_mul, op, Matrix.map_apply, transferCoeff,
    coe_evalRingHom, coe_eval₂RingHom, mul_comm]
  rfl

theorem op_sum_endpoint (n : ℕ) {q : ℚ} (hq : q ≠ 0) :
    (∑ j ∈ range (2*(2*n)+1), (q⁻¹)^j • op n j q) =
      (2 * (q⁻¹)^(2*n)) • (1 : Sq n ℚ) := by
  have hx : (0 : ℚ)^2 = 1 - (q+q⁻¹)*q⁻¹ + (q⁻¹)^2 := by field_simp; ring
  rw [op_sum, tr_transferPoly_ev _ _ _ hx]
  apply Matrix.map_injective (algebraMap ℚ ℂ).injective
  dsimp only
  rw [transfer_map, map_one, map_zero, transfer_no_flip]
  ext i j
  by_cases h : i = j <;> simp [h]

end XXZ.Step61.Fixed.Comparison
