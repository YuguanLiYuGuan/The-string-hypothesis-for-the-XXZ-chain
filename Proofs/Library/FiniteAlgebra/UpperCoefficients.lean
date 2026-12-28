import XXZ.Step37Transfer

/-! The bound on the coefficient matrices in step14_degree.md.
A term of degree j in t has degree at most j in x = 2Δ. The gate
matrices initially have no x dependence. Substitution of κ for c²
preserves this bound. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step37
open Step33
namespace Upper

def Bounded (p : ℚ[X][X]) : Prop := ∀ j, (p.coeff j).natDegree ≤ j

theorem Bounded.mul {p q : ℚ[X][X]} (hp : Bounded p) (hq : Bounded q) :
    Bounded (p*q) := by
  intro j
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro u hu
  refine (natDegree_mul_le ..).trans ?_
  exact (Nat.add_le_add (hp u.1) (hq u.2)).trans (mem_antidiagonal.mp hu).le

theorem kappa_pow (r : ℕ) : Bounded (kappa ^ r) := by
  induction r with
  | zero =>
    intro j
    rw [pow_zero,coeff_one]
    split <;> simp
  | succ r ih =>
    rw [pow_succ]
    apply ih.mul
    intro j
    rw [kappa,coeff_add,coeff_sub,coeff_one,coeff_C_mul_X,coeff_X_pow]
    split_ifs <;> simp_all

theorem const_coeff (n : ℕ) (s t : Word n) (k : ℕ) :
    Bounded ((transferUniv n s t).coeff k) := by
  let T : Matrix (Word n) (Word n) ℚ[X][X] :=
    transfer (L := 2*n) (M := n) 1 (C X) X
  have h : transferUniv n =
      T.map (mapRingHom (mapRingHom (C : ℚ →+* ℚ[X]))) := by
    unfold T transferUniv
    simpa only [coe_mapRingHom,map_one,map_C,map_X] using!
      (transfer_map (R := ℚ[X][X]) (S := ℚ[X][X][X]) (L := 2*n) (M := n) (mapRingHom (mapRingHom (C : ℚ →+* ℚ[X])))
        1 (C X) X).symm
  intro j
  rw [h,Matrix.map_apply]
  simp [coe_mapRingHom,coeff_map]

end Upper

/-- A single transfer coefficient contributes degree at most its index. -/
theorem transferCoeff_natDegree_le (n j : ℕ) (s t : Word n) :
    (transferCoeff n j s t).natDegree ≤ j := by
  rw [transferCoeff, Matrix.map_apply, transferPoly, Matrix.map_apply, eval_eq_sum_range,
    finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro r _
  rw [coeff_contract (by decide : 2 ≠ (0:ℕ))]
  exact (Upper.const_coeff n s t _).mul (Upper.kappa_pow r) j

end XXZ.Step37
