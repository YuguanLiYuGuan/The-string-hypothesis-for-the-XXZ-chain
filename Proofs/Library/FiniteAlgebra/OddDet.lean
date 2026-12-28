import XXZ.PhaseThreeOddChange
/-! Equations (2) to (4) in step65_factor.md on one joint eigenline.
The column index in both B and J refers to the same variation.
The input specifies precisely the odd coefficients of (2) used here. -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Odd
variable {L : ℕ}

def Variation (α ν : ℂ) (V R U : Series) (B J : Mat L) : Prop :=
  ∀ j i : Fin L, let h := R * col B j (C ν * U + C α)
    coeff (2*i.val+1) ((2:Series) * (X * (C ν * col J j (X^2 * V)))) =
      coeff (2*i.val+1) (h - rescale (-1) h)

theorem coeff_odd (R U : Series) (B : Mat L) (i j : Fin L) :
    coeff (2*i.val+1) (R * col B j U) = (G L R U * B) i j := by
  rw [col,mul_sum,map_sum,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,coeff_C_mul,mul_comm]
  rfl

theorem coeff_even (ν : ℂ) (V : Series) (J : Mat L) (i j : Fin L) :
    coeff (2*i.val) (C ν * col J j (X^2 * V)) = (F L ν V * J) i j := by
  rw [coeff_C_mul,col,map_sum,mul_sum,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul,F]
  ring

theorem Variation.matrix {α ν : ℂ} {V R U : Series} {B J : Mat L}
    (h : Variation α ν V R U B J) :
    G L R U * (A L α ν * B) = F L ν V * J := by
  ext i j
  have e := h j i
  dsimp only at e
  rw [two_mul (X * (C ν * col J j (X^2 * V))),map_add,coeff_succ_X_mul,coeff_even,shift_col,map_sub,coeff_rescale,
      coeff_odd, pow_add,pow_mul,show (-1:ℂ)^2 = 1 by norm_num,one_pow,one_mul,pow_one,
      neg_one_mul,sub_neg_eq_add] at e
  exact mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    ((two_mul _).trans (e.symm.trans (two_mul _).symm))

theorem Variation.det {α ν : ℂ} {V R U : Series} {B J : Mat L}
    (h : Variation α ν V R U B J) (hn : ν ≠ 0) (hv : constantCoeff V = ν) :
    (G L R U).det * B.det = ν^L * J.det := by
  have e := congrArg Matrix.det h.matrix
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,det_A,det_F _ _ _ hv] at e
  apply mul_right_cancel₀ (show (∏ i : Fin L, ν^i.val) ≠ 0 from
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hn)
  calc
    _ = (G L R U).det * ((∏ i : Fin L, ν^i.val) * B.det) := by ring
    _ = _ := e.trans (by ring)

end XXZ.Step65.Odd
