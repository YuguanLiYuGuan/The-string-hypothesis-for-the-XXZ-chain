import XXZ.PhaseThreeOddTransfer

/-! The polynomial matrix in step65_factor §1. These assertions
concern actual transfer coefficients on the entire half-filled sector. -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Series
open Step33 Step37
variable {n : ℕ}

theorem subst_zero (p : Polynomial R) : constantCoeff (subst p) = p.coeff 0 := by
  unfold subst
  rw [map_sum,sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [t,zero_pow hi]
  · simp

theorem row_zero (hn : 1 ≤ n) (a b : Word n) :
    constantCoeff (row a b) = (1 : Matrix (Word n) (Word n) R) a b := by
  rw [row,map_mul,subst_zero]
  have h : constantCoeff normFactor = half := by simp [normFactor,t,D]
  rw [h]
  change half * transferCoeff n 0 a b = _
  rw [transferCoeff_zero n hn,Matrix.smul_apply,smul_eq_mul,←mul_assoc,mul_comm half,half_eq,one_mul]

theorem v_zero : constantCoeff v = 1 := by
  simp [v,D]

theorem G_entry (i j : Fin (2*n)) (a b : Word n) :
    G n i j a b =
      if j.val ≤ 2*i.val+1 then
        coeff (2*i.val+1-j.val) (row a b * v^j.val) else 0 := by
  rw [G,mul_pow,mul_left_comm,coeff_X_pow_mul']

theorem degree (n : ℕ) (i j : Fin (2*n)) (a b : Word n) :
    (G n i j a b).natDegree ≤ 2*i.val+1-j.val := by
  rw [G_entry]
  split
  · exact ((row_bound a b).mul (v_bound.pow _)) _
  · simp

theorem above (n : ℕ) (i j : Fin (2*n)) (h : 2*i.val+1 < j.val) :
    G n i j = 0 := by
  funext a b
  rw [G_entry,ite_eq_right (not_le.mpr h)]
  rfl

theorem edge (n : ℕ) (i j : Fin (2*n)) (h : 2*i.val+1 = j.val) :
    G n i j = (1 : Matrix (Word n) (Word n) R) := by
  funext a b
  rw [G_entry,h,ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    map_mul,row_zero (by omega),map_pow,v_zero,one_pow,mul_one]

end XXZ.Step65.Series
