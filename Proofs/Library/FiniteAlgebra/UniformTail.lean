import XXZ.PhaseThreeTail
import XXZ.PhaseThreeWeight

/-! The same majorant as in PhaseThreeTail applies to hopping tK.
Multiplication by t on each off-diagonal entry preserves symmetry
and can only decrease absolute values. -/

noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Fixed.Uniform
open Step33 Step34 Step37

variable {n : ℕ} {t : ℝ}

def bonds (t : ℝ) (J : Finset (Fin (2*n-1))) : Mat n :=
  Matrix.of fun i j => if i = j then physicalBonds J i j else t * physicalBonds J i j

theorem bonds_symm (t : ℝ) (J : Finset (Fin (2*n-1))) : (bonds t J).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [bonds,Matrix.of_apply,Matrix.IsSymm.ext_iff.mp (physical_symm J) i j,
    show (i=j) = (j=i) from propext eq_comm]

theorem bonds_le (ht : |t| ≤ 1) (J : Finset (Fin (2*n-1))) (i j : Word n) :
    |bonds t J i j| ≤ positiveBonds J i j := by
  apply le_trans _ (abs_physical_le J i j)
  simp only [bonds,Matrix.of_apply]
  split
  · exact le_rfl
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

theorem bonds_sum (n : ℕ) (ht : t ≠ 0) :
    bonds t (odds n) + bonds t (evens n) = chain n t (1/(2*t)) := by
  ext i j
  have h := congrArg (fun A : Mat n => A i j) (physical_sum n)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h
  simp only [bonds,Matrix.add_apply,Matrix.of_apply,chain,Matrix.smul_apply,smul_eq_mul]
  by_cases he : i = j
  · subst j
    simp only [hopping_eq_hopQ,wal_hopQ_diag,Rat.cast_zero,zero_add,ite_true] at h ⊢
    rw [h]
    field_simp
  simp only [ite_eq_right he,W,diagonal_apply_ne _ he,mul_zero,add_zero] at h ⊢
  rw [← mul_add,h]

theorem chain_scaled (n : ℕ) (t : ℝ) :
    chain n (scale n*t) (1/(2*t)) = scale n • chain n t (1/(2*t)) := by
  rw [chain,chain,smul_smul]

theorem compressed_exp (ht : |t| ≤ 1) (nz : t ≠ 0) {r : ℝ} (hr : |r| = β) :
    trace (exp (r • compressed n t (1/(2*t)))) ≤
      ∑ s : Kept n, (97/48:ℝ)^domainWallCount s.val := by
  let e : Kept n ↪ Word n := Function.Embedding.subtype _
  let A (J : Finset (Fin (2*n-1))) := r • (bonds t J).submatrix e e
  let P (J : Finset (Fin (2*n-1))) := β • positiveBonds J
  have ha (J) : (A J).IsSymm := ((bonds_symm t J).submatrix e).smul r
  have hp (J) (s u) : 0 ≤ P J s u :=
    mul_nonneg beta_pos.le (positive_nonneg J s u)
  have hb (J) (s u) : |A J s u| ≤ P J (e s) (e u) := by
    change |r * bonds t J (e s) (e u)| ≤ β * positiveBonds J (e s) (e u)
    rw [abs_mul,hr]
    exact mul_le_mul_of_nonneg_left (bonds_le ht _ _ _) beta_pos.le
  have he : r • compressed n t (1/(2*t)) = A (odds n) + A (evens n) := by
    rw [compressed,← bonds_sum n nz]
    ext i j
    simp only [A,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.add_apply,smul_add]
    rfl
  rw [he]
  apply (exp_trace_majorant e (ha _) (ha _) (hb _) (hb _) (hp _) (hp _)).trans_eq
  exact sum_congr rfl fun i _ => parity_diag (e i)

private theorem end_factor (s : Kept n) :
    (97/48:ℝ)^domainWallCount s.val ≤
    Real.exp (β*(6*η*n+4)) * (97/48:ℝ)^middleWallCount s := by
  let k := domainWallCount s.val - middleWallCount s
  have hk : (k:ℝ) ≤ 6*η*n+4 := by
    have ha := domainWallCount_le_middle s
    unfold k
    by_cases hb : middleWallCount s ≤ domainWallCount s.val
    · rw [Nat.cast_sub hb]
      unfold η at ha ⊢
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hb)]
      unfold η
      positivity
  have he : (97/48:ℝ)^k ≤ Real.exp (β*(6*η*n+4)) := by
    calc
      _ ≤ (Real.exp β)^k := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [β,Real.exp_log (by norm_num)]; norm_num
      _ = Real.exp (β*k) := by rw [mul_comm,Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk beta_pos.le)
  have hw : domainWallCount s.val ≤ k + middleWallCount s := by unfold k; omega
  calc
    _ ≤ (97/48:ℝ)^(k+middleWallCount s) := pow_le_pow_right₀ (by norm_num) hw
    _ ≤ _ := by rw [pow_add]; gcongr

theorem count (hn : 0 < n) (ht : |t| ≤ 1) (nz : t ≠ 0) :
    (Fintype.card {i // 1 < |levels n (scale n*t) (1/(2*t)) i|} : ℝ) ≤
      2 * Real.exp (-β * v n) * ∑ s : Kept n, (97/48:ℝ)^middleWallCount s := by
  let c := β * (0.498 * n)
  have hc : 0 < c := mul_pos beta_pos (by positivity)
  have eq1 : c • compressed n (scale n*t) (1/(2*t)) = β • compressed n t (1/(2*t)) := by
    have hs : c * scale n = β := by
      unfold c scale
      have hn0 : (0:ℝ) < n := by positivity
      field_simp
    ext i j
    simp only [compressed,chain_scaled,Matrix.smul_apply,Matrix.submatrix_apply,smul_smul,hs]
  have eq2 : (-c) • compressed n (scale n*t) (1/(2*t)) = (-β) • compressed n t (1/(2*t)) := by
    rw [neg_smul,eq1,neg_smul]
  apply (two_tail_le (compressed_hermitian n (scale n*t) (1/(2*t))) c hc.le).trans
  rw [eq1,eq2]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (compressed_exp (n:=n) ht nz (abs_of_pos beta_pos))
    (compressed_exp (n:=n) ht nz (show |-β| = β by rw [abs_neg,abs_of_pos beta_pos])))
    (Real.exp_pos _).le)
  rw [← two_mul]
  have h := sum_le_sum (s:=univ) (fun s _ => end_factor (n:=n) s)
  rw [← Finset.mul_sum] at h
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num))
    (Real.exp_pos _).le)
  have he : -β * v n = -c + β * (6*η*n+4) := by unfold c v; ring
  rw [he,Real.exp_add]
  exact le_of_eq (by ring)

end XXZ.Step61.Fixed.Uniform
