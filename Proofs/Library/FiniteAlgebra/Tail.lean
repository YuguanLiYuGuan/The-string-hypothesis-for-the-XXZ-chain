import XXZ.PhaseThreeTraceExp
import XXZ.PhaseThreeOdd
import XXZ.PhaseThreeLocalNorm
import XXZ.PhaseThreeWeightWalls

/-! Step 61 fixed, §3. Apply Golden–Thompson on the compression itself,
majorize its entries by the uncompressed positive hopping matrices,
then bound the weights of the two ends by counting their walls. -/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Fixed
open Step33 Step34

variable {n : ℕ}

theorem compressed_exp_bound {r : ℝ} (hr : |r| = β) :
    trace (exp (r • compressed n 1 (1/2))) ≤
      ∑ s : Kept n, (97/48:ℝ)^domainWallCount s.val := by
  let e : Kept n ↪ Word n := Function.Embedding.subtype _
  let A (J : Finset (Fin (2*n-1))) := r • (physicalBonds J).submatrix e e
  let P (J : Finset (Fin (2*n-1))) := β • positiveBonds J
  have ha (J) : (A J).IsSymm := ((physical_symm J).submatrix e).smul r
  have hp (J) (s t) : 0 ≤ P J s t :=
    mul_nonneg beta_pos.le (positive_nonneg J s t)
  have hb (J) (s t) : |A J s t| ≤ P J (e s) (e t) := by
    change |r * physicalBonds J (e s) (e t)| ≤ β * positiveBonds J (e s) (e t)
    rw [abs_mul,hr]
    exact mul_le_mul_of_nonneg_left (abs_physical_le _ _ _) beta_pos.le
  have he : r • compressed n 1 (1/2) = A (odds n) + A (evens n) := by
    rw [compressed,chain,one_smul,← physical_sum]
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

theorem compressed_count (hn : 0 < n) :
    (Fintype.card {i // 1 < |levels n (scale n) (1 / 2) i|} : ℝ) ≤
      2 * Real.exp (-β * v n) * ∑ s : Kept n, (97/48:ℝ)^middleWallCount s := by
  let c := β * (0.498 * n)
  have hc : 0 < c := mul_pos beta_pos (by positivity)
  have eq1 : c • compressed n (scale n) (1/2) = β • compressed n 1 (1/2) := by
    have hs : c * scale n = β := by
      unfold c scale
      have hn0 : (0:ℝ) < n := by positivity
      field_simp
    ext i j
    simp only [compressed,chain,Matrix.smul_apply,Matrix.submatrix_apply,smul_smul,hs,one_smul]
  have eq2 : (-c) • compressed n (scale n) (1/2) = (-β) • compressed n 1 (1/2) := by
    rw [neg_smul,eq1,neg_smul]
  apply (two_tail_le (compressed_hermitian n (scale n) (1/2)) c hc.le).trans
  rw [eq1,eq2]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (compressed_exp_bound (n:=n) (abs_of_pos beta_pos))
    (compressed_exp_bound (n:=n) (show |-β| = β by rw [abs_neg,abs_of_pos beta_pos])))
    (Real.exp_pos _).le)
  rw [← two_mul]
  have h := sum_le_sum (s:=univ) (fun s _ => end_factor (n:=n) s)
  rw [← Finset.mul_sum] at h
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num))
    (Real.exp_pos _).le)
  have he : -β * v n = -c + β * (6*η*n+4) := by unfold c v; ring
  rw [he,Real.exp_add]
  exact le_of_eq (by ring)

end XXZ.Step61.Fixed
