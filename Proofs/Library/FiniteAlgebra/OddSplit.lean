import XXZ.PhaseThreePath
import XXZ.Step37Walls

/-! Step 61, fixed angle, §3. Separate the odd and even bonds of the
open chain. Replacing each hopping entry -1 by +1 gives an entrywise
upper bound for the absolute values of the matrix entries. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37

variable {n : ℕ}

theorem parity_disjoint (n : ℕ) : Disjoint (odds n) (evens n) := by
  refine Finset.disjoint_left.mpr fun i ho he => ?_
  exact Nat.not_even_iff_odd.mpr (mem_filter.mp ho).2 (mem_filter.mp he).2

theorem parity_union (n : ℕ) : odds n ∪ evens n = univ := by
  ext i
  simp only [odds, evens, mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact or_iff_not_imp_right.mpr Nat.not_even_iff_odd.mp

theorem domainWallCount_eq_flips (s : Word n) :
    domainWallCount s = ∑ j : Fin (2*n-1), if fo_flip s j = s then 0 else 1 := by
  simp only [fo_flip_eq_self_iff]
  rfl

theorem physical_sum (n : ℕ) :
    physicalBonds (odds n) + physicalBonds (evens n) = hopping n + (1/2:ℝ) • W n := by
  unfold physicalBonds
  rw [← Finset.sum_union (parity_disjoint n), parity_union]
  ext s t
  rw [Matrix.sum_apply, Matrix.add_apply, hopping_eq_hopQ, Matrix.smul_apply,
    smul_eq_mul, W, Matrix.diagonal_apply]
  by_cases he : s = t
  · subst t
    rw [wal_hopQ_diag, Rat.cast_zero, zero_add, ite_eq_left rfl,
      domainWallCount_eq_flips, Nat.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : fo_flip s j = s <;> simp [bondMat, hj]
  · rw [ite_eq_right he, mul_zero, add_zero, wal_hopQ_apply, Rat.cast_neg,
      Rat.cast_natCast, Finset.natCast_card_filter, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : fo_flip s j = s
    · simp [bondMat, fo_hop_eq, hj]
    · by_cases ht : fo_flip s j = t
      · simp [bondMat, he, Ne.symm he, fo_hop_eq, ht]
      · simp [bondMat, he, fo_hop_eq, hj, ht]

theorem physical_symm (J : Finset (Fin (2*n-1))) : (physicalBonds J).IsSymm := by
  refine Matrix.IsSymm.ext fun s t => ?_
  simp only [physicalBonds, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => Matrix.IsSymm.ext_iff.mp (bondMat_symm j _ _) s t

private theorem abs_bond (j : Fin (2*n-1)) (s t : Word n) :
    |bondMat j (1/2) (-1) s t| = bondMat j (1/2) 1 s t := by
  simp only [bondMat, Matrix.of_apply]
  split_ifs <;> norm_num

theorem positive_nonneg (J : Finset (Fin (2*n-1))) (s t : Word n) :
    0 ≤ positiveBonds J s t := by
  rw [positiveBonds, Matrix.sum_apply]
  exact Finset.sum_nonneg fun j _ => (abs_bond j s t) ▸ abs_nonneg _

theorem abs_physical_le (J : Finset (Fin (2*n-1))) (s t : Word n) :
    |physicalBonds J s t| ≤ positiveBonds J s t := by
  rw [physicalBonds, positiveBonds, Matrix.sum_apply, Matrix.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_bond j s t)

end XXZ.Step61.Fixed
