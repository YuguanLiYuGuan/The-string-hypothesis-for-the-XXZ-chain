import XXZ.PhaseThreeAngleHarmonic
import XXZ.PhaseThreeAngleTail
import Mathlib.Analysis.Real.Pi.Bounds

/-! The last line of (17) with an absolute constant. -/
noncomputable section
open Finset
open scoped Real
namespace XXZ.Step64.Angles
open PhaseThreeCount
variable {n : ℕ}

theorem small_error (hn : 0<n) :
    |(∑ s ∈ Icc 1 (cut n), a n s) -
      (n:ℝ)*n.centralBinom*harmonicWeight (cut n)| ≤ 5*n*(n.centralBinom:ℝ) := by
  rw [harmonicWeight,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 (cut n), 5*√(n:ℝ)*n.centralBinom :=
      sum_le_sum fun s hs => point_error hn (mem_Icc.mp hs).1
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      have ht : (cut n:ℝ) ≤ √(n:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans (le_of_eq ?_)
      linear_combination 5*(n.centralBinom:ℝ) * Real.sq_sqrt (Nat.cast_nonneg n)

theorem together (hn : 0<n) :
    |(∑ s ∈ Icc 2 n, a n s) - (n:ℝ)*n.centralBinom*harmonicWeight (cut n)| ≤
      9*n*(n.centralBinom:ℝ) := by
  have he : (∑ s ∈ Icc 1 n, a n s) =
      (n:ℝ)*n.centralBinom + ∑ s ∈ Icc 2 n, a n s := by
    rw [show Icc 1 n = insert 1 (Icc 2 n) by ext x; simp; omega, sum_insert (by simp)]
    simp [a,first,N,Nat.centralBinom]
  have hn' := sum_le_sum_of_subset_of_nonneg
    (show Icc 1 (cut n) ⊆ Icc 1 n from Icc_subset_Icc le_rfl (cut_le n))
    (f:=a n) (fun _ _ _ => a_nonneg _ _)
  have h := abs_le.mp (small_error hn)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,tail hn,show (0:ℝ) ≤ n*(n.centralBinom:ℝ) by positivity]

theorem asymptotic (hn : 0<n) :
    |(∑ s ∈ Icc 2 n, (s.totient:ℝ) * (U n s:ℝ)) -
      3/π^2 * (n:ℝ)*n.centralBinom*Real.log n| ≤ 11*n*(n.centralBinom:ℝ) := by
  have ht : |harmonicWeight (cut n) - 3/π^2*Real.log n| ≤ 2 := by
    apply le_of_mul_le_mul_left _ (show 0<π^2/6 by positivity)
    rw [←abs_of_pos (by positivity : 0<π^2/6), ←abs_mul, abs_of_pos (by positivity : 0<π^2/6)]
    have he : π^2/6 * (harmonicWeight (cut n)-3/π^2*Real.log n) =
        harmonicWeight (cut n) * (π^2/6)-Real.log n/2 := by
      field_simp
      ring
    rw [he]
    exact (harmonic_error hn).trans (by nlinarith [Real.pi_gt_three])
  have hs := abs_le.mp (together hn)
  have h : (0:ℝ) ≤ n*(n.centralBinom:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 h
  have hh' := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 h
  change |(∑ s ∈ Icc 2 n, a n s) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2]

end XXZ.Step64.Angles

