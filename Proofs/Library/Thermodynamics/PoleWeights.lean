import XXZ.PhaseFourShiftMove
import XXZ.PhaseThreeAngleTail
import XXZ.PhaseThreeAnglePrimitive
/-! The total pole cost follows from the exact totient sum.
At a single node the first moment error is uniform in its denominator. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}
abbrev Index := (_s : ℕ) × ℕ
def idx (n : ℕ) : Finset Index := (Icc 2 n).sigma numerators
def pt (p : Index) := Step65.Angle.node p.1 p.2
def weight (n s : ℕ) := -(orderSum n s : ℝ)

theorem nonneg (hs : 2 ≤ s) : 0 ≤ weight n s := by
  rw [weight,orderSum_real,← neg_mul,← neg_mul,neg_neg]
  have hc : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h : 0 ≤ momentSum n s := sum_nonneg fun _ _ => by positivity
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h

theorem single (hn : 0 < n) (hs : 2 ≤ s) :
    weight n s ≤ (n:ℝ)*n.centralBinom/s + 5*√(n:ℝ)*n.centralBinom := by
  have h := (abs_le.mp (orderSum_error n s hn hs)).1
  have ht : (0:ℝ) < s := by exact_mod_cast (by omega : 0<s)
  have hm : (n:ℝ)*n.centralBinom*((s:ℝ)-2)/ (s:ℝ)^2 ≤ n*n.centralBinom/(s:ℝ) := by
    field_simp
    gcongr
    linarith
  unfold weight
  linarith

theorem total (hn : 0 < n) :
    ∑ p ∈ idx n, weight n p.1 ≤ 5/2*(n:ℝ)*√(n:ℝ)*n.centralBinom := by
  have h := Step64.Angles.scaled_real n
  rw [idx,sum_sigma]
  have he : ∀ s ∈ Icc 2 n, ∑ _ ∈ numerators s, weight n s ≤
      (s:ℝ) * Step64.Angles.a n s := by
    intro s _
    have hw : weight n s = s * (Step64.Angles.U n s : ℝ) - 2 * Step64.Angles.U n s := by
      simpa [weight] using congrArg (Int.cast : ℤ → ℝ) (Step64.Angles.pole_count n s)
    rw [sum_const,nsmul_eq_mul,hw,show (numerators s).card = s.totient from rfl]
    have ha := Step64.Angles.a_nonneg n s
    unfold Step64.Angles.a at *
    linarith
  refine (sum_le_sum he).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (Step64.Angles.a_nonneg n i))).trans ?_
  linarith [mul_le_mul_of_nonneg_left (Step64.Angles.four_le hn) (Nat.cast_nonneg (α:=ℝ) n)]

end XXZ.Step70.Poles
