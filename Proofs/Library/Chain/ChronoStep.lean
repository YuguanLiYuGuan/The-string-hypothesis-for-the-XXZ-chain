import Shuffle
import Trajectory

/-! The Dyson recursion for nonnegative hopping amplitudes. Negating b
and Δ together fixes the diagonal energy and multiplies the k-th term by
(-1)^k. We use the interval and Lebesgue integral lemmas of Mathlib 4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {L : ℕ}

theorem diagonalEnergy_neg_neg (b z Δ : ℝ) (x : Bits L) :
    diagonalEnergy (-b) z (-Δ) x = diagonalEnergy b z Δ x := by
  simp [diagonalEnergy]

theorem hopTerm_neg_neg (b z Δ : ℝ) (k : ℕ) (T : ℝ) (x y : Bits L) :
    hopTerm (-b) z (-Δ) L k T x y = (-1)^k * hopTerm b z Δ L k T x y := by
  induction k generalizing T x with
  | zero => simp [hopTerm_zero, diagonalEnergy_neg_neg]
  | succ k ih =>
    rw [hopTerm_succ, hopTerm_succ, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [diagonalEnergy_neg_neg, mul_left_comm ((-1 : ℝ) ^ (k+1)),
      Finset.mul_sum _ _ ((-1 : ℝ) ^ (k+1))]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ih, pow_succ]
    split <;> ring

namespace Chronology

theorem nonneg {b : ℝ} (hb : 0 ≤ b) (z Δ : ℝ) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (x y : Bits L) : 0 ≤ hopTerm b z Δ L k T x y := by
  induction k generalizing T x with
  | zero =>
    rw [hopTerm_zero]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  | succ k ih =>
    rw [hopTerm_succ]
    refine intervalIntegral.integral_nonneg hT fun s hs =>
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun u _ =>
        mul_nonneg ?_ (ih hs.1 u))
    split
    · exact hb
    · exact le_rfl

theorem step {b : ℝ} (hb : 0 ≤ b) (z Δ : ℝ) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (x y : Bits L) :
    ENNReal.ofReal (hopTerm b z Δ L (k+1) T x y) =
      ∫⁻ s in Ioo 0 T, ENNReal.ofReal (Real.exp ((T-s) * diagonalEnergy b z Δ x)) *
        ∑ u : Bits L, ENNReal.ofReal (if ∃ i, HopAt i x u then b else 0) *
          ENNReal.ofReal (hopTerm b z Δ L k s u y) := by
  have h0 (u : Bits L) : 0 ≤ (if ∃ i, HopAt i x u then b else 0) := by
    split
    · exact hb
    · exact le_rfl
  have hn (s : ℝ) (hs : 0 ≤ s) (u : Bits L) :
      0 ≤ (if ∃ i, HopAt i x u then b else 0) * hopTerm b z Δ L k s u y :=
    mul_nonneg (h0 u) (nonneg hb z Δ k hs u y)
  have hc : Continuous fun s : ℝ => Real.exp ((T-s) * diagonalEnergy b z Δ x) *
      ∑ u : Bits L, (if ∃ i, HopAt i x u then b else 0) * hopTerm b z Δ L k s u y :=
    (((continuous_const.sub continuous_id).mul continuous_const).rexp).mul
      (continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_hopTerm b z Δ k u y))
  rw [hopTerm_succ, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_sum_of_nonneg (fun u _ => hn s hs.1.le u)]
    congr 1
    exact Finset.sum_congr rfl fun u _ => ENNReal.ofReal_mul (h0 u)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun u _ => hn s hs.1.le u)

end Chronology

theorem hopTerm_nonneg (b z Δ : ℝ) (L k : ℕ) (hk : Even k) (x y : Bits L) :
    0 ≤ hopTerm b z Δ L k 1 x y := by
  rcases le_total 0 b with h | h
  · exact Chronology.nonneg h z Δ k zero_le_one x y
  · have hn := Chronology.nonneg (neg_nonneg.mpr h) z (-Δ) k zero_le_one x y
    rwa [hopTerm_neg_neg, hk.neg_one_pow, one_mul] at hn

end XXZ.AnnalsGibbs.Original
