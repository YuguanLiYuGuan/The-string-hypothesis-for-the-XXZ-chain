import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Summing returns of length k+1.  The geometric tail controls the
discarded part of the bulk mean.  The series with one extra factor k
bounds the cost of replacing the translate count n-k by n. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
variable {R n : ℕ} {B δ : ℝ} {z : ℕ → ℂ}

def seriesCost (B δ : ℝ) := B * (1 - Real.exp (-δ))⁻¹

theorem seriesCost_ge (hb : 0 ≤ B) (hd : 0 < δ) : B ≤ seriesCost B δ := by
  have hp : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine le_mul_of_one_le_right hb ?_
  rw [one_le_inv₀ (by linarith)]
  exact sub_le_self 1 (Real.exp_pos _).le

theorem geoms (hd : 0 < δ) (B : ℝ) (R : ℕ) :
    HasSum (fun k : ℕ => B * Real.exp (-δ * ((k+R:ℕ):ℝ)))
      (seriesCost B δ * Real.exp (-δ*R)) := by
  have hp : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hp).mul_left B).mul_right
    (Real.exp (-δ*R))
  refine hs.congr_fun ?_
  intro k
  rw [Nat.cast_add, mul_add, Real.exp_add, mul_comm (-δ) (k:ℝ), Real.exp_nat_mul,
    mul_assoc]

theorem series_summable (hd : 0 < δ)
    (hz : ∀ k, ‖z k‖ ≤ B * Real.exp (-δ*k)) : Summable z := by
  have hg : Summable (fun k : ℕ => B * Real.exp (-δ*k)) := (geoms hd B 0).summable
  exact Summable.of_norm_bounded hg hz

theorem series_tail (hd : 0 < δ)
    (hz : ∀ k, ‖z k‖ ≤ B * Real.exp (-δ*k)) (R : ℕ) :
    ‖(∑ k : Fin R, z k.val) - ∑' k, z k‖ ≤ seriesCost B δ * Real.exp (-δ*R) := by
  have hg := geoms hd B R
  have ht : Summable (fun k : ℕ => ‖z (k+R)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hz (k+R)) hg.summable
  have hs := (series_summable hd hz).sum_add_tsum_nat_add R
  rw [Fin.sum_univ_eq_sum_range z, ← hs, ← sub_sub, sub_self, zero_sub, norm_neg]
  exact (norm_tsum_le_tsum_norm ht).trans
    ((ht.tsum_le_tsum (fun k => hz (k+R)) hg.summable).trans_eq hg.tsum_eq)

theorem series_scaled (hd : 0 < δ) (hb : 0 ≤ B)
    (hz : ∀ k, ‖z k‖ ≤ B * Real.exp (-δ*k))
    (hn : (n:ℝ) * Real.exp (-δ*R) ≤ 1) :
    (n:ℝ) * ‖(∑ k : Fin R, z k.val) - ∑' k, z k‖ ≤ seriesCost B δ := by
  refine (mul_le_mul_of_nonneg_left (series_tail hd hz R) (Nat.cast_nonneg n)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (hb.trans (seriesCost_ge hb hd)) hn

theorem weighted_geoms (hd : 0 < δ) (B : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ) * (B * Real.exp (-δ*k)))
      (B * (Real.exp (-δ) / (1 - Real.exp (-δ))^2)) := by
  have hp : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  refine ((hasSum_coe_mul_geometric_of_norm_lt_one hp).mul_left B).congr_fun ?_
  intro k
  rw [mul_comm (-δ) (k:ℝ), Real.exp_nat_mul, mul_left_comm]

theorem count_difference (hd : 0 < δ) (hb : 0 ≤ B)
    (hz : ∀ k, ‖z k‖ ≤ B * Real.exp (-δ*k)) (n R : ℕ) :
    ‖(∑ k : Fin R, ((n-k.val:ℕ):ℂ) * z k.val) -
      (n:ℂ) * ∑ k : Fin R, z k.val‖ ≤ B * (Real.exp (-δ) / (1 - Real.exp (-δ))^2) := by
  have hg := weighted_geoms hd B
  rw [norm_sub_rev, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he (k : ℕ) : ‖(n:ℂ) * z k - ((n-k:ℕ):ℂ) * z k‖ ≤
      (k:ℝ) * (B * Real.exp (-δ*k)) := by
    rw [← sub_mul, ← Nat.cast_sub (Nat.sub_le n k), norm_mul, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr (by omega)) (hz k) (norm_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum fun k _ => he k.val).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => (k:ℝ) * (B * Real.exp (-δ*k)))]
  exact (hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hg.tsum_eq

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.seriesCost_ge
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.geoms
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.series_summable
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.series_tail
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.series_scaled
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.weighted_geoms
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.count_difference
end XXZ.AnnalsGibbs.Gibbs.Centered
end
