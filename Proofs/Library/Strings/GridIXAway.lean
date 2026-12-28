import StringsIX.GridIXZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The lower bound off the phase zeros. When the exponential is close
to −1, log(−Ψ) gives the displacement to an exact lattice level.
The logarithm is only estimated on the half disk about 1. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}

theorem norm_coefficient (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) :
    ‖coefficient σ n‖ = 2 * Real.pi * n := by
  have hs : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  simp only [coefficient,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,hs,
    abs_of_pos hn,abs_of_pos Real.pi_pos,mul_one]
  norm_num

theorem norm_log_neg (ha : ‖1 + z‖ ≤ 1 / 2) :
    ‖Complex.log (-z)‖ ≤ (3 / 2) * ‖1 + z‖ := by
  have h := Complex.norm_log_one_add_half_le_self (z:=-(1+z)) (by rwa [norm_neg])
  rwa [norm_neg (1+z),show 1 + -(1+z) = -z by ring] at h

theorem level_by_log (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) (z : ℂ) :
    ∃ k, z - (level n k:ℂ) = Complex.log (-(wave σ n z)) / coefficient σ n := by
  let v := wave σ n z
  let a := Complex.log (-v) / coefficient σ n
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  have he : wave σ n (z-a) = -1 := by
    rw [wave,mul_sub,Complex.exp_sub]
    have hc : coefficient σ n * a = Complex.log (-v) :=
      mul_div_cancel₀ _ (coefficient_ne hσ hn)
    rw [hc,Complex.exp_log (neg_ne_zero.mpr hv)]
    change v / -v = -1
    rw [div_neg,div_self hv]
  obtain ⟨k,hk⟩ := (wave_iff hσ hn).mp he
  exact ⟨k,by rw [← hk,sub_sub_cancel]⟩

theorem denominator_le (z : ℂ) : max 1 ‖z‖ ≤ 1 + ‖1+z‖ := by
  apply max_le (le_add_of_nonneg_right (norm_nonneg _))
  have h := norm_sub_le (1+z) 1
  rwa [add_sub_cancel_left,norm_one,add_comm] at h

theorem away_level (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hR : 0 ≤ R) (ha : ∀ k : ℤ, R ≤ ‖z - (level n k:ℂ)‖) :
    (1/3) * min 1 (n*R) ≤ ‖1 + wave σ n z‖ / max 1 ‖wave σ n z‖ := by
  let v := wave σ n z
  change (1/3) * min 1 (n*R) ≤ ‖1+v‖ / max 1 ‖v‖
  rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  rcases le_total (1/2) ‖1+v‖ with h|h
  · have ht : (1/3:ℝ) * min 1 (n*R) ≤ 1/3 := by linarith only [min_le_left 1 (n*R)]
    apply (mul_le_mul_of_nonneg_right ht (le_trans zero_le_one (le_max_left _ _))).trans
    linarith only [denominator_le v,h]
  obtain ⟨k,hk⟩ := level_by_log hσ hn z
  have h₁ := ha k
  rw [hk,norm_div,le_div_iff₀ (norm_pos_iff.mpr (coefficient_ne hσ hn)),
    norm_coefficient hσ hn] at h₁
  have hg : n ≤ 2 * Real.pi * n := by
    have hh : (1:ℝ) ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
    exact le_mul_of_one_le_left hn.le hh
  have ht : n*R ≤ (3/2) * ‖1+v‖ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hg hR).trans (h₁.trans (norm_log_neg h))
  have hm : max 1 ‖v‖ ≤ 2 := by linarith only [denominator_le v,h]
  have hp : 0 ≤ (1/3:ℝ) * min 1 (n*R) :=
    mul_nonneg (by norm_num) (le_min zero_le_one (mul_nonneg hn.le hR))
  apply (mul_le_mul_of_nonneg_left hm hp).trans
  linarith only [ht,min_le_right 1 (n*R)]

theorem Bounds.away (h : Bounds P U b M) (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hr : 0 < R) (hd : closedBall z R ⊆ U)
    (ha : ∀ w ∈ ball z R, equation P σ n w ≠ 0) :
    (1/3) * min 1 (n*b*R) ≤ ‖equation P σ n z‖ / max 1 ‖wave σ n (P z)‖ := by
  rw [mul_assoc n b R]
  exact away_level hσ hn (mul_nonneg h.pos.le hr.le) (h.zero_free hσ hn hr hd ha)

#print axioms XXZ.StringsIX.GridIX.norm_coefficient
#print axioms XXZ.StringsIX.GridIX.norm_log_neg
#print axioms XXZ.StringsIX.GridIX.level_by_log
#print axioms XXZ.StringsIX.GridIX.denominator_le
#print axioms XXZ.StringsIX.GridIX.away_level
#print axioms XXZ.StringsIX.GridIX.Bounds.away
end XXZ.StringsIX.GridIX
end
