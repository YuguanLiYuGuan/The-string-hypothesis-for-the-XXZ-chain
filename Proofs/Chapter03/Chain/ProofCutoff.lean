import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The other root in 04_inversion.tex and the logarithmic cutoff
in 05_column.tex. All constants are chosen before the volume. -/
noncomputable section
namespace XXZ.Annals55.Truncation
open Filter

theorem cycle {r w x : ℂ} (hr : r ≠ 0) (hw : w^2 = 1) :
    (1 + w*x)*(1 + w*x/r) = 1 ↔ x = 0 ∨ x = -w*(1+r) := by
  have he : (1 + w*x)*(1 + w*x/r) - 1 = x*(x + w*(1+r))/r := by
    field_simp
    linear_combination x^2 * hw
  rw [← sub_eq_zero,he,div_eq_zero_iff,mul_eq_zero, or_iff_left hr,add_eq_zero_iff_eq_neg,neg_mul]

def amount (γ : ℝ) (k : ℕ) := ((k:ℝ)+1)/γ
def width (γ : ℝ) (k L : ℕ) := ⌈amount γ k * Real.log L⌉₊

theorem power {γ : ℝ} (hg : 0 < γ) (k : ℕ) {L r : ℕ} (hL : 0 < L)
    (hr : width γ k L ≤ r) :
    (L:ℝ)^k * Real.exp (-γ*r) ≤ 1/(L:ℝ) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have he : amount γ k * Real.log L ≤ (r:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hy : ((k:ℝ)+1)*Real.log L ≤ γ*r := by
    unfold amount at he
    rw [div_mul_eq_mul_div] at he
    exact (div_le_iff₀ hg).mp he |>.trans_eq (mul_comm _ _)
  rw [le_div_iff₀ hp, mul_right_comm,←pow_succ,← Real.exp_log (pow_pos hp (k+1)),
    ←Real.exp_add,Real.log_pow, Real.exp_le_one_iff, Nat.cast_add,Nat.cast_one]
  linarith

theorem cutoff {γ : ℝ} (hg : 0 < γ) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, let l := width γ k L
      l + 2*k + 2 < L ∧ (L:ℝ)^k *
       (Real.exp (-γ*(L-l-1:ℕ)) + Real.exp (-γ*l)) ≤ 2 / L := by
  have hp : 0 < amount γ k := by unfold amount; positivity
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (4*amount γ k) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (4*k+12)] with L he hl
  simp only [id_eq,Real.norm_eq_abs, Nat.abs_cast] at he
  have hl' : (4:ℝ)*k+12 ≤ L := by exact_mod_cast hl
  have hb := (le_abs_self _).trans he
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hb
  have ht : 0 ≤ amount γ k * Real.log L :=
    mul_nonneg hp.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega)))
  have hw : 4*width γ k L < L+4 := by
    have hs := Nat.ceil_lt_add_one ht
    unfold width
    exact_mod_cast (show 4 * (⌈amount γ k * Real.log L⌉₊:ℝ) < (L:ℝ)+4 by linarith)
  dsimp only
  refine ⟨by omega,?_⟩
  rw [mul_add,show (2:ℝ)/L=1/L+1/L by ring]
  exact add_le_add (power hg k (by omega) (by omega)) (power hg k (by omega) le_rfl)

#print axioms cycle
#print axioms cutoff
end XXZ.Annals55.Truncation
end
