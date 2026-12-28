import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Half-integer levels of a holomorphic phase. The sign fixes the
orientation of the phase and leaves the set of levels unchanged. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {k j : ℤ}

def level (n : ℝ) (k : ℤ) : ℝ := ((k:ℝ) + 1/2) / n

def coefficient (σ n : ℝ) : ℂ := 2 * Real.pi * I * σ * n

def wave (σ n : ℝ) (z : ℂ) := Complex.exp (coefficient σ n * z)

def Position (P : ℂ → ℂ) (n : ℝ) (k : ℤ) (x : ℝ) := (P x).re = level n k

def equation (P : ℂ → ℂ) (σ n : ℝ) (z : ℂ) := 1 + wave σ n (P z)

theorem level_mul (hn : 0 < n) (k : ℤ) : n * level n k = k + 1/2 :=
  mul_div_cancel₀ _ hn.ne'

theorem level_gap (hn : 0 < n) (hk : k ≠ j) :
    1 / n ≤ |level n k - level n j| := by
  have hi : (1:ℝ) ≤ |(k:ℝ)-j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  unfold level
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right hi hn.le

theorem level_injective (hn : 0 < n) : Function.Injective (level n) := by
  intro k j he
  by_contra hh
  have h := level_gap hn hh
  rw [he,sub_self,abs_zero] at h
  exact (one_div_pos.mpr hn).not_ge h

theorem coefficient_ne (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) : coefficient σ n ≠ 0 := by
  have hs : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (ofReal_ne_zero.mpr hs))
    (ofReal_ne_zero.mpr hn.ne')

theorem wave_pos_sign (hn : 0 < n) :
    wave 1 n z = -1 ↔ ∃ k, z = (level n k:ℂ) := by
  have hp : (2:ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  unfold wave coefficient
  rw [← Complex.exp_pi_mul_I,Complex.exp_eq_exp_iff_exists_int,ofReal_one,mul_one]
  apply exists_congr
  intro k
  unfold level
  rw [ofReal_div,ofReal_add,ofReal_intCast,ofReal_div,ofReal_one,ofReal_ofNat,
    eq_div_iff (ofReal_ne_zero.mpr hn.ne')]
  constructor
  · intro he
    apply mul_left_cancel₀ hp
    calc
      _ = 2 * Real.pi * I * n * z := by ring
      _ = _ := he
      _ = _ := by ring
  intro he
  calc
    _ = (2 * Real.pi * I) * (z * n) := by ring
    _ = _ := by rw [he]; ring

theorem wave_neg (σ n : ℝ) (z : ℂ) : wave (-σ) n z = (wave σ n z)⁻¹ := by
  unfold wave coefficient
  rw [ofReal_neg,mul_neg,neg_mul,neg_mul,Complex.exp_neg]

theorem wave_iff (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) :
    wave σ n z = -1 ↔ ∃ k, z = (level n k:ℂ) := by
  rcases hσ with rfl|rfl
  · exact wave_pos_sign hn
  rw [wave_neg,inv_eq_iff_eq_inv,inv_neg,inv_one,wave_pos_sign hn]

theorem equation_iff (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) :
    equation P σ n z = 0 ↔ ∃ k, P z = (level n k:ℂ) := by
  rw [equation,← wave_iff hσ hn,add_comm,add_eq_zero_iff_eq_neg]

theorem equation_simple (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hd : DifferentiableAt ℂ P z) (hp : deriv P z ≠ 0) :
    deriv (equation P σ n) z ≠ 0 := by
  have ht : HasDerivAt (equation P σ n)
      (wave σ n (P z) * (coefficient σ n * deriv P z)) z :=
    (hd.hasDerivAt.const_mul (coefficient σ n)).cexp.const_add 1
  rw [ht.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (coefficient_ne hσ hn) hp)

theorem log_wave (σ n : ℝ) (z : ℂ) :
    Real.log ‖wave σ n z‖ = -(2*Real.pi*σ*n) * z.im := by
  rw [wave,Complex.norm_exp,Real.log_exp]
  simp only [coefficient,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,re_ofNat,im_ofNat]
  ring

#print axioms XXZ.StringsIX.GridIX.level_mul
#print axioms XXZ.StringsIX.GridIX.level_gap
#print axioms XXZ.StringsIX.GridIX.level_injective
#print axioms XXZ.StringsIX.GridIX.coefficient_ne
#print axioms XXZ.StringsIX.GridIX.wave_pos_sign
#print axioms XXZ.StringsIX.GridIX.wave_neg
#print axioms XXZ.StringsIX.GridIX.wave_iff
#print axioms XXZ.StringsIX.GridIX.equation_iff
#print axioms XXZ.StringsIX.GridIX.equation_simple
#print axioms XXZ.StringsIX.GridIX.log_wave
end XXZ.StringsIX.GridIX
end
