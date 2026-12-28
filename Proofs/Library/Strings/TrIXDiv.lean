import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

def delta (Z A : ℕ → ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  A (n+1) w * Z n w - A n w * Z (n+1) w

def ratios (Z A : ℕ → ℂ → ℂ) (n : ℕ) (w : ℂ) := A n w / Z n w

def nextZ (Z : ℕ → ℂ → ℂ) (n : ℕ) := Z (n+1)

theorem ratios_sub (A : ℕ → ℂ → ℂ) (hn : Z n t ≠ 0) (hm : Z (n+1) t ≠ 0) :
    ratios Z A (n+1) t - ratios Z A n t = delta Z A n t / (Z (n+1) t * Z n t) := by
  unfold ratios delta
  field_simp

theorem ratio_bound (hp : 0 < p) (hn : p^n ≤ ‖Z n t‖) (hm : p^(n+1) ≤ ‖Z (n+1) t‖)
    (h : ‖delta Z A n t‖ ≤ x * (q*p^2)^n) :
    ‖ratios Z A (n+1) t - ratios Z A n t‖ ≤ x/p * q^n := by
  have hn₀ := (pow_pos hp _).trans_le hn
  have hm₀ := (pow_pos hp _).trans_le hm
  rw [ratios_sub _ (norm_pos_iff.mp hn₀) (norm_pos_iff.mp hm₀),norm_div,norm_mul]
  refine (div_le_div₀ ((norm_nonneg _).trans h) h (by positivity)
    (mul_le_mul hm hn (by positivity) hm₀.le)).trans_eq ?_
  rw [mul_pow,←pow_mul,mul_comm 2 n,pow_mul,pow_succ]
  field_simp
  rw [pow_succ,mul_assoc]

theorem next_lower (hp : 0 < p) (hn : p^n ≤ ‖Z n t‖)
    (h : ‖ratios Z (nextZ Z) n t-1‖ ≤ 1-p) : p^(n+1) ≤ ‖Z (n+1) t‖ := by
  have hn₀ := (pow_pos hp _).trans_le hn
  have hu := norm_sub_norm_le (1:ℂ) (ratios Z (nextZ Z) n t)
  rw [norm_sub_rev,norm_one] at hu
  have hl : p ≤ ‖ratios Z (nextZ Z) n t‖ := by linarith
  rw [ratios,nextZ,norm_div,le_div_iff₀ hn₀] at hl
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left hn hp.le).trans hl

#print axioms ratios_sub
#print axioms ratio_bound
#print axioms next_lower
end XXZ.StringsIX.TraceLimit
end
