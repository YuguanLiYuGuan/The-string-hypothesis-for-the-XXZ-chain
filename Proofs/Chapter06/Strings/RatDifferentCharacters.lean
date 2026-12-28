import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! At b = 0, write t = |z|/2. The residue coefficient is strictly
decreasing with the dimension, including at t = 0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {v d : ℕ} {t : ℝ}

def chi (t : ℝ) (d : ℕ) := if t=0 then (d:ℝ) else Real.sinh (d*t) / Real.sinh t

def coefficient (t : ℝ) (d : ℕ) :=
  (chi t (d+1) - chi t (d-1)) / (chi t 2 * chi t d)

theorem chi_pos (ht : 0 ≤ t) (hd : 0 < d) : 0 < chi t d := by
  obtain rfl|ht := ht.eq_or_lt
  · simp [chi,hd]
  rw [chi,ite_eq_right ht.ne']
  exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.sinh_pos_iff.mpr ht)

theorem coefficient_zero (hd : 0 < d) : coefficient 0 d = 1 / (d:ℝ) := by
  simp only [coefficient,chi,ite_true,Nat.cast_add,Nat.cast_sub hd,Nat.cast_one,Nat.cast_ofNat]
  have h : (d:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem coefficient_pos_arg (ht : 0 < t) (hd : 0 < d) :
    coefficient t d = Real.sinh t / Real.cosh t * (Real.cosh (d*t) / Real.sinh (d*t)) := by
  have h₁ := (Real.sinh_pos_iff.mpr ht).ne'
  have h₂ := (Real.cosh_pos t).ne'
  have h₃ := (Real.sinh_pos_iff.mpr (show 0 < d*t by positivity)).ne'
  simp only [coefficient,chi,ite_eq_right ht.ne',Nat.cast_add,Nat.cast_sub hd,Nat.cast_one,Nat.cast_ofNat,
    add_mul,sub_mul,one_mul,Real.sinh_add,Real.sinh_sub,Real.sinh_two_mul]
  field_simp
  ring

theorem coefficient_one (ht : 0 ≤ t) : coefficient t 1 = 1 := by
  obtain rfl|ht := ht.eq_or_lt
  · norm_num [coefficient_zero]
  rw [coefficient_pos_arg ht (by decide)]
  push_cast
  rw [one_mul]
  rw [div_mul_div_cancel₀ (Real.cosh_pos t).ne',div_self (Real.sinh_pos_iff.mpr ht).ne']

theorem coefficient_lt (ht : 0 ≤ t) (hv : 0 < v) (hd : v < d) :
    coefficient t d < coefficient t v := by
  have hvd : 0 < d := hv.trans hd
  obtain rfl|ht := ht.eq_or_lt
  · rw [coefficient_zero hvd,coefficient_zero hv]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hd)
  rw [coefficient_pos_arg ht hvd,coefficient_pos_arg ht hv]
  apply mul_lt_mul_of_pos_left _ (div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t))
  rw [div_lt_div_iff₀ (Real.sinh_pos_iff.mpr (show 0 < d*t by positivity))
    (Real.sinh_pos_iff.mpr (show 0 < v*t by positivity))]
  have h := Real.sinh_pos_iff.mpr (sub_pos.mpr
    (mul_lt_mul_of_pos_right (show (v:ℝ)<d by exact_mod_cast hd) ht))
  rw [Real.sinh_sub] at h
  linarith

#print axioms XXZ.AnnalsGibbs.Distinct.chi_pos
#print axioms XXZ.AnnalsGibbs.Distinct.coefficient_zero
#print axioms XXZ.AnnalsGibbs.Distinct.coefficient_pos_arg
#print axioms XXZ.AnnalsGibbs.Distinct.coefficient_one
#print axioms XXZ.AnnalsGibbs.Distinct.coefficient_lt
end XXZ.AnnalsGibbs.Distinct
end
