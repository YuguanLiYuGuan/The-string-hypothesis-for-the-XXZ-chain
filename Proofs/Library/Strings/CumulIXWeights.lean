import StringsIX.CumulIXPressure
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The weight table of the manuscript after the reduction to
nonnegative anisotropy. The proof for the easy plane includes rational
multiples of π as well as the free-fermion point. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs
variable {Δ : ℝ}

def weights (Δ : ℝ) : Q.Weights :=
  if Δ < 1 then Q.hyperbolic (Real.arccos Δ)
  else if 1 < Δ then Q.trigonometric (Real.arcosh Δ)
  else Q.rational

theorem weights_easy (h : Δ < 1) : weights Δ = Q.hyperbolic (Real.arccos Δ) :=
  ite_eq_left h

theorem weights_massive (h : 1 < Δ) : weights Δ = Q.trigonometric (Real.arcosh Δ) := by
  rw [weights,ite_eq_right (not_lt.mpr h.le),ite_eq_left h]

theorem weights_iso : weights 1 = Q.rational := by simp [weights]

theorem weights_physical (Δ : ℝ) : Physical (weights Δ) := by
  rcases lt_trichotomy Δ 1 with h|rfl|h
  · rw [weights_easy h]
    exact Physical.sinh _
  · rw [weights_iso]
    exact Physical.linear
  rw [weights_massive h]
  exact Physical.sin _

theorem weights_ne (hΔ : 0 ≤ Δ) : (weights Δ).s (weights Δ).η ≠ 0 := by
  rcases lt_trichotomy Δ 1 with h|rfl|h
  · rw [weights_easy h]
    change sinh (I * Real.arccos Δ) ≠ 0
    rw [mul_comm,sinh_mul_I,← ofReal_sin]
    have hu := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr h)
      (Real.arccos_lt_pi.mpr (by linarith))
    exact mul_ne_zero (ofReal_ne_zero.mpr hu.ne') I_ne_zero
  · rw [weights_iso]
    exact I_ne_zero
  rw [weights_massive h]
  change sin (I * Real.arcosh Δ) ≠ 0
  rw [mul_comm,sin_mul_I,← ofReal_sinh]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (Real.arcosh_pos h)).ne') I_ne_zero

theorem weights_value (hΔ : 0 ≤ Δ) : (weights Δ).c (weights Δ).η = Δ := by
  rcases lt_trichotomy Δ 1 with h|rfl|h
  · rw [weights_easy h]
    change cosh (I * Real.arccos Δ) = (Δ:ℂ)
    rw [mul_comm,cosh_mul_I,←ofReal_cos,Real.cos_arccos (by linarith) h.le]
  · rw [weights_iso,Complex.ofReal_one]
    rfl
  rw [weights_massive h]
  change cos (I * Real.arcosh Δ) = (Δ:ℂ)
  rw [mul_comm,cos_mul_I,←ofReal_cosh,Real.cosh_arcosh h.le]

/-- The normalized leading eigenvalue of the physical column with n
temperature pairs. -/
def eigenvalue (hΔ : 0 ≤ Δ) (z : ℝ) (n : ℕ) : Variables n → ℂ :=
  leading (weights_physical Δ) (weights_ne hΔ) z n

theorem eigenvalue_zero (hΔ : 0 ≤ Δ) (z : ℝ) (n : ℕ) :
    eigenvalue hΔ z n 0 = ((2 * Real.cosh (z/2) : ℝ):ℂ) := by
  rw [eigenvalue,leading_zero,spinSum,Real.cosh_eq,mul_add,mul_one,←Real.exp_add,
    show -z/2+z=z/2 by ring,show -z/2= -(z/2) by ring]
  congr 1
  ring

theorem eigenvalue_analytic (hΔ : 0 ≤ Δ) (z : ℝ) (n : ℕ) :
    AnalyticAt ℂ (eigenvalue hΔ z n) 0 :=
  leading_analytic _ _ _ _

theorem exact_finite (hΔ : 0 ≤ Δ) (z : ℝ) (hR : 2 ≤ R) (hn : n < R) :
    Jets.mixed direction univ (fun b => log (eigenvalue hΔ z n b)) 0 =
      iteratedDeriv n (finite z Δ R) 0 :=
  (periodic_exact (weights_physical Δ) (weights_ne hΔ) (weights_value hΔ) z hR hn).symm

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.weights_easy
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.weights_massive
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.weights_iso
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.weights_physical
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.weights_ne
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.weights_value
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.eigenvalue_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.eigenvalue_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.exact_finite
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
