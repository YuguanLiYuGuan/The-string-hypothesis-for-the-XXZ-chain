import ProofPressureDisc
import AnnalsGibbs.ClaudeTBATayC
import Mathlib.Analysis.Complex.Liouville

/-! Cauchy's estimate for the difference of periodic and free-end
pressure coefficients about zero inverse temperature. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Pressure
open Finset Matrix Metric Filter
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 900000
variable {L : ℕ}
open Asymptotics

theorem regular (z Δ : ℝ) (hL : 2 ≤ L) :
    AnalyticAt ℝ (periodicLog z Δ L) 0 ∧
    AnalyticAt ℝ (fun b => freeLog b z Δ L) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  constructor
  · have hp := log_analytic z Δ (univ : Finset (Fin (m+1))) (fun b => by
      rw [cycle_raw hL]
      exact exponent_self ..)
    simp only [cycle_raw hL] at hp
    exact hp
  have hf := log_analytic z Δ (interval m) (fun b => by
    rw [interval_raw]
    exact free_self ..)
  simpa only [interval_raw, freeLog] using hf

def constant (Δ : ℝ) (k : ℕ) := (1 + width Δ * |Δ|) / (width Δ / 2)^k

theorem derivative_bound (z Δ : ℝ) (hL : 2 ≤ L) (k : ℕ) :
    |iteratedDeriv k (periodicLog z Δ L) 0 -
      iteratedDeriv k (fun b => freeLog b z Δ L) 0| ≤ k.factorial * constant Δ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  obtain ⟨hp, hf⟩ := regular z Δ hL
  obtain ⟨hd, hb⟩ := disc z Δ m
  have hw := width_pos Δ
  have hreal := TBA.iteratedDeriv_of_restrict (n:=k) (g:=diffLog z Δ m)
    (f:=fun b => periodicLog z Δ (m+1) b - freeLog b z Δ (m+1))
    (by filter_upwards [ball_mem_nhds (0:ℂ) hw] with x hx
        exact hd.differentiableAt (isOpen_ball.mem_nhds hx))
    (real_diff z Δ hL) (hp.contDiffAt.sub hf.contDiffAt)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (half_pos hw)
    (hd.diffContOnCl_ball (closedBall_subset_ball (half_lt_self hw)))
    (fun x hx => hb x (closedBall_subset_ball (half_lt_self hw) (sphere_subset_closedBall hx)))
  rw [hreal, iteratedDeriv_fun_sub hp.contDiffAt hf.contDiffAt,
    Complex.norm_real, Real.norm_eq_abs] at hc
  rw [constant, ← mul_div_assoc]
  exact hc

def coeff (k : ℕ) (f : ℝ → ℝ) := iteratedDeriv k f 0 / k.factorial

theorem coefficient_bound (z Δ : ℝ) (hL : 2 ≤ L) (k : ℕ) :
    |coeff k (fun b => periodicLog z Δ L b / L) -
      coeff k (fun b => freeLog b z Δ L / L)| ≤ constant Δ k / L := by
  have ht : 0 < (k.factorial : ℝ) := by positivity
  rw [coeff, coeff, iteratedDeriv_div_const, iteratedDeriv_div_const,
    ← sub_div, ← sub_div, div_right_comm, abs_div, abs_div, abs_of_pos ht,
    abs_of_nonneg (show (0:ℝ) ≤ (L:ℝ) from Nat.cast_nonneg L)]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ ht).mpr ((derivative_bound z Δ hL k).trans_eq (mul_comm _ _)))
    (Nat.cast_nonneg _)

theorem periodic_free (z Δ : ℝ) (k : ℕ) :
    (fun L : ℕ => coeff k (fun b => periodicLog z Δ L b / L) -
      coeff k (fun b => freeLog b z Δ L / L)) =O[atTop] (fun L : ℕ => (L:ℝ)⁻¹) := by
  refine isBigO_iff.mpr ⟨constant Δ k, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [Real.norm_eq_abs, norm_inv, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ (L:ℝ) from Nat.cast_nonneg L),
    ← div_eq_mul_inv]
  exact coefficient_bound z Δ hL k

#print axioms regular
#print axioms derivative_bound
#print axioms coefficient_bound
#print axioms periodic_free
end XXZ.StringsIX.FiniteDifference.Pressure
