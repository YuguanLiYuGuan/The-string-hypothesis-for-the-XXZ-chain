import StringsIX.CumulIXIdentity
import StringsIX.ZeroIXRemainder

/-! The ordinary-column identity without a cluster-expansion hypothesis.
The final pressure comparison only uses this at the origin. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs XXZ.StringsIX.Column
variable {W : Q.Weights} {Δ : ℝ}

theorem analytic_temperature (hΔ : 0 ≤ Δ) (z : ℝ) :
    AnalyticAt ℝ (p z Δ) 0 :=
  p_analytic (weights_physical Δ) (weights_ne hΔ) (weights_value hΔ) z
    (XXZ.StringsIX.FiniteDifference.physical (weights_physical Δ) (weights_ne hΔ)
      (weights_value hΔ) z)

/-- The thermodynamic identity for the ordinary column. -/
theorem ordinary (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (n : ℕ) :
    Jets.mixed direction univ (fun b => log (leading hW hw z n b)) 0 =
      iteratedDeriv n (fun b : ℝ => (Bond.pressure b Δ z : ℂ)+(b:ℂ)*Δ) 0 :=
  mixed_pressure hW hw hΔ z (XXZ.StringsIX.FiniteDifference.physical hW hw hΔ z) n

theorem xxz (hΔ : 0 ≤ Δ) (z : ℝ) (n : ℕ) :
    Jets.mixed direction univ (fun b => log (eigenvalue hΔ z n b)) 0 =
      iteratedDeriv n (fun b : ℝ => (Bond.pressure b Δ z : ℂ)+(b:ℂ)*Δ) 0 :=
  ordinary (weights_physical Δ) (weights_ne hΔ) (weights_value hΔ) z n

theorem xxz_subset (hΔ : 0 ≤ Δ) (z : ℝ) (S : Finset (Fin n)) :
    Jets.mixed direction S (fun b => log (eigenvalue hΔ z n b)) 0 =
      iteratedDeriv S.card (p z Δ) 0 + (if S.card = 1 then (Δ:ℂ) else 0) :=
  subset_pressure (weights_physical Δ) (weights_ne hΔ) (weights_value hΔ) z
    (XXZ.StringsIX.FiniteDifference.physical (weights_physical Δ) (weights_ne hΔ) (weights_value hΔ) z) S

theorem thermal_coefficient (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (n : ℕ) :
    coefficient hW hw z n = iteratedDeriv n (p z Δ) 0 + (if n=1 then (Δ:ℂ) else 0) :=
  (pressure_deriv hW hw hΔ z (XXZ.StringsIX.FiniteDifference.physical hW hw hΔ z) n).symm

/-- Convergence of normalized log-trace derivatives for the periodic chains. -/
theorem from_spin_traces (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ =>
      log (partitionC (ordinaryJ W) (gibbs (field L z)) b) / L) 0)
      atTop (𝓝 (iteratedDeriv n (limit z Δ) 0)) := by
  refine (periodic_convergence hW hw hΔ z (XXZ.StringsIX.FiniteDifference.physical hW hw hΔ z) n).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [normalized_log hW hw hΔ z hL]

theorem at_zero (z Δ : ℝ) :
    p z Δ 0 = (Real.log (2 * Real.cosh (z/2)) : ℂ) := by
  rw [p,Bond.pressure_at_zero]

variable {ι : Type*} {P : ℝ → ℂ} {X : ℕ → ι → ℝ → ℂ} {Y : ι → ℝ → ℂ}

/-- Specialize the pressure comparison to the finite thermal eigenvalue.
The global analytic continuation hypothesis on p is only used to go
beyond the neighbourhood of the origin. -/
theorem pressure (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ)
    (kernel : (ι → ℂ) →+ (ι → ℂ)) (T : (ι → ℂ) → ℂ)
    (source : ι → ℂ) (e : ℂ)
    (hp : AnalyticOnNhd ℝ (p z Δ) Set.univ) (hP : AnalyticOnNhd ℝ P Set.univ)
    (hz : P 0 = (Real.log (2 * Real.cosh (z/2)) : ℂ))
    (hx : ∀ n i, AnalyticAt ℝ (X n i) 0)
    (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hslit : ∀ i, 1 + exp (Y i 0) ∈ slitPlane)
    (h0 : ∀ n i, X n i 0 = Y i 0)
    (hb : ∀ n m, 0 < m → m ≤ n → Bounded (order (X n) m - order Y m))
    (column : ∀ n m, 0 < m → m ≤ n →
      order (X n) m = kernel (logOrder (X n) m) + if m = 1 then source else 0)
    (axis : ∀ m, 0 < m → order Y m = kernel (logOrder Y m) + if m = 1 then source else 0)
    (absorb : ∀ u, Bounded u → u = kernel (fun i => q (Y i 0)*u i) → u = 0)
    (eigen : ∀ n, 0 < n → coefficient hW hw z n =
        T (logOrder (X n) n) - (if n=1 then e-Δ else 0))
    (thermo : ∀ n, 0 < n →
        iteratedDeriv n P 0 = T (logOrder Y n) - (if n=1 then e else 0)) :
    p z Δ = P := by
  exact XXZ.StringsIX.Column.pressure kernel T source Δ e hp hP
    ((at_zero z Δ).trans hz.symm) hx hy hslit h0 hb column axis absorb
    (fun n hn => (thermal_coefficient hW hw hΔ z n).symm.trans (eigen n hn)) thermo

#print axioms analytic_temperature
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.ordinary
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.xxz
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.xxz_subset
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.thermal_coefficient
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.from_spin_traces
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.at_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.pressure
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional
end
