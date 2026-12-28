import StringsIX.TrIXResult
import StringsIX.ZeroIXResult
import StringsIX.ImpxIXTwo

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


open XXZ.StringsIX.Resonance.Model XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity

theorem analytic_free (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ)
    (hc : ∀ t, BergamaschiChen (linkTemperature t z Δ)) :
    AnalyticOnNhd ℝ (p z Δ) Set.univ := by
  have hu := XXZ.StringsIX.TraceLimit.ends hc
  have ha (b : ℝ) := hu.regular (m:=1) hW hw hΔ (good_ordinary hw) b
  have he (b : ℝ) := Z_two (z:=z) (b:=b) hW hw hΔ (ha b).2
  intro b _
  have hr : AnalyticAt ℝ (fun t => (Z W z t 2 0).re) b :=
    (reCLM.analyticAt _).comp (ha b).1
  have hl := hr.log (by rw [he,ofReal_re]; exact Real.exp_pos _)
  have hm : AnalyticAt ℝ (fun t => Real.log (Z W z t 2 0).re - t*Δ) b :=
    hl.sub (analyticAt_id.mul analyticAt_const)
  refine ((ofRealCLM.analyticAt _).comp hm).congr (Eventually.of_forall fun t => ?_)
  change ((Real.log (Z W z t 2 0).re - t*Δ : ℝ):ℂ) = _
  rw [he,ofReal_re,Real.log_exp,add_sub_cancel_left]
  rfl

variable {ι : Type*} {P : ℝ → ℂ} {X : ℕ → ι → ℝ → ℂ} {Y : ι → ℝ → ℂ}

theorem pressure_real (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ)
    (kernel : (ι → ℂ) →+ (ι → ℂ)) (T : (ι → ℂ) → ℂ)
    (source : ι → ℂ) (e : ℂ)
    (hc : ∀ t, BergamaschiChen (linkTemperature t z Δ)) (hP : AnalyticOnNhd ℝ P Set.univ)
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
  exact XXZ.StringsIX.Column.pressure kernel T source Δ e (analytic_free hW hw hΔ z hc) hP
    ((at_zero z Δ).trans hz.symm) hx hy hslit h0 hb column axis absorb
    (fun n hn => (thermal_coefficient hW hw hΔ z n).symm.trans (eigen n hn)) thermo

#print axioms analytic_free
#print axioms pressure_real
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional
end
