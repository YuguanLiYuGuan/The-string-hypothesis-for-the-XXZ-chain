import Bridge.StepsColLine
import Bridge.AxisSplitLimit

/-! Proposition 3.9 (iii). The test displacement is the last coordinate.
The centre need not be real. -/

set_option autoImplicit false
noncomputable section
open Filter
namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC
open Distinct.ColumnTrace (Jets.mixed)
open AxisPair AxPass
variable {k : ℕ} {u : ℂ}

/-- Isotropic case, D = k + 1. For each number of temperature pairs the leading line
exists and every such continuation gives the Taylor coefficient of the bulk expectation. -/
theorem response_isotropic (hk : 1 ≤ k) (hy : |u.im| < 1) (hx : u.re ≠ 0) (z : ℝ) :
    AnalyticOnNhd ℝ (fun b : ℝ => dRat b z (k+1) u) Set.univ ∧
    ∀ n : ℕ, Nonempty (PairLine Q.rational n k z u) ∧
      ∀ A : PairLine Q.rational n k z u, Steps.Leading A ∧
        Jets.mixed (shiftDir Q.rational n) Finset.univ (fun l => Complex.log (A.value l)) 0 =
          iteratedDeriv n (fun b : ℝ => dRat b z (k+1) u) 0 := by
  have hd : 2 ≤ k+1 := by omega
  refine ⟨fun b _ => dRat_analytic hy hx b z hd, fun n => ?_⟩
  obtain ⟨he, hl⟩ := Steps.lead_isotropic hk hy hx z n
  exact ⟨he, fun A => ⟨hl A, tendsto_nhds_unique (PairAxis.limit_isotropic hk hy hx z A)
    (finiteRat_derivative hy hx 0 z hd n)⟩⟩

/-- Easy axis, D = k + 1. The open strip includes centres off the real axis. -/
theorem response_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hk : 1 ≤ k) (hy : |u.im| < Real.arcosh Δ)
    (hx : Real.sin (u.re/2) ≠ 0) (z : ℝ) :
    AnalyticOnNhd ℝ (fun b : ℝ => dSin hΔ b z (k+1) u) Set.univ ∧
    ∀ n : ℕ, Nonempty (PairLine (Q.trigonometric (Real.arcosh Δ)) n k z u) ∧
      ∀ A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z u, Steps.Leading A ∧
        Jets.mixed (shiftDir (Q.trigonometric (Real.arcosh Δ)) n) Finset.univ
          (fun l => Complex.log (A.value l)) 0 =
          iteratedDeriv n (fun b : ℝ => dSin hΔ b z (k+1) u) 0 := by
  have hd : 2 ≤ k+1 := by omega
  refine ⟨fun b _ => dSin_analytic hΔ hy hx b z hd, fun n => ?_⟩
  obtain ⟨he, hl⟩ := Steps.lead_easyAxis hk hy hx z n
  exact ⟨he, fun A => ⟨hl A, tendsto_nhds_unique (PairAxis.limit_easyAxis hΔ hk hy hx z A)
    (finiteSin_derivative hΔ hy hx 0 z hd n)⟩⟩

#print axioms response_isotropic
#print axioms response_easyAxis
#print axioms Steps.passP_zero
#print axioms Steps.passP_deriv
#print axioms Steps.colM_apply
#print axioms Steps.column_trace
#print axioms Steps.lead_thermal
#print axioms cumulant_leading
#print axioms Steps.response_sinh
#print axioms Steps.lead_sinh
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
