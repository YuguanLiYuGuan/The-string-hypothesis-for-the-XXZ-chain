import XXZ.PhaseThreePeriod
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.Polynomial.Roots

/-! Step 60, literature §1. The coordinate u ↦ sinh²(u+η/2) takes
every complex value. Hence the pullback of a nonzero polynomial is
entire and nonzero on a dense open set, where it can serve as the
initial value in the periodic scalar recurrence. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step60.Fusion

theorem sinh_surj : Function.Surjective (sinh : ℂ → ℂ) := by
  intro y
  let z := (y^2+1)^((2:ℂ)⁻¹)
  have h : z^2 = y^2+1 := by
    simpa only [Nat.cast_ofNat] using cpow_nat_inv_pow (y^2+1) (show (2:ℕ) ≠ 0 by decide)
  have e : (y+z)*(z-y) = 1 := by linear_combination h
  have hn := left_ne_zero_of_mul (e.trans_ne one_ne_zero)
  have hi : (y+z)⁻¹ = z-y := inv_eq_of_mul_eq_one_right e
  refine ⟨log (y+z),?_⟩
  rw [sinh,exp_neg,exp_log hn,hi]
  ring

theorem sinh_sq_surj (η : ℂ) :
    Function.Surjective (fun u : ℂ => sinh (u+η/2)^2) := by
  intro y
  obtain ⟨x,hx⟩ := sinh_surj (y^((2:ℂ)⁻¹))
  refine ⟨x-η/2,?_⟩
  simp only [sub_add_cancel,hx]
  simpa only [Nat.cast_ofNat] using cpow_nat_inv_pow y (show (2:ℕ) ≠ 0 by decide)

theorem analytic_eval (η : ℂ) (P : ℂ[X]) :
    AnalyticOnNhd ℂ (fun u : ℂ => P.eval (sinh (u+η/2)^2)) Set.univ := by
  intro z _
  have hf : AnalyticAt ℂ (fun u : ℂ => sinh (u+η/2)^2) z := by fun_prop
  exact hf.aeval_polynomial P

theorem open_eval (η : ℂ) (P : ℂ[X]) :
    IsOpen {u : ℂ | P.eval (sinh (u+η/2)^2) ≠ 0} :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr fun z =>
    (analytic_eval η P z (Set.mem_univ _)).continuousAt) continuous_const

theorem dense_eval (η : ℂ) (P : ℂ[X]) (hP : P ≠ 0) :
    Dense {u : ℂ | P.eval (sinh (u+η/2)^2) ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_contra h
  have hz : (fun u : ℂ => P.eval (sinh (u+η/2)^2)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hx] with u hu
    exact by_contra fun e => h ⟨u,hu,e⟩
  have he := (analytic_eval η P).eq_of_eventuallyEq analyticOnNhd_const hz
  apply hP
  apply Polynomial.funext
  intro y
  obtain ⟨u,rfl⟩ := sinh_sq_surj η y
  rw [eval_zero]
  exact congrFun he u

end XXZ.Step60.Fusion
