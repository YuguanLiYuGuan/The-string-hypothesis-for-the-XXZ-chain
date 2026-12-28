import XXZ.FcDirectionsCycle
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A local analytic lift of each linear factor, with the branch chosen
so that the shift is odd near zero. A full cycle through the terminal
block multiplies the argument of the first shift by minus one. -/

noncomputable section
open Filter
open scoped Topology
namespace XXZ.Step37

private def shiftExp (z : ℂ) := (1 + z ^ 2).sqrt + z

private theorem shiftExp_analytic : AnalyticAt ℂ shiftExp 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ => 1 + z ^ 2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact (h.cpow (analyticAt_const (v := (2 : ℂ)⁻¹)) (by simp)).add analyticAt_id

private theorem shiftExp_inv (z : ℂ) : shiftExp z * shiftExp (-z) = 1 := by
  have sq (w : ℂ) : w.sqrt ^ 2 = w := Complex.cpow_ofNat_inv_pow w 2
  rw [shiftExp, shiftExp, neg_sq, ← sub_eq_add_neg, ← sq_sub_sq,
    sq,
    add_sub_cancel_right]

def fcDirectionShift (z : ℂ) : ℂ := Complex.log (shiftExp z)

theorem fcDirectionShift_zero : fcDirectionShift 0 = 0 := by simp [fcDirectionShift, shiftExp]

theorem fcDirectionShift_analytic : AnalyticAt ℂ fcDirectionShift 0 :=
  shiftExp_analytic.clog (by simp [shiftExp])

theorem fcDirectionShift_sinh (z : ℂ) : Complex.sinh (fcDirectionShift z) = z := by
  have h := shiftExp_inv z
  have hn := left_ne_zero_of_mul_eq_one h
  rw [fcDirectionShift, Complex.sinh, Complex.exp_neg, Complex.exp_log hn,
    (mul_eq_one_iff_inv_eq₀ hn).mp h, shiftExp, shiftExp, neg_sq]
  ring

theorem fcDirectionShift_neg : ∀ᶠ z : ℂ in 𝓝 0, fcDirectionShift (-z) = -fcDirectionShift z := by
  have h : shiftExp 0 ∈ Complex.slitPlane := by simp [shiftExp]
  filter_upwards [shiftExp_analytic.continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem h)] with z hz
  have he := (mul_eq_one_iff_inv_eq₀ (Complex.slitPlane_ne_zero hz)).mp (shiftExp_inv z)
  rw [fcDirectionShift, fcDirectionShift, ← he, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hz)]

variable {N : ℕ} (p : Fin N) (ζ : ℂ)

/-- A prefix of zero shifts, followed by the shifts with prescribed
hyperbolic sines t, ζt, ..., ζ^(N-p-1)t. -/
def fcDirectionCurve (t : ℂ) (j : Fin N) : ℂ :=
  if j < p then 0 else fcDirectionShift (ζ ^ (j.val - p.val) * t)

theorem fcDirectionCurve_zero : fcDirectionCurve p ζ 0 = 0 := by
  funext j
  simp [fcDirectionCurve, fcDirectionShift_zero]

theorem fcDirectionCurve_analytic : AnalyticAt ℂ (fcDirectionCurve p ζ) 0 := by
  apply AnalyticAt.pi (f := fun j t => fcDirectionCurve p ζ t j)
  intro j
  by_cases h : j < p
  · simp only [fcDirectionCurve, h, ite_true]
    exact analyticAt_const
  simp only [fcDirectionCurve, h, ite_false]
  exact fcDirectionShift_analytic.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)

theorem fcDirectionCurve_cycle (hζ : ζ ^ (N - p.val) = -1) :
    ∀ᶠ t in 𝓝 0, fcDirectionCurve p ζ (ζ*t) = fcShiftCycle p (fcDirectionCurve p ζ t) := by
  filter_upwards [fcDirectionShift_neg] with t ht
  funext j
  by_cases hj : j < p
  · simp [fcShiftCycle, fcDirectionCurve, hj]
  rw [fcShiftCycle, ite_eq_right hj, fcDirectionCurve, ite_eq_right hj, ← mul_assoc, ← pow_succ]
  by_cases h : j.val + 1 < N
  · have h' : ¬ (⟨j.val + 1, h⟩ : Fin N) < p := by
      change ¬ j.val + 1 < p.val
      omega
    rw [dite_eq_left h, fcDirectionCurve, ite_eq_right h']
    rw [show j.val - p.val + 1 = j.val + 1 - p.val by omega]
  rw [dite_eq_right h, fcDirectionCurve, ite_eq_right (lt_irrefl p),
    show j.val - p.val + 1 = N - p.val by omega, hζ, neg_one_mul, ht,
    Nat.sub_self, pow_zero, one_mul]

end XXZ.Step37
