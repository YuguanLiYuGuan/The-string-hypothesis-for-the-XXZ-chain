import AnnalsGibbs.ClaudeTBARaw
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! §7.1. Cancellation is an identity on a complex punctured neighbourhood.
The value and logarithmic derivative at the centre refer to the analytic extension. -/
noncomputable section
open Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Scatter
open Raw Scat

/-- Complex shift appearing in the numerator and denominator in §7.1. -/
def shift (ϕ : ℂ → ℂ) (t φ : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  ϕ (z + φ * Complex.I + n * (t * Complex.I))

/-- A nonvanishing analytic representative of P/Q near a real centre. -/
structure Reduced (P Q F : ℂ → ℂ) (x : ℝ) (a : ℂ) : Prop where
  hol : AnalyticAt ℂ F (x : ℂ)
  nz : F x ≠ 0
  agree : ∀ᶠ z in 𝓝[≠] (x : ℂ), Q z ≠ 0 ∧ F z = P z / Q z
  kernel : -(1 / (2 * π * Complex.I)) * logDeriv F x = a

abbrev Single (ϕ : ℂ → ℂ) (t φ : ℝ) (n : ℤ) (F : ℂ → ℂ) (x : ℝ) :=
  Reduced (shift ϕ t φ n) (shift ϕ t φ (-n)) F x (rawA ϕ t n φ x)

variable {ϕ : ℂ → ℂ} {t φ x : ℝ} {n : ℤ}

/-- The S8 shift notation and the signed shift used by the cancellation identity. -/
theorem rawA_shift (ϕ : ℂ → ℂ) (t φ : ℝ) (n : ℤ) (x : ℝ) :
    rawA ϕ t n φ x = -(1 / (2 * π * Complex.I)) *
      logDeriv (fun z => shift ϕ t φ n z / shift ϕ t φ (-n) z) x := by
  simp only [rawA, shift, Int.cast_neg, neg_mul, sub_eq_add_neg]

theorem shift_hol (hd : Differentiable ℂ ϕ) (t φ : ℝ) (n : ℤ) (z : ℂ) :
    AnalyticAt ℂ (shift ϕ t φ n) z :=
  (show Differentiable ℂ (shift ϕ t φ n) from
    fun a => diff_shift hd _ _ n a).analyticAt _

/-- Only a finite set of shifts will be needed at once. No spacing of all zeros is assumed. -/
theorem shift_near (hd : Differentiable ℂ ϕ) (hn : ∃ a, ϕ a ≠ 0)
    (t φ : ℝ) (n : ℤ) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, shift ϕ t φ n z ≠ 0 := by
  refine (shift_hol hd t φ n x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have he : shift ϕ t φ n = fun _ => 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ => shift_hol hd t φ n z)
      (fun _ _ => analyticAt_const) h
  obtain ⟨a, ha⟩ := hn
  have H := congrFun he (a - φ * Complex.I - n * (t * Complex.I))
  unfold shift at H
  rw [show a - φ * Complex.I - n * (t * Complex.I) + φ * Complex.I +
    n * (t * Complex.I) = a by ring] at H
  exact ha H

theorem regular (hd : Differentiable ℂ ϕ) (hp : shift ϕ t φ n x ≠ 0)
    (hq : shift ϕ t φ (-n) x ≠ 0) :
    Single ϕ t φ n (fun z => shift ϕ t φ n z / shift ϕ t φ (-n) z) x := by
  have hg := shift_hol hd t φ (-n) x
  refine ⟨(shift_hol hd t φ n x).div hg hq, div_ne_zero hp hq, ?_, (rawA_shift ..).symm⟩
  filter_upwards [(hg.continuousAt.eventually_ne hq).filter_mono nhdsWithin_le_nhds] with z hz
  exact ⟨hz, rfl⟩

/-- Cancel first. The constant has logarithmic derivative zero independently of
the comparison with the legacy expression at a zero of the denominator. -/
theorem cancel_constant (hd : Differentiable ℂ ϕ) (hn : ∃ a, ϕ a ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (he : ∀ z, shift ϕ t φ n z = c * shift ϕ t φ (-n) z) (x : ℝ) :
    (∀ z, shift ϕ t φ (-n) z ≠ 0 →
      shift ϕ t φ n z / shift ϕ t φ (-n) z = c) ∧
    logDeriv (fun _ : ℂ => c) x = 0 ∧ Single ϕ t φ n (fun _ => c) x := by
  have H : ∀ z, shift ϕ t φ (-n) z ≠ 0 → shift ϕ t φ n z / shift ϕ t φ (-n) z = c :=
    fun z hz => (div_eq_iff hz).2 (he z)
  have D : logDeriv (fun _ : ℂ => c) x = 0 := by rw [logDeriv_apply, deriv_const, zero_div]
  refine ⟨H, D, analyticAt_const, hc, ?_, ?_⟩
  · filter_upwards [shift_near hd hn t φ (-n) x] with z hz
    exact ⟨hz, (H z hz).symm⟩
  · rw [D, rawA_shift, logDeriv_const_quot (continuous_iff_continuousAt.2
      (fun z => (shift_hol hd t φ (-n) z).continuousAt)) c he]

theorem zero_length (hd : Differentiable ℂ ϕ) (hn : ∃ a, ϕ a ≠ 0) (t φ x : ℝ) :
    Single ϕ t φ 0 (fun _ => 1) x :=
  (cancel_constant hd hn one_ne_zero (fun z => by simp) x).2.2

#print axioms rawA_shift
#print axioms shift_hol
#print axioms shift_near
#print axioms regular
#print axioms cancel_constant
#print axioms zero_length
end XXZ.AnnalsGibbs.TBA.Scatter
end
