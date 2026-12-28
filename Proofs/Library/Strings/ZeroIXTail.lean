import StringsIX.CumulIXScale
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant

variable {g : ℂ → ℂ} {f : ℝ → ℂ} {r : ℝ}

theorem truncation (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r))
    {L : ℕ} (hm : ∀ z ∈ ball (0:ℂ) r, ‖g z‖ ≤ L)
    (he : ∀ x : ℝ, |x| < r → f x = g x) : Truncates f (r/2) L := by
  let a (k : ℕ) := iteratedDeriv k g 0
  have hs (x : ℝ) (hx : |x| < r) :
      HasSum (fun k => x^k • (a k / k.factorial)) (f x) := by
    rw [he x hx]
    have h := Complex.hasSum_taylorSeries_on_ball hg
      (z := (x:ℂ)) (by simpa [mem_ball] using hx)
    refine h.congr_fun fun k => ?_
    simp only [Complex.real_smul,Complex.ofReal_pow,sub_zero,smul_eq_mul,a]
    ring
  have ht : HasFPowerSeriesAt f (series a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with x hx
    simp only [series_coeff,zero_add]
    exact hs x (by simpa [mem_ball] using hx)
  have hv : values f = a := funext (derivative_of_series ht)
  intro x hx m _
  rw [hv]
  have hd : 0 < r/2 := by positivity
  have hb := hg.diffContOnCl_ball (closedBall_subset_ball (half_lt_self hr))
  have hc (n : ℕ) : ‖a n‖ ≤ n.factorial * (L:ℝ) / (r/2)^n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hd hb fun z hz =>
      hm z (closedBall_subset_ball (half_lt_self hr) (sphere_subset_closedBall hz))
  have hq : |x|/(r/2) < 1 := (div_lt_one hd).mpr hx
  have h := (hasSum_nat_add_iff' m).mpr (hs x (by linarith))
  rw [div_eq_mul_inv ((L:ℝ) * _)]
  refine h.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (by positivity) hq).mul_left _) fun n => ?_
  rw [norm_smul,norm_pow,Real.norm_eq_abs,norm_div,Complex.norm_natCast]
  have hf : (0:ℝ) < ((n+m).factorial:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hc _) hf.le)
    (by positivity : 0 ≤ |x|^(n+m))).trans ?_
  exact le_of_eq (by rw [div_right_comm,mul_comm (((n+m).factorial:ℝ)),
    mul_div_cancel_right₀ _ hf.ne']; generalize r / 2 = b; simp only [pow_add,div_pow]; ring)

#print axioms truncation
end XXZ.StringsIX.FiniteDifference
end
