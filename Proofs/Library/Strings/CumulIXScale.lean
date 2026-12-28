import StringsIX.CumulIXEcho
import StringsIX.CumulIXRemainder

/-! For real b the product-state exponential moment is positive. The
logarithm continuous from b = 0 therefore agrees with the principal
logarithm on this line. Scaling b scales the Taylor coefficients exactly,
including at order zero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs Matrix
variable {W : Q.Weights} {Δ : ℝ}

theorem moment_positive (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (hR : 2 ≤ R) (b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ moment W z R b = c := by
  have hp : 0 < Gibbs.partition (K z Δ R b) := partition_pos (Bond.exponent_self _ _ _ _ _ _ _ _)
  have hs := spinSum_pos z
  rw [moment_ratio,periodic_partition hW hw hΔ z b hR,← Complex.ofReal_pow,← Complex.ofReal_div]
  exact ⟨_,by positivity,rfl⟩

theorem moment_analytic (W : Q.Weights) (z : ℝ) (R : ℕ) (b : ℝ) :
    AnalyticAt ℝ (moment W z R) b := by
  unfold moment
  simp only [Matrix.trace,diag_apply,diagonal_mul]
  refine Finset.analyticAt_fun_sum _ fun x _ => analyticAt_const.mul ?_
  have ha : AnalyticAt ℂ (fun t => evolution (ordinaryJ W) t x x) (b:ℂ) :=
    Differentiable.analyticAt (fun t => (time_step (ordinaryJ W) x x t).differentiableAt) _
  exact (ha.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt b)

theorem echo_analytic (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (hR : 2 ≤ R) :
    AnalyticOnNhd ℝ (echo W z R) Set.univ := by
  intro b _
  obtain ⟨c,hc,he⟩ := moment_positive hW hw hΔ z hR b
  have hu : moment W z R b ∈ slitPlane := by rw [he];exact positive_slit hc
  exact (analyticAt_clog hu).restrictScalars.comp (moment_analytic W z R b)

theorem polynomial_scale {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (r y : ℝ) (N : ℕ) :
    polynomial (values (fun x => f (r*x))) N y = polynomial (values f) N (r*y) := by
  unfold polynomial values
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_comp_const_smul hf.contDiff r]
  simp only [mul_zero,mul_pow]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

def Truncates (f : ℝ → ℂ) (T : ℝ) (L : ℕ) : Prop :=
  ∀ x : ℝ, |x| < T → ∀ N : ℕ, 2 ≤ N →
    ‖f x - polynomial (values f) N x‖ ≤ L * (|x|/T)^N / (1-|x|/T)

theorem truncates_of_scaled {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {r T : ℝ} (hr : 0 < r) (h : Truncates (fun x => f (r⁻¹*x)) T R) :
    Truncates f (T/r) R := by
  intro x hx N hn
  have hx' : |r*x| < T := by
    rw [abs_mul,abs_of_pos hr,mul_comm]
    exact (lt_div_iff₀ hr).mp hx
  have ht := h _ hx' N hn
  have he : |r*x| / T = |x| / (T/r) := by
    rw [abs_mul,abs_of_pos hr,div_div_eq_mul_div,mul_comm]
  simpa only [polynomial_scale hf,inv_mul_cancel_left₀ hr.ne',he] using ht

theorem remainder_of_scaled (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (h : ∀ L, 3 ≤ L → Truncates (fun x => echo W z L (r⁻¹*x)) T L) :
    UniformRemainder (echo W z) := by
  refine ⟨T/r,div_pos hT hr,?_⟩
  intro x hx N L hn hl
  exact truncates_of_scaled (echo_analytic hW hw hΔ z (by omega)) hr
    (h L hl) x hx N hn

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.moment_positive
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.moment_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.echo_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.polynomial_scale
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.truncates_of_scaled
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.remainder_of_scaled
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
