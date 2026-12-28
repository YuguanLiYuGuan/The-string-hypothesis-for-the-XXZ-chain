import StringsIX.OppAnalytic

/-! The scalar centring series is the thermodynamic limit of the
normalized free expectation of the differentiated pass. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns Gibbs.Bond

theorem finite_error (hp : Interior M η) (hg : Spin.scalar M η u ≠ 0)
    (b z Δ : ℝ) (d : ℂ) (hn : 0 < n) :
    ‖finiteMean hp b z Δ n u - d‖ ≤
    freeNorm (rootAt b z Δ) (traceD hp u d n) / (n:ℝ) := by
  have he : finiteMean hp b z Δ n u - d =
      mean (freeExponent b z Δ n) (traceD hp u d n) / (n:ℂ) := by
    rw [traceD_shift hp hg d n]
    simp only [finiteMean,mean,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.trace_sub,Matrix.trace_smul,mean_one (free_self b z Δ n),smul_eq_mul,mul_one]
    rw [sub_div,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  rw [he,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mean_le_freeNorm (H:=freeExponent b z Δ)
    (free_self b z Δ n) _) (Nat.cast_nonneg _)

private lemma sqrt_rate {T ε : ℝ} (he : 0 < ε) (h : 1 ≤ (n:ℝ))
    (hs : 2*T^2/ε^2 < n) : T * Real.sqrt (n+1) / n < ε := by
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < n)]
  have hk : (T * Real.sqrt (n+1))^2 < (ε*(n:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have ha := (div_lt_iff₀ (sq_pos_of_pos he)).mp hs
    nlinarith only [mul_lt_mul_of_pos_right ha (show (0:ℝ) < n by linarith),
      mul_le_mul_of_nonneg_left h (sq_nonneg T)]
  by_contra! hle
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 2)) hk

theorem finite_tendsto (hu : uniformBulk b z Δ)
    (hc : ∀ᶠ w in 𝓝 z, Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0) :
    Tendsto (fun n => finiteMean hp b z Δ n u) atTop (𝓝 (centre hp u b Δ z)) := by
  obtain ⟨_,T,_,h⟩ := trace_centre hu hc hg
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*T^2/ε^2))] with n hn he'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (finite_error hp hg b z Δ _ hn) ?_
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (h.self_of_nhds n).fwd (Nat.cast_nonneg _)) (sqrt_rate he (by exact_mod_cast hn) he')

#print axioms finite_error
#print axioms finite_tendsto
end XXZ.StringsIX.Resonance.Opp
end
