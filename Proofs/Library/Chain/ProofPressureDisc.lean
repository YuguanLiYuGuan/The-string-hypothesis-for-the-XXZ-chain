import ProofPressureTrace
import StringsIX.ThermoCut

/-! One added boundary bond changes the logarithm by a bounded analytic
function on a length-independent complex disk. For the physical trace the
one additional scalar bΔ must be subtracted. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Pressure
open Finset Matrix Metric Filter
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 900000
variable {L : ℕ}

def momentAt (z Δ : ℝ) (U : Finset (Fin L)) (b : ℂ) :=
  partition L z Δ (b * scale Δ) U

theorem differentiable_moment (z Δ : ℝ) (U : Finset (Fin L)) :
    Differentiable ℂ (momentAt z Δ U) :=
  (partition_diff z Δ U).comp (differentiable_id.mul_const _)

theorem log_analytic (z Δ : ℝ) (U : Finset (Fin L))
    (h : ∀ b, IsSelfAdjoint (raw z Δ U b)) :
    AnalyticAt ℝ (fun b : ℝ => Real.log (Gibbs.partition (raw z Δ U b))) 0 := by
  have hd : AnalyticAt ℂ (fun b => Complex.log (momentAt z Δ U b)) 0 :=
    ((differentiable_moment z Δ U).analyticAt _).clog (by
      simp [momentAt, partition, eval_zero, Complex.one_mem_slitPlane])
  have hs : AnalyticAt ℝ (fun b : ℝ => (Complex.log (momentAt z Δ U b)).re) 0 := by
    have hh := hd.restrictScalars (𝕜:=ℝ)
    rw [← Complex.ofReal_zero] at hh
    exact (Complex.reCLM.analyticAt _).comp (hh.comp (Complex.ofRealCLM.analyticAt 0))
  have he : (fun b : ℝ => Real.log (Gibbs.partition (raw z Δ U b))) =
      fun b : ℝ => (Complex.log (momentAt z Δ U b)).re - b * U.card * Δ +
        Real.log (spinSum z ^ L) := by
    funext b
    have hp := Gibbs.partition_pos (h b)
    have hz := spinSum_pos z
    rw [momentAt, restored _ _ _ _ (h b), ← Complex.ofReal_log (by positivity),
        Complex.ofReal_re, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hp.ne', Real.log_exp]
    ring
  rw [he]
  exact (hs.sub ((analyticAt_id.mul analyticAt_const).mul analyticAt_const)).add analyticAt_const

def periodicLog (z Δ : ℝ) (L : ℕ) (b : ℝ) := Real.log (Gibbs.partition (K z Δ L b))

def diffLog (z Δ : ℝ) (m : ℕ) (b : ℂ) :=
  Complex.log (momentAt z Δ (univ : Finset (Fin (m+1))) b / momentAt z Δ (interval m) b)
    - b * Δ

theorem real_diff (z Δ : ℝ) {m : ℕ} (hm : 2 ≤ m+1) (b : ℝ) :
    diffLog z Δ m b = ((periodicLog z Δ (m+1) b - freeLog b z Δ (m+1) : ℝ) : ℂ) := by
  have hp : IsSelfAdjoint (K z Δ (m+1) b) := exponent_self ..
  have hf := free_self b z Δ (m+1)
  have hs : (interval m).card = m := by
    simp [interval, card_erase_of_mem]
  have hu : IsSelfAdjoint (raw z Δ (univ : Finset (Fin (m+1))) b) :=
    (cycle_raw hm b z Δ).symm ▸ hp
  have hv : IsSelfAdjoint (raw z Δ (interval m) b) :=
    (interval_raw m b z Δ).symm ▸ hf
  have pp := Gibbs.partition_pos hp
  have pf := Gibbs.partition_pos hf
  have hz := spinSum_pos z
  unfold diffLog momentAt periodicLog freeLog
  rw [restored z Δ b _ hu, restored z Δ b _ hv, cycle_raw hm, interval_raw, hs,
    card_univ, Fintype.card_fin, ← Complex.ofReal_div, ← Complex.ofReal_log (by positivity),
    div_div_div_cancel_right₀ (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) pp.ne', Real.log_mul (by positivity) pf.ne',
    Real.log_exp, Real.log_exp]
  push_cast
  ring

def width (Δ : ℝ) := radius / scale Δ

theorem width_pos (Δ : ℝ) : 0 < width Δ := div_pos radius_pos (scale_pos Δ)

theorem disc (z Δ : ℝ) (m : ℕ) :
    DifferentiableOn ℂ (diffLog z Δ m) (ball 0 (width Δ)) ∧
      ∀ b ∈ ball (0:ℂ) (width Δ), ‖diffLog z Δ m b‖ ≤ 1 + width Δ * |Δ| := by
  have hc (b : ℂ) (hb : b ∈ ball 0 (width Δ)) :
      Control (touching sites) (partition (m+1) z Δ (b * scale Δ)) := by
    apply controls
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (scale_pos Δ)]
    exact (lt_div_iff₀ (scale_pos Δ)).mp (mem_ball_zero_iff.mp hb)
  have hq (b : ℂ) (hb : b ∈ ball 0 (width Δ)) :
      ‖momentAt z Δ (univ : Finset (Fin (m+1))) b / momentAt z Δ (interval m) b - 1‖ ≤ 1/4 := by
    have ht := quotient (hc b hb) (notMem_erase (Fin.last m) univ)
    rw [insert_erase (mem_univ _)] at ht
    exact ht
  constructor
  · exact (((differentiable_moment z Δ _).differentiableOn.div
      (differentiable_moment z Δ _).differentiableOn (fun b hb => (hc b hb).nz _)).clog
        (fun b hb => (slit (hq b hb)).1)).sub (differentiable_id.mul_const _).differentiableOn
  intro b hb
  refine (norm_sub_le _ _).trans (add_le_add (slit (hq b hb)).2 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hb).le (abs_nonneg _)

#print axioms log_analytic
#print axioms real_diff
#print axioms disc
end XXZ.StringsIX.FiniteDifference.Pressure
