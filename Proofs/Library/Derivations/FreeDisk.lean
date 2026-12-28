import ProofPressure
import StringsIX.ZeroIXRemainder

/-! (3.19) I. The free interval has L−1 bonds. Its constant term and missing
bond are restored separately. The Taylor disk is independent of L. -/
set_option autoImplicit false
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Pressure
open Finset Matrix Metric Filter
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 800000
variable {L : ℕ} {Δ : ℝ}

def openMoment (z Δ : ℝ) (L : ℕ) (b : ℝ) : ℂ :=
  ↑(freeLog b z Δ L + b * L * Δ - Real.log (spinSum z ^ L))

def openPressure (z Δ : ℝ) (L : ℕ) (b : ℝ) : ℂ :=
  (freeLog b z Δ L : ℂ) / L + (b : ℂ) * Δ

theorem open_branch (z Δ : ℝ) (m : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ width Δ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧
      (∀ w ∈ ball (0:ℂ) r, ‖g w‖ ≤ m) ∧
      ∀ b : ℝ, |b| < r → openMoment z Δ (m+1) b = g b + b * (Δ:ℂ) := by
  have hc (w : ℂ) (hw : w ∈ ball 0 r) :
      Control (touching sites) (fun U : Finset (Fin (m+1)) => momentAt z Δ U w) := by
    apply controls
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos Δ)]
    exact (lt_div_iff₀ (scale_pos Δ)).mp ((mem_ball_zero_iff.mp hw).trans_le hr')
  obtain ⟨g,h0,hg,hp⟩ := disk_log hr hc
    (fun _ => by simp [momentAt, partition, eval_zero]) (differentiable_moment z Δ) (interval m)
  have hs : (interval m).card = m := by simp [interval, card_erase_of_mem]
  refine ⟨g,hg,fun w hw => (hp w hw).2.trans_eq (congrArg Nat.cast hs), ?_⟩
  let F : ℝ → ℂ := fun b => Complex.log (momentAt z Δ (interval m) b)
  have hu (b : ℝ) : IsSelfAdjoint (raw z Δ (interval m) b) := by
    rw [interval_raw]; exact free_self ..
  have ha : AnalyticOnNhd ℝ F Set.univ := by
    intro x _
    have he : AnalyticAt ℂ (momentAt z Δ (interval m)) x :=
      (differentiable_moment z Δ _).analyticAt _
    suffices hr : AnalyticAt ℂ (fun b => Complex.log (momentAt z Δ (interval m) b)) x from
      (hr.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt x)
    refine he.clog ?_
    have h1 := Gibbs.partition_pos (hu x)
    have h2 := spinSum_pos z
    rw [momentAt,restored _ _ _ _ (hu x)]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  intro b hb
  have hl := real_log hr ha hg h0 (fun x hx => by
    rw [(hp x (by simpa [mem_ball] using hx)).1]) b hb
  have h1 := Gibbs.partition_pos (hu b)
  have h2 := spinSum_pos z
  rw [← hl]
  unfold F momentAt openMoment freeLog
  rw [restored _ _ _ _ (hu b), ← Complex.ofReal_log (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) h1.ne',
    Real.log_exp, interval_raw, hs]
  push_cast
  ring

#print axioms open_branch
end XXZ.StringsIX.FiniteDifference.Pressure
