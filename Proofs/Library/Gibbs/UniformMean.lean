import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Proposition 3.2. The generalized mean value property on a finite cover. -/
noncomputable section
open Filter Metric Set Real
open scoped Classical Topology
namespace XXZ.AnnalsGibbs.Inversion
set_option maxHeartbeats 800000
variable {c w : ℂ} {R : ℝ} {f : ℂ → ℂ}

/-- The Cauchy kernel on a half-radius subdisc costs at most two. -/
theorem half_disc (hr : 0 < R) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hw : w ∈ ball c (R/2)) :
    ‖f w‖ ≤ 2 * circleAverage (fun z => ‖f z‖) c R := by
  have hw' : dist w c < R/2 := mem_ball.mp hw
  have hd (z : ℂ) (hz : z ∈ sphere c |R|) : R/2 < ‖z-w‖ := by
    rw [← dist_eq_norm]
    have he := mem_sphere.mp hz
    rw [abs_of_pos hr] at he
    linarith [dist_triangle z w c]
  have h : ContinuousOn f (sphere c |R|) := by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall
  have k : ContinuousOn (fun z => ((z-c)/(z-w)) • f z) (sphere c |R|) := by
    have a : ContinuousOn (fun z : ℂ => z-c) (sphere c |R|) := by fun_prop
    have b : ContinuousOn (fun z : ℂ => z-w) (sphere c |R|) := by fun_prop
    have d : ∀ z ∈ sphere c |R|, z-w ≠ 0 :=
      fun z hz => norm_pos_iff.mp ((half_pos hr).trans (hd z hz))
    exact (a.div b d).smul h
  have h1 : DiffContOnCl ℂ f (ball c |R|) :=
    hf.diffContOnCl_ball (by rw [abs_of_pos hr])
  have h2 : w ∈ ball c |R| := by rw [mem_ball,abs_of_pos hr]; linarith
  rw [← h1.circleAverage_smul_div h2]
  refine norm_circleAverage_le_circleAverage_norm.trans ?_
  change _ ≤ (2:ℝ) • circleAverage (fun z => ‖f z‖) c R
  rw [← circleAverage_fun_smul]
  have cont : ContinuousOn (fun z => (2:ℝ) • ‖f z‖) (sphere c |R|) :=
    (continuousOn_const (c := (2:ℝ))).smul h.norm
  apply circleAverage_mono k.norm.circleIntegrable' cont.circleIntegrable'
  intro z hz
  rw [norm_smul,norm_div,← dist_eq_norm,mem_sphere.mp hz,abs_of_pos hr,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ ((half_pos hr).trans (hd z hz))).mpr (by linarith [hd z hz])) (norm_nonneg _)

variable {ι : Type*} [Fintype ι]
def majorant (p : ι → ℝ) (F : ι → ℂ → ℂ) (c : ℂ) (R : ℝ) (i : ι) :=
  2 * circleAverage (fun z => p i * ‖F i z‖) c R

theorem disc_mean {p : ι → ℝ} {F : ι → ℂ → ℂ} {a : ℝ}
    (hr : 0 < R) (hf : ∀ i, DifferentiableOn ℂ (F i) (closedBall c R))
    (h : ∀ z ∈ sphere c R, ∑ i, p i * ‖F i z‖ ≤ a) :
    ∑ i, majorant p F c R i ≤ 2*a := by
  have hc (i : ι) : CircleIntegrable (fun z => p i * ‖F i z‖) c R :=
    ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul
      (((hf i).continuousOn.mono sphere_subset_closedBall).norm))
  unfold majorant
  rw [← Finset.mul_sum,← circleAverage_fun_sum (fun i _ => hc i)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply circleAverage_mono_on_of_le_circle
  · exact (ContinuousOn.circleIntegrable hr.le
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
        (((hf i).continuousOn.mono sphere_subset_closedBall).norm)))
  · rwa [abs_of_pos hr]

omit [Fintype ι] in
theorem majorant_controls {p : ι → ℝ} {F : ι → ℂ → ℂ}
    (hp : ∀ i, 0 ≤ p i) (hr : 0 < R)
    (hf : ∀ i, DifferentiableOn ℂ (F i) (closedBall c R))
    (hw : w ∈ ball c (R/2)) (i : ι) :
    p i * ‖F i w‖ ≤ majorant p F c R i := by
  unfold majorant
  have h : circleAverage (fun z => p i * ‖F i z‖) c R =
      p i * circleAverage (fun z => ‖F i z‖) c R :=
    circleAverage_fun_smul (a:=p i) (f:=fun z => ‖F i z‖)
  rw [h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (half_disc hr (hf i) hw) (hp i)
end XXZ.AnnalsGibbs.Inversion
end
