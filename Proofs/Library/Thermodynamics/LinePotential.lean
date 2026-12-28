import XXZ.PhaseFourGAnglePotentialIntegrals
import XXZ.PhaseFourFourierMeasure

/-! Step 70 (10)–(13). Integrate the log remainder first against a
bounded continuous test on the real axis. This leaves a Lipschitz
function of the angle, with a jump in its first derivative at zero. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles

variable (f : ℝ →ᵇ ℝ) (y A : ℝ)

def potential (f : ℝ →ᵇ ℝ) (y A : ℝ) :=
  ∫ x, logRemainder (π-π*A) x*f (x+y)
def conv (f : ℝ →ᵇ ℝ) (y A : ℝ) :=
  ∫ x, densityKernel A x*f (x+y)

lemma cost_integrable (θ : ℝ) :
    Integrable (fun x => logRemainder θ x*f (x+y)) := by
  refine ((logRemainder_integrable θ).norm.mul_const ‖f‖).mono'
    ((logRemainder_integrable _).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

lemma cost_bound (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ‖logRemainder θ x*f (x+y)‖ ≤ logRemainder 0 x*‖f‖ := by
  rw [norm_mul]
  exact mul_le_mul (logRemainder_bound _ hx) (f.norm_coe_le_norm _)
    (norm_nonneg _) ((norm_nonneg _).trans (logRemainder_bound 0 hx))

lemma cost_ae : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff];simp

lemma potential_bound :
    ‖potential f y A‖ ≤ ∫ x, logRemainder 0 x*‖f‖ :=
  norm_integral_le_of_norm_le (logRemainder_zero_integrable.mul_const _)
    (cost_ae.mono fun x hx => cost_bound _ _ _ hx)

lemma potential_cont : Continuous (fun p : ℝ × ℝ => potential f p.1 p.2) := by
  refine continuous_of_dominated (F:=fun p : ℝ × ℝ => fun x =>
      logRemainder (π-π*p.2) x*f (x+p.1)) (bound:=fun x => logRemainder 0 x*‖f‖)
    (fun p => (cost_integrable _ _ _).aestronglyMeasurable)
    (fun p => cost_ae.mono fun x hx => cost_bound _ _ _ hx)
    (logRemainder_zero_integrable.mul_const _) ?_
  filter_upwards [cost_ae] with x hx
  have hn (p : ℝ × ℝ) : 2*cosh x - 2*cos (π-π*p.2) ≠ 0 := by
    linarith [one_lt_cosh.mpr hx,cos_le_one (π-π*p.2)]
  unfold logRemainder cylinderLog
  fun_prop (disch:=exact hn _)

lemma potential_even : potential f y (-A) = potential f y A := by
  simp only [potential,logRemainder,cylinderLog,cos_pi_sub,mul_neg,cos_neg]

lemma potential_period : potential f y (A+2) = potential f y A := by
  simp only [potential,logRemainder,cylinderLog,cos_pi_sub,
    show π*(A+2)=π*A+2*π by ring, cos_add_two_pi]

lemma potential_singular : potential f y (1+A) = potential f y (1-A) := by
  rw [show 1+A= -(1-A)+2 by ring,potential_period,potential_even]

end XXZ.Step70.Angular
end
