import XXZ.PhaseFourSiteLightAdmissible
import XXZ.PhaseFourSiteLightLog

/-! Step 69 (2). Identify the proposed limit as the weighted
sum of two logarithmic moduli. Off the imaginary axis each term
has a holomorphic logarithmic derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {M : ℕ} {b : Bool} {a x t : ℝ} {z : ℂ}

def driver (b : Bool) (y : ℝ) (z : ℂ) :=
  Complex.sinh ((z+(base b+y:ℝ)*Complex.I)/2)^2

theorem norm_driver (b : Bool) (y : ℝ) (z : ℂ) :
    ‖driver b y z‖ = (cosh z.re-sign b*cos (z.im+y))/2 := by
  let v := (z+(base b+y:ℝ)*Complex.I)/2
  have hr : 2*v.re=z.re := by simp [v];ring
  have hi : 2*v.im=base b+(z.im+y) := by simp [v];ring
  have he := sinh_sq v
  rw [hr,hi,cos_add] at he
  rw [driver,norm_pow]
  change ‖Complex.sinh v‖^2 = _
  cases b <;> simp only [sign,base,ite_true,ite_false,Bool.false_eq_true,sin_pi,cos_pi,
    sin_zero,cos_zero] at he ⊢ <;> linarith

theorem analytic_driver (b : Bool) (y : ℝ) (z : ℂ) : AnalyticAt ℂ (driver b y) z := by
  have h : AnalyticAt ℂ (fun z : ℂ => (z+(base b+y:ℝ)*Complex.I)/2) z :=
    (analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero
  exact (Complex.analyticAt_sinh.comp h).pow 2

theorem driver_ne (b : Bool) (y : ℝ) (hz : z.re ≠ 0) : driver b y z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_driver]
  apply half_pos
  cases b <;> simp [sign] <;> linarith [one_lt_cosh.mpr hz,cos_le_one (z.im+y),neg_one_le_cos (z.im+y)]

def predicted (M : ℕ) (b : Bool) (a : ℝ) (z : ℂ) := expected M b a z.re z.im
def gradient (M : ℕ) (b : Bool) (a : ℝ) (z : ℂ) :=
  let β := (M:ℝ)/(2*((M:ℝ)+1))
  (((1-β:ℝ):ℂ)) * logDeriv (driver b (-(((M:ℝ)+1)*a))) z +
    (β:ℂ) * logDeriv (driver b (((M:ℝ)+1)*a)) z

theorem log_driver (b : Bool) (y : ℝ) (z : ℂ) :
    log ‖driver b y z‖ = bandLog b z.re (z.im+y) := by rw [norm_driver,bandLog]

theorem predicted_deriv (M : ℕ) (b : Bool) (a : ℝ) (hz : z.re ≠ 0) :
    Directional (predicted M b a) (gradient M b a) z := by
  let β := (M:ℝ)/(2*((M:ℝ)+1))
  let d := ((M:ℝ)+1)*a
  have hd (y : ℝ) := directional_log (analytic_driver b y z).differentiableAt (driver_ne b y hz)
  have h := ((hd (-d)).scale (1-β)).add ((hd d).scale β)
  simp only [log_driver,←sub_eq_add_neg] at h
  exact h

theorem analytic_gradient (M : ℕ) (b : Bool) (a : ℝ) (hz : z.re ≠ 0) :
    AnalyticAt ℂ (gradient M b a) z := by
  have h (y : ℝ) : AnalyticAt ℂ (logDeriv (driver b y)) z :=
    (analytic_driver b y z).deriv.div (analytic_driver b y z) (driver_ne b y hz)
  unfold gradient
  exact (analyticAt_const.mul (h _)).add (analyticAt_const.mul (h _))

theorem predicted_real (M : ℕ) (b : Bool) (a x : ℝ) :
    predicted M b a x = log (center M b a x/2) := by simp [predicted,expected_zero]

theorem predicted_normal (M : ℕ) (b : Bool) (a : ℝ) (hx : x ≠ 0) :
    (gradient M b a x * Complex.I).re =
      -sign b*sin (((M:ℝ)+1)*a)/(((M:ℝ)+1)*center M b a x) := by
  have h := predicted_deriv M b a (z:=x) (by simpa using hx) Complex.I
  have he : (fun t : ℝ => predicted M b a (x+t*Complex.I)) = expected M b a x := by
    funext t
    simp [predicted]
  rw [he] at h
  exact h.unique (expected_deriv M b a hx)

theorem tangent_criterion {F : ℕ → ℂ → ℂ} (h : Positive M b a) (hx : x ≠ 0)
    (he : ∀ B : ℝ, ∀ t : ℝ, Ready M b B a (left M b a x t) →
      UpperLimit (fun n => values F n (x+t*Complex.I)) (major M b B a x t)) :
    Tangent (values F) (predicted M b a) (gradient M b a) x Complex.I := by
  obtain ⟨B,hB⟩ := ready_center h hx
  refine ⟨major M b B a x,?_,?_,hB.mono fun t ht => he B t ht⟩
  · rw [major_zero,predicted_real,expected_zero]
  rw [predicted_normal _ _ _ hx]
  exact major_deriv M b B a hx

end XXZ.Step70.Fusion.Band.Single
end
