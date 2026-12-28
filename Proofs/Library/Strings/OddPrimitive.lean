import StringsIX.OddIntegral
import StringsIX.OddEnds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The full strip primitive of the odd part. The estimates require no
first moment of W, only L¹. Here c=s/2, z is the translated rapidity. -/
noncomputable section
namespace XXZ.StringsIX.Odd
open MeasureTheory Complex Set Filter
open scoped Topology
variable {c : ℝ} {z : ℂ} {w : ℝ → ℝ}
set_option maxHeartbeats 1600000

def lR (z : ℂ) (t : ℝ) := log (R z t)
def proj (c y : ℝ) := Real.tanh (c*y)
def analyticPrim (c : ℝ) (w : ℝ → ℝ) (z : ℂ) := integralAt lR w (proj c) (c*z)
def value (c : ℝ) (w : ℝ → ℝ) (z : ℂ) :=
  (c:ℂ) * ∫ y : ℝ, (w y:ℂ) * tanh (c * (z-y))

theorem lR_cont (hz : z ∈ strip) : ContinuousOn (lR z) window :=
  (show Continuous (R z) by unfold R; fun_prop).continuousOn.clog fun _ hu => regular hz hu

theorem slope_cont : ContinuousOn (fun a : ℂ × ℝ => slope a.1 a.2) (strip ×ˢ window) := by
  have hn : Continuous (fun a : ℂ × ℝ => R' a.1 a.2) := by unfold R';fun_prop
  have hd : Continuous (fun a : ℂ × ℝ => R a.1 a.2) := by unfold R;fun_prop
  intro a ha
  exact (hn.continuousAt.div hd.continuousAt (slitPlane_ne_zero (regular ha.1 ha.2))).continuousWithinAt

theorem proj_cont (c : ℝ) : Continuous (proj c) :=
  tanh_cont.comp (continuous_const.mul continuous_id)

theorem proj_mem (c y : ℝ) : proj c y ∈ window :=
  ⟨(Real.neg_one_lt_tanh _).le,(Real.tanh_lt_one _).le⟩

theorem analytic_deriv (hw : Integrable w) (hz : (c:ℂ)*z ∈ strip) :
    HasDerivAt (analyticPrim c w) (value c w z) z := by
  have h := differentiate hw (proj_cont c) (proj_mem c) hz (fun _ => lR_cont) slope_cont
    (fun _ hx _ ht => local_deriv hx ht)
  apply (h.comp z ((hasDerivAt_id' z).const_mul (c:ℂ))).congr_deriv
  simp only [integralAt,proj,slope_eq,ofReal_mul,mul_one,value,mul_sub]
  rw [mul_comm]

def potential (c : ℝ) (w : ℝ → ℝ) (z : ℂ) :=
  (1/2:ℝ) * ∫ y : ℝ, w y * Real.log ‖cosh (c * (z-y))/cosh (↑(c*y):ℂ)‖

theorem potential_eq (hw : Integrable w) (hz : (c:ℂ)*z ∈ strip) :
    potential c w z = (analyticPrim c w z).re / 2 := by
  have hb := bounded_continuous hw (proj_cont c) (proj_mem c) (lR_cont hz)
  have he : (∫ y : ℝ, ((w y : ℂ) * lR (c*z) (proj c y)).re) =
      (analyticPrim c w z).re := integral_re hb
  rw [potential,← he,one_div,div_eq_inv_mul]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,lR,proj,ratio,log_re,mul_sub,ofReal_mul]

#print axioms analytic_deriv
#print axioms potential_eq
end XXZ.StringsIX.Odd
end
