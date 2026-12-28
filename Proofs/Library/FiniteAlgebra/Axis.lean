import Mathlib.MeasureTheory.Measure.Support
import XXZ.PhaseThreeImproved
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Step 67 axis §2. Cauchy's mean value theorem for log(cosh v-c)
and v² gives the strict comparison in (5) without integration. -/
noncomputable section
open Real Set
namespace XXZ.Arithmetic.Axis

def ratio (c v : ℝ) := sinh v / (v * (cosh v-c))
def p (c h x : ℝ) (j : ℕ) :=
  (log (cosh (j*h+x)-c) - log (cosh (j*h-x)-c))/2

variable {c h x : ℝ}

theorem den_pos (hc : c ≤ 1) {v : ℝ} (hv : 0 < v) : 0 < cosh v - c :=
  sub_pos.mpr (hc.trans_lt (one_lt_cosh.mpr hv.ne'))

theorem ratio_anti (h₁ : -1 ≤ c) (h₂ : c ≤ 1) :
    StrictAntiOn (ratio c) (Ioi (0:ℝ)) := by
  have hp (v : ℝ) (hv : 0 < v) := (hasDerivAt_sinh v).div
    ((hasDerivAt_id' v).mul ((hasDerivAt_cosh v).sub_const c)) (mul_pos hv (den_pos h₂ hv)).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun v hv => (hp v hv).continuousAt.continuousWithinAt
  intro v hv
  have h : 0 < v := interior_subset hv
  change deriv (fun t => sinh t / (t * (cosh t-c))) v < 0
  erw [(hp v h).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos h (den_pos h₂ h)))
  have hlt := mul_lt_mul_of_pos_right (self_lt_sinh_iff.mpr h) (den_pos h₂ h)
  have hle : 0 ≤ v * ((1+c)*(cosh v-1)) :=
    mul_nonneg h.le (mul_nonneg (by linarith) (sub_nonneg.mpr (one_le_cosh _)))
  simp only [Pi.mul_apply]
  linarith only [hlt,hle,congrArg (fun y => v*y) (cosh_sq_sub_sinh_sq v)]

theorem mean (hc : c ≤ 1) (hx : 0 < x) (hh : x < h) :
    ∃ u ∈ Ioo (h-x) (h+x),
      (log (cosh (h+x)-c) - log (cosh (h-x)-c))/2 = h*x*ratio c u := by
  have hd (v : ℝ) (hv : 0<v) : HasDerivAt (fun z => log (cosh z-c))
      (sinh v / (cosh v-c)) v :=
    ((hasDerivAt_cosh v).sub_const c).log (den_pos hc hv).ne'
  have hp (v : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*v) v := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' v).pow 2
  obtain ⟨u,hu,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun v => log (cosh v-c)) (fun v => sinh v/(cosh v-c))
    (show h-x<h+x by linarith)
    (fun v hv => (hd v ((sub_pos.mpr hh).trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => hd v ((sub_pos.mpr hh).trans hv.1))
    (fun v => v^2) (fun v => 2*v) (by fun_prop) (fun v _ => hp v)
  refine ⟨u,hu,?_⟩
  have hu' := (sub_pos.mpr hh).trans hu.1
  have hn := den_pos hc hu'
  unfold ratio
  field_simp at he ⊢
  linarith only [he]

theorem compare (h₁ : -1 ≤ c) (h₂ : c ≤ 1) (hx : 0 < x) (hh : x<h)
    (j : ℕ) (hj : 0 < j) :
    0 < ((j:ℝ)+2)*p c h x j - j*p c h x (j+2) := by
  have hh' : 0<h := hx.trans hh
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hjh := hh.trans_le (le_mul_of_one_le_left hh'.le hj')
  have hjh' : x < ((j:ℝ)+2)*h := by linarith
  obtain ⟨v,hv,he⟩ := mean h₂ hx hjh
  obtain ⟨w,hw,hf⟩ := mean h₂ hx hjh'
  have hr := ratio_anti h₁ h₂ ((sub_pos.mpr hjh).trans hv.1)
    ((sub_pos.mpr hjh').trans hw.1)
    (hv.2.trans ((show (j:ℝ)*h+x < (j+2)*h-x by linarith).trans hw.1))
  unfold p
  push_cast
  rw [he,hf]
  convert mul_pos (show 0 < (j:ℝ)*(j+2)*h*x by positivity) (sub_pos.mpr hr) using 1
  ring

theorem circles (h₁ : -1 ≤ c) (h₂ : c ≤ 1) (hh : 0 < h) (j : ℕ) (hj : 0 < j) :
    0 < ((j:ℝ)+2)*p c h (h/3) j - j*p c h (h/3) (j+2) ∧
    0 < ((j:ℝ)+2)*p c h (h-h/3) j - j*p c h (h-h/3) (j+2) ∧
    exp (-h)*exp (2*(h/3)) < 1 := by
  refine ⟨compare h₁ h₂ (by linarith) (by linarith) _ hj,
    compare h₁ h₂ (by linarith) (by linarith) _ hj,?_⟩
  rw [←exp_add,exp_lt_one_iff]
  linarith

end XXZ.Arithmetic.Axis


open MeasureTheory Filter
open scoped Topology ENNReal
namespace XXZ.Arithmetic

/-- The only locations needed by Step 67 axis §2. Each open set may
depend on the exterior real point, but is fixed as the chain grows. -/
def AxisExclusion : Prop :=
  ∀ z : ℂ, z.im = 0 → 1 < ‖z‖ → ∃ G : Set ℂ, IsOpen G ∧ z ∈ G ∧
    Tendsto (fun n => (jointLaw n : Measure ℂ) G) atTop (𝓝 0)

theorem away_of_axis (hr : RadiusBound) (hex : AxisExclusion) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ (jointLaw n : Measure ℂ).real {z | ε < |z.im|} := by
  apply away_of_no_real (of_radius hr).ae_bound
  intro j hj μ hw hreal
  have ht : Tendsto (fun k => j k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (j k) 2) hj
  have d := (limit_of_radius hr hj hw).rootLimit
  obtain ⟨R,hR,hg⟩ := green_of_limit d (ht.eventually green_improved)
  have hzero : ∀ᵐ z ∂(μ : Measure ℂ), greenCap R hR z = 0 := by
    filter_upwards [hreal,(μ : Measure ℂ).support_mem_ae] with z hz hsup
    have h₁ : ‖z‖ ≤ 1 := by
      by_contra! h
      obtain ⟨G,hop,hz',hd⟩ := hex z hz h
      have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hop
      have hh : (μ : Measure ℂ) G ≤ 0 := hl.trans_eq (hd.comp hj).liminf_eq
      exact ((Measure.mem_support_iff_forall _).mp hsup G (hop.mem_nhds hz')).not_ge hh
    have hs := green_im ((real_mem_S₀ hz).mpr h₁)
    rw [hz,abs_zero,mul_zero] at hs
    change min (R+1) (green z) = 0
    rw [show green z = 0 by nlinarith,min_eq_right (by linarith)]
  have hv : (∫ z, greenCap R hR z ∂(μ : Measure ℂ)) = 0 :=
    (integral_congr_ae hzero).trans (integral_zero _ _)
  rw [hv] at hg
  norm_num at hg

end XXZ.Arithmetic

