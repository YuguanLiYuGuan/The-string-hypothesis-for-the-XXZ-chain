import XXZ.PhaseFourSiteLightSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Step 69 §7. Convergence on the middle line, a differentiable
majorant and uniform continuity of the derivatives determine the
normal derivative there. Only an eventual upper estimate away
from zero is used. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single

def UpperLimit (f : ℕ → ℝ) (x : ℝ) := ∀ b, x < b → ∀ᶠ n in atTop, f n ≤ b

theorem UpperLimit.of_tendsto {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    UpperLimit f x := fun _ hb => (h.eventually (gt_mem_nhds hb)).mono fun _ he => he.le

theorem upper_log {f : ℕ → ℂ} {x : ℝ} (hx : 0 < x)
    (hn : ∀ᶠ n in atTop, f n ≠ 0)
    (h : ∀ q : ℚ, x < q → ∀ᶠ n in atTop, ‖f n‖ ≤ (q:ℝ)^(2*n)) :
    UpperLimit (fun n => log ‖f n‖ / (2*n)) (log x) := by
  intro b hb
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((log_lt_iff_lt_exp hx).mp hb)
  have hp := hx.trans hq
  filter_upwards [hn,h q hq,eventually_gt_atTop (0:ℕ)] with n h₀ h₁ hn'
  have he := log_le_log (norm_pos_iff.mpr h₀) h₁
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)),mul_comm b]
  exact he.trans (mul_le_mul_of_nonneg_left ((log_lt_iff_lt_exp hp).mpr hq').le (by positivity))

theorem derivative_control {F : ℕ → ℝ → ℝ} {G : ℕ → ℝ} {A : ℝ → ℝ} {D : ℝ}
    (hd : HasDerivAt A D 0) (h₀ : Tendsto (fun n => F n 0) atTop (𝓝 (A 0)))
    (h₁ : ∀ᶠ y in 𝓝 0, UpperLimit (fun n => F n y) (A y))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y : ℝ, |y| < r →
      DifferentiableAt ℝ (F n) y ∧ |deriv (F n) y - G n| < ε) :
    Tendsto G atTop (𝓝 D) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by positivity
  obtain ⟨r,hr,hb⟩ := hc _ he
  have hs := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd) _ he
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨b,hb',hh'⟩ := Metric.mem_nhds_iff.mp h₁
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hr (lt_min ha hb'))
  simp only [lt_min_iff] at hy'
  obtain ⟨hyr,hya,hyb⟩ := hy'
  have hp : y ∈ ball (0:ℝ) a := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy];exact hya
  have hm : -y ∈ ball (0:ℝ) a := by simpa [mem_ball,Real.dist_eq] using hp
  have hd₁ := hh (a:=y) ⟨hp,hy.ne'⟩
  have hd₂ := hh (a:=-y) ⟨hm,neg_ne_zero.mpr hy.ne'⟩
  change dist (_root_.slope A 0 y) D < ε/4 at hd₁
  change dist (_root_.slope A 0 (-y)) D < ε/4 at hd₂
  rw [slope_def_field,sub_zero,Real.dist_eq,abs_lt] at hd₁ hd₂
  have hv₁ : A y-A 0 < (D+ε/4)*y := (div_lt_iff₀ hy).mp (by linarith)
  have hv₂ : A (-y)-A 0 < (-D+ε/4)*y := (div_lt_iff₀ hy).mp (by
    rw [div_neg] at hd₂;linarith)
  have hu : y ∈ ball (0:ℝ) b := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy];exact hyb
  have hPos : UpperLimit (fun n => F n y) (A y) := hh' hu
  have hNeg : UpperLimit (fun n => F n (-y)) (A (-y)) := hh' (by simpa [mem_ball,Real.dist_eq] using hu)
  have hw : 0<ε/4*y := by positivity
  filter_upwards [hb,h₀.eventually (lt_mem_nhds (sub_lt_self (A 0) hw)),
    hPos _ (lt_add_of_pos_right (A y) hw),hNeg _ (lt_add_of_pos_right (A (-y)) hw)] with n hn h₀' hp' hm'
  have hd' : DifferentiableOn ℝ (F n) (Icc (-y) y) :=
    fun z hz => (hn z (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)).1.differentiableWithinAt
  have hmid : -(y:ℝ) < 0 := neg_lt_zero.mpr hy
  have hdPos := hd'.mono (Icc_subset_Icc hmid.le (le_refl _))
  have hdNeg := hd'.mono (Icc_subset_Icc (le_refl _) hy.le)
  obtain ⟨p,hp₁,hp₂⟩ := exists_deriv_eq_slope (F n) hy hdPos.continuousOn (hdPos.mono Ioo_subset_Icc_self)
  obtain ⟨m,hm₁,hm₂⟩ := exists_deriv_eq_slope (F n) hmid hdNeg.continuousOn (hdNeg.mono Ioo_subset_Icc_self)
  have hp₃ := (hn p (by rw [abs_of_pos hp₁.1];exact hp₁.2.trans hyr)).2
  have hm₃ := (hn m (by rw [abs_of_neg hm₁.2];linarith [hm₁.1])).2
  rw [hp₂,sub_zero,abs_lt] at hp₃
  rw [hm₂,zero_sub,neg_neg,abs_lt] at hm₃
  have hvPos := (div_lt_iff₀ hy).mpr (show F n y - F n 0 < (D+3*(ε/4))*y by linarith)
  have hvNeg := (lt_div_iff₀ hy).mpr (show (D-3*(ε/4))*y < F n 0 - F n (-y) by linarith)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end XXZ.Step70.Fusion.Band.Single
end


