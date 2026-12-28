import XXZ.PhaseFourTypicalJump
import XXZ.PhaseFourTypicalNear
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Typical
open Arithmetic Angles Relative Poisson

theorem near_mean (hl : TypicalJ) {z : ℝ} (hx : z ∈ Ioo (-1:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 z, Good x → ∀ y ∈ Ioc (0:ℝ) 1, ∀ᶠ k : ℕ in atTop,
      mean (diff (k+2) x y) ≤ C*y*(1-log y) := by
  obtain ⟨K,hK,hv⟩ := majorant hl hx
  refine ⟨1+2*K,by positivity,?_⟩
  filter_upwards [hv] with x ht₀ hg y hy
  obtain ⟨hF,hR⟩ := roof_integrable hy.1
  have ht := (tendsto_add_atTop_nat 2).eventually (ht₀ hg y hy.1)
  filter_upwards [ht] with k hk
  obtain ⟨hf,_⟩ := bound_finite k x hy.1
  have hu : mean (diff (k+2) x y) ≤ mean (fun t => y + K*roof y t) := by
    refine mean_le hf ((integrable_const _).add (hF.const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,Measure.ae_ne arc π] with t h1 h
    exact (hk (y*shift t)).trans (by gcongr; exact shift_control hy.1 h1 h)
  rw [mean_add (integrable_const _) (hF.const_mul _),mean_const,mean_smul,hR] at hu
  have hlog := log_nonpos hy.1.le hy.2
  have hh : (1+y)*log (1+y) ≤ 2*y :=
    mul_le_mul (by linarith [hy.2]) (by linarith [log_le_sub_one_of_pos (show 0 < 1+y by linarith [hy.1])]) (log_nonneg (by linarith [hy.1])) (by norm_num)
  have hh' : (1+y)*log (1+y)-y*log y ≤ 2*y*(1-log y) := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy.1.le hlog]
  linarith only [hu,mul_le_mul_of_nonneg_left hh' hK.le,
    mul_nonpos_of_nonneg_of_nonpos hy.1.le hlog]

theorem upper_ball (hl : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
      (jointLaw k : Measure ℂ).real (ball (x:ℂ) y) ≤ C*y*(1-log y) := by
  obtain ⟨K,hK,hv⟩ := near_mean hl hx
  have h2 := log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨(2*K)/(log 2/2),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (show (0:ℝ)<1/2 by positivity))] with y hp hq
  have hy : 0 < y := hp
  have he : ∀ᶠ t in 𝓝 x, Good t → Good (t+0) → Good (t-0) →
      dist t x < y ∧ ∀ᶠ k : ℕ in atTop,
        mean (diff (k+2) t (2*y)) ≤ K*(2*y)*(1-log (2*y)) := by
    filter_upwards [hv,ball_mem_nhds x hy] with t h ht hg _ _
    exact ⟨ht,h hg _ ⟨by positivity,by linarith⟩⟩
  obtain ⟨t,ht,h⟩ := pick he
  have hsub : ball (x:ℂ) y ⊆ ball (t:ℂ) (2*y) := by
    intro z hz
    have hh : dist (x:ℂ) t < y := by rw [Complex.isometry_ofReal.dist_eq,dist_comm];exact ht
    exact show dist z (t:ℂ) < 2*y by linarith [mem_ball.mp hz,dist_triangle z (x:ℂ) (t:ℂ)]
  filter_upwards [h] with k hk
  have hb := (bound_finite k t (show 0 < 2*y by positivity)).2
  refine (measureReal_mono hsub).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (log 2/2)]
  refine hb.trans (hk.trans ?_)
  have hh := log_le_log hy (show y ≤ 2*y by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ K*(2*y) by positivity)]

end XXZ.Step70.Typical
end
