import XXZ.PhaseFourPoissonBound
import XXZ.PhaseFourPoissonRoof
import XXZ.PhaseFourPoissonFinite

/-! Upper small-ball estimate in step 70 (6), with constants independent
of the subsequence. The finite statement is eventual for each fixed radius. -/
noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Poisson
open Arithmetic Angles

theorem finite_mean (hl : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ y ∈ Ioc (0:ℝ) 1, ∀ᶠ k : ℕ in atTop,
      mean (diff (k+2) x y) ≤ C*y*(1-log y) := by
  obtain ⟨K,hK,hv⟩ := finite_majorant hl hx
  refine ⟨1+2*K,by positivity,?_⟩
  intro y hy
  obtain ⟨hF,hR⟩ := roof_integrable hy.1
  have ht := (tendsto_add_atTop_nat 2).eventually (hv y hy.1)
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

theorem ball_eventually (hl : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ y ∈ Ioc (0:ℝ) 1, ∀ᶠ k in atTop,
      (jointLaw k : Measure ℂ).real (ball (x:ℂ) y) ≤ C*y*(1-log y) := by
  obtain ⟨K,hK,hv⟩ := finite_mean hl hx
  have h2 := log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨(K)/(log 2/2),by positivity,?_⟩
  intro y hy
  filter_upwards [hv y hy] with k hk
  have hb := (bound_finite k x hy.1).2
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (log 2/2)]
  exact hb.trans hk

theorem ball_all_limits (hl : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ μ : ProbabilityMeasure ℂ,
      Tendsto (jointLaw ∘ j) atTop (𝓝 μ) → ∀ y ∈ Ioc (0:ℝ) 1,
      (μ:Measure ℂ).real (ball (x:ℂ) y) ≤ C*y*(1-log y) := by
  obtain ⟨C,hC,hv⟩ := ball_eventually hl hx
  refine ⟨C,hC,?_⟩
  intro j hj μ hw y hy
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
    (isOpen_ball (x:=(x:ℂ)) (ε:=y))
  have he : ∀ᶠ i in atTop, ((jointLaw ∘ j) i : Measure ℂ) (ball (x:ℂ) y) ≤
      ENNReal.ofReal (C*y*(1-log y)) := by
    filter_upwards [hj.eventually (hv y hy)] with i hi
    rw [←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hi
  have hle := ht.trans ((liminf_le_liminf he).trans_eq (liminf_const _))
  have hp : 0 ≤ C*y*(1-log y) := mul_nonneg (mul_pos hC hy.1).le
    (by linarith [log_nonpos hy.1.le hy.2])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hp)

end XXZ.Step70.Poisson

