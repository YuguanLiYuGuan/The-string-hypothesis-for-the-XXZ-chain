import XXZ.PhaseFourScale
import XXZ.PhaseFourTwoScales
import XXZ.PhaseFourPoissonMass

/-! A finite-chain lower bound for fixed small balls at rational angles,
uniform in the weak limit. The order in which the two limits are taken matters. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Poisson
open Arithmetic Angles

theorem lower_finite (ht : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {p s : ℕ} (hs : 0 < s) (he : angleOf x * s = p) (hr : Nat.Coprime p s) :
    ∃ a > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
      a*r/scale r^3 ≤ (jointLaw k : Measure ℂ).real (ball (x:ℂ) r) := by
  obtain ⟨c,hc,hj⟩ := finite_jump ht hx hs he hr
  obtain ⟨C,hC,hb⟩ := finite_mean ht hx
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num)), small_limit.eventually hj,
    large.eventually (eventually_ge_atTop (28*C/c))] with r hp hu hbh hlarge
  have hi : r ∈ Ioc (0:ℝ) 1 := ⟨hp,hu⟩
  obtain ⟨_,ht,hts,hsr⟩ := sizes hi
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hbh, hb r hi,
    hb (tiny r) ⟨ht,hts.trans (hsr.trans hu)⟩] with k hk hk₁ hk₂
  refine final_bound hc hC measureReal_nonneg hi hlarge ?_
  apply le_trans hk
  apply (finite_estimate k x ht hts hi.1).trans
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hk₂ (by norm_num))
    (mul_le_mul_of_nonneg_left hk₁ (by positivity))) _

theorem lower_limits (ht : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {p s : ℕ} (hs : 0 < s) (he : angleOf x * s = p) (hr : Nat.Coprime p s) :
    ∃ a > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      ∀ μ : ProbabilityMeasure ℂ, Tendsto (jointLaw ∘ j) atTop (𝓝 μ) →
      a*r/scale r^3 ≤ (μ:Measure ℂ).real (ball (x:ℂ) r) := by
  obtain ⟨c,hc,hj⟩ := lower_finite ht hx hs he hr
  have hp : Tendsto (fun r : ℝ => r/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ))
        (s:=Ioi 0))).div_const 2)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact half_pos (show 0 < r from hr)
  refine ⟨c/16,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, hp.eventually hj,
    large.eventually (eventually_ge_atTop 1)] with r hr h h1
  intro j ht μ hw
  have hr' : 0 < r := hr
  have hR := zero_lt_one.trans_le h1
  have hlog : scale (r/2) = scale r + log 2 := by
    unfold scale; rw [log_div hr'.ne' (by norm_num)];ring
  have hcap : c/16*r/scale r^3 ≤ c*(r/2)/scale (r/2)^3 := by
    have hh : scale (r/2) ≤ 2*scale r := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hh' : 0 < scale (r/2) := by
      rw [hlog];exact add_pos_of_pos_of_nonneg hR (log_nonneg (by norm_num))
    calc c/16*r/scale r^3 = c*(r/2)/(2*scale r)^3 := by ring
         _ ≤ _ := by gcongr
  have hv : ENNReal.ofReal (c/16*r/scale r^3) ≤
      (μ:Measure ℂ) (closedBall (x:ℂ) (r/2)) := by
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw
      isClosed_closedBall)
    refine le_limsup_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [ht.eventually h] with i hi
    exact le_trans ((ENNReal.ofReal_le_ofReal (hcap.trans hi)).trans_eq
      (ofReal_measureReal (measure_ne_top _ _))) (measure_mono ball_subset_closedBall)
  have hh := hv.trans (measure_mono (closedBall_subset_ball (half_lt_self hr')))
  exact (ENNReal.toReal_ofReal (by positivity : 0 ≤ c/16*r/scale r^3)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hh)

end XXZ.Step70.Poisson
