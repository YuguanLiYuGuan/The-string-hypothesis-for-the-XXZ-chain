import XXZ.PhaseFourScale
import XXZ.PhaseFourTwoScales
import XXZ.PhaseFourTypicalMean

/-! A finite-chain lower bound for fixed small balls at rational angles,
uniform in the weak limit. The order in which the two limits are taken matters. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Typical
open Arithmetic Angles Relative Poisson

theorem lower_finite (ht : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {p s : ℕ} (hs : 0 < s) (he : angleOf x * s = p) (hr : Nat.Coprime p s) :
    ∃ a > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
      a*r/scale r^3 ≤ (jointLaw k : Measure ℂ).real (ball (x:ℂ) (2*r)) := by
  obtain ⟨c,hc,hj⟩ := near_jump ht hx hs he hr
  obtain ⟨C,hC,hb⟩ := near_mean ht hx
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num)), small_limit.eventually hj,
    large.eventually (eventually_ge_atTop (28*C/c))] with r hp hu hbh hlarge
  have hi : r ∈ Ioc (0:ℝ) 1 := ⟨hp,hu⟩
  obtain ⟨_,ht,hts,hsr⟩ := sizes hi
  have hh : ∀ᶠ y in 𝓝 x, Good y → Good (y + small r) → Good (y - small r) →
      dist y x < r ∧
      (∀ᶠ n in atTop, c*small r ≤ second (V n) y (small r)) ∧
      ∀ w ∈ Ioc (0:ℝ) 1, ∀ᶠ k : ℕ in atTop, mean (diff (k+2) y w) ≤ C*w*(1-log w) := by
    filter_upwards [hbh,hb,ball_mem_nhds x hi.1] with y h1 h2 h3 hg hgp hgm
    exact ⟨h3,h1 hg hgp hgm,h2 hg⟩
  obtain ⟨y,hh,hj₀,hm⟩ := pick hh
  have hsub : ball (y:ℂ) r ⊆ ball (x:ℂ) (2*r) := by
    intro z hz
    have he' : dist (y:ℂ) x < r := by rw [Complex.isometry_ofReal.dist_eq];exact hh
    exact show dist z (x:ℂ) < 2*r by linarith [mem_ball.mp hz,dist_triangle z (y:ℂ) (x:ℂ)]
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hj₀, hm r hi,
    hm (tiny r) ⟨ht,hts.trans (hsr.trans hu)⟩] with k hk hk₁ hk₂
  refine le_trans ?_ (measureReal_mono hsub)
  refine final_bound hc hC measureReal_nonneg hi hlarge ?_
  apply le_trans hk
  apply (finite_estimate k y ht hts hi.1).trans
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hk₂ (by norm_num))
    (mul_le_mul_of_nonneg_left hk₁ (by positivity))) _

theorem lower_limits (ht : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {p s : ℕ} (hs : 0 < s) (he : angleOf x * s = p) (hr : Nat.Coprime p s) :
    ∃ a > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      ∀ μ : ProbabilityMeasure ℂ, Tendsto (jointLaw ∘ j) atTop (𝓝 μ) →
      a*r/scale r^3 ≤ (μ:Measure ℂ).real (ball (x:ℂ) r) := by
  obtain ⟨c,hc,hj⟩ := Typical.lower_finite ht hx hs he hr
  have hp : Tendsto (fun r : ℝ => r/4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ))
        (s:=Ioi 0))).div_const 4)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos (show 0 < r from hr) (by norm_num : (0:ℝ)<4)
  refine ⟨c/256,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, hp.eventually hj,
    large.eventually (eventually_ge_atTop 1)] with r hr h h1
  intro j ht μ hw
  have hr' : 0 < r := hr
  have hR := zero_lt_one.trans_le h1
  have hlog : scale (r/4) = scale r + log 4 := by
    unfold scale; rw [log_div hr'.ne' (by norm_num)];ring
  have hcap : c/256*r/scale r^3 ≤ c*(r/4)/scale (r/4)^3 := by
    have hh : scale (r/4) ≤ 4*scale r := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have hh' : 0 < scale (r/4) := by
      rw [hlog];exact add_pos_of_pos_of_nonneg hR (log_nonneg (by norm_num))
    calc c/256*r/scale r^3 = c*(r/4)/(4*scale r)^3 := by ring
         _ ≤ _ := by gcongr
  have hv : ENNReal.ofReal (c/256*r/scale r^3) ≤
      (μ:Measure ℂ) (closedBall (x:ℂ) (2*(r/4))) := by
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw
      isClosed_closedBall)
    refine le_limsup_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [ht.eventually h] with i hi
    exact le_trans ((ENNReal.ofReal_le_ofReal (hcap.trans hi)).trans_eq
      (ofReal_measureReal (measure_ne_top _ _))) (measure_mono ball_subset_closedBall)
  have hh := hv.trans (measure_mono (closedBall_subset_ball (show 2*(r/4) < r by linarith)))
  exact (ENNReal.toReal_ofReal (by positivity : 0 ≤ c/256*r/scale r^3)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hh)

end XXZ.Step70.Typical



