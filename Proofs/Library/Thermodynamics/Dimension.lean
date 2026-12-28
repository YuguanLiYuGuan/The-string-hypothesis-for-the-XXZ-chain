import XXZ.PhaseFourBallLower

/-! Step 70, local dimension in the Δ coordinate. No uniqueness of the
subsequential limit or of the limit of M/(D n²) is assumed. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology
namespace XXZ.Step70.Poisson
open Arithmetic Angles

lemma log_scale_div : Tendsto (fun r => log (scale r) / log r) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_pow_log_div_mul_add_atTop (-1) 1 1 (by norm_num)).comp large
  simpa [Function.comp_def,scale] using ht

lemma log_const_div (c : ℝ) :
    Tendsto (fun r => c / log r) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_pow_log_div_mul_add_atTop (-1) 1 0 (by norm_num)).comp large
  simpa [Function.comp_def,scale,div_eq_mul_inv] using ht.const_mul c

lemma dimension {m : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), a*r/scale r^3 ≤ m r ∧ m r ≤ b*r*scale r) :
    Tendsto (fun r => log (m r)/log r) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun r => log a/log r+1-3*(log (scale r)/log r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((log_const_div (log a)).add (tendsto_const_nhds (x:= (1:ℝ)))).sub
      (log_scale_div.const_mul 3)
  have hl : Tendsto (fun r => log b/log r+1+log (scale r)/log r) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((log_const_div (log b)).add (tendsto_const_nhds (x:= (1:ℝ)))).add log_scale_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hh,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with r hr h h1
    have hp : 0 < r := hr
    have hlog := log_neg hp h1
    have hs : 0 < scale r := by unfold scale;linarith
    have he := log_le_log ((show 0 < a*r/scale r^3 by positivity).trans_le h.1) h.2
    rw [log_mul (by positivity) hs.ne',log_mul hb.ne' hp.ne'] at he
    rw [le_div_iff_of_neg hlog,add_mul,add_mul,div_mul_cancel₀ _ hlog.ne,
      div_mul_cancel₀ _ hlog.ne]
    linarith
  · filter_upwards [self_mem_nhdsWithin,hh,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with r hr h h1
    have hp : 0 < r := hr
    have hlog := log_neg hp h1
    have hs : 0 < scale r := by unfold scale;linarith
    have he := log_le_log (by positivity) h.1
    rw [log_div (by positivity) (by positivity),log_mul ha.ne' hp.ne',log_pow] at he
    push_cast at he
    rw [div_le_iff_of_neg hlog,sub_mul,add_mul,div_mul_cancel₀ _ hlog.ne,
      mul_assoc,div_mul_cancel₀ _ hlog.ne]
    linarith

theorem local_dimension_G (ht : ThermalLimit G) {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hx := point_mem ha
  have he : angleOf (point a)*a.den = (a.num.natAbs:ℝ) := by
    rw [angleOf_point (Ioo_subset_Icc_self ha)]
    have h : (a:ℝ) * a.den = (a.num:ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast a.den_ne_zero)]
    have hp : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
    simpa only [Nat.cast_natAbs, Int.cast_abs,abs_of_pos (mul_pos ha.1 hp)] using congrArg abs h
  obtain ⟨c,hc,hl⟩ := lower_limits ht hx a.pos he a.reduced
  obtain ⟨C,hC,hu⟩ := ball_all_limits ht hx
  apply dimension (m:=fun r => (μ:Measure ℂ).real (ball (point a:ℂ) r)) hc hC
  filter_upwards [hl,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with r hr hp h1
  exact ⟨hr j hj μ hw,hu j hj μ hw r ⟨hp,h1⟩⟩

end XXZ.Step70.Poisson
