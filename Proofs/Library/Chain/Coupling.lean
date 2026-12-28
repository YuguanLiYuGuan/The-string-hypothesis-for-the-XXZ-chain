import LinkSlope
import OpSlope
import LeftRead
import Germ

/-! Analyticity in b in operator norm, including at b = 0.
The scalar slopes are Cauchy after domination by a single positive
operator. Interpolation in the fugacity gives joint analyticity. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original

theorem analytic_coupling (Δ w b : ℂ) :
    AnalyticAt ℂ (fun y => oneStep y Δ w) b := by
  suffices hd : Differentiable ℂ (fun y => oneStep y Δ w) from hd.analyticAt _
  intro x
  obtain ⟨C,R,hC,_,hs⟩ := link_slope_bound x Δ w
  have hc : Cauchy (map (stepQuot Δ w x) (𝓝[≠] x)) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have ha : Tendsto (fun a : ℂ => ‖a - x‖) (𝓝[≠] x) (𝓝 0) := by
      simpa using ((show Tendsto (fun a : ℂ => a) (𝓝[≠] x) (𝓝 x) from
        nhdsWithin_le_nhds).sub_const x).norm
    have hb : Tendsto (fun a : ℂ × ℂ =>
        C * (‖a.1 - x‖ + ‖a.2 - x‖) * ‖realStep R 0 0‖)
        ((𝓝[≠] x) ×ˢ (𝓝[≠] x)) (𝓝 0) := by
      simpa [Function.comp_def] using
        (((ha.comp tendsto_fst).add (ha.comp tendsto_snd)).const_mul C).mul_const ‖realStep R 0 0‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hs] with a h
    exact stepQuot_diff Δ w x a.1 a.2 R (by positivity) h
  obtain ⟨d,hd⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr (show
    Tendsto (slope (fun y => oneStep y Δ w) x) (𝓝[≠] x) (𝓝 d) from hd)).differentiableAt

def pairStep (Δ : ℂ) (v : ℂ × ℂ) := oneStep v.1 Δ v.2
def pairLeft (v : ℂ × ℂ) := readBase.comp (pairStep 0 v)

theorem analytic_pair (Δ : ℂ) (v : ℂ × ℂ) : AnalyticAt ℂ (pairStep Δ) v := by
  have he : pairStep Δ = fun u : ℂ × ℂ =>
      ((1 + Complex.exp u.2) / 2) • oneStep u.1 Δ 0 +
      ((1 - Complex.exp u.2) / 2) • oneStep u.1 Δ (Real.pi * Complex.I) :=
    funext fun _ => oneStep_interpolation _ _ _
  rw [he]
  have hu : AnalyticAt ℂ (fun u : ℂ × ℂ => u.2) v := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt v
  have t : AnalyticAt ℂ (fun u : ℂ × ℂ => (1 + Complex.exp u.2)/2) v := (analyticAt_const.add hu.cexp').div_const
  have r : AnalyticAt ℂ (fun u : ℂ × ℂ => (1 - Complex.exp u.2)/2) v := (analyticAt_const.sub hu.cexp').div_const
  have h (w : ℂ) : AnalyticAt ℂ (fun u : ℂ × ℂ => oneStep u.1 Δ w) v :=
    (analytic_coupling Δ w v.1).comp (ContinuousLinearMap.fst ℂ ℂ ℂ |>.analyticAt v)
  exact (t.smul (h 0)).add (r.smul (h (Real.pi * Complex.I)))

theorem analytic_pairLeft (v : ℂ × ℂ) : AnalyticAt ℂ pairLeft v := by
  exact (contDiffAt_const.clm_comp (analytic_pair 0 v).contDiffAt).analyticAt

theorem pair_branch (b Δ z : ℝ) :
    ∃ (t : ℂ × ℂ → ℂ) (P : ℂ × ℂ → H →L[ℂ] H),
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      ∀ᶠ r : ℝ × ℝ in 𝓝 (b,z), t (r.1,r.2) = (lambda r.1 Δ r.2 : ℂ) := by
  obtain ⟨v,ψ,h⟩ := perron_data b Δ z
  obtain ⟨hF⟩ := perron_normalized h
  have ha : (lambda b Δ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
  obtain ⟨t,P,hb,_⟩ := analytic_branch hF ha (analytic_pair Δ (b,z)) rfl
  refine ⟨t,P,hb,?_⟩
  have hc : Continuous (fun r : ℝ × ℝ => ((r.1:ℂ),(r.2:ℂ))) := by fun_prop
  filter_upwards [(hc.tendsto (b,z)).eventually hb.near] with r hr
  exact gap_identifies_lambda _ _ _ hr.1 hr.2

end XXZ.AnnalsGibbs.Original
