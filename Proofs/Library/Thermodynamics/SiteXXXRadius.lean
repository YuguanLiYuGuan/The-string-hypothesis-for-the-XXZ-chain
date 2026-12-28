import XXZ.PhaseFourSiteXXXCycle
import XXZ.FcSitesPermute
import Mathlib.Analysis.Calculus.DSlope

/-! Step 60, isotropic §3. The ordered-site neighbourhood from
the proof of FcComplete can be taken uniformly on the scale of η.
This permits a direct application of paired_physical before taking
the rational limit. -/
noncomputable section
open Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37 Bethe

variable {L M : ℕ}

def both := (𝓝[≠] (0:ℂ)) ×ˢ (𝓝 (0:ℂ))

theorem both_fst : Tendsto Prod.fst both (𝓝[≠] (0:ℂ)) := tendsto_fst
theorem both_snd : Tendsto Prod.snd both (𝓝 (0:ℂ)) := tendsto_snd

theorem sinh_uniform {f : ℂ × ℂ → ℂ} {a : ℂ} (hf : Tendsto f both (𝓝 a)) :
    Tendsto (fun p => sinh (p.1*f p) / sinh p.1) both (𝓝 a) := by
  have h0 : Tendsto (dslope sinh 0) (𝓝 0) (𝓝 1) := by
    have h := (continuousAt_dslope_same.mpr (hasDerivAt_sinh 0).differentiableAt).tendsto
    rwa [dslope_same,(hasDerivAt_sinh 0).deriv,cosh_zero] at h
  have ht := (both_fst.mono_right nhdsWithin_le_nhds).mul hf
  rw [zero_mul] at ht
  have hn := (hf.mul (h0.comp ht)).div ((sinh_linear (hasDerivAt_id' _) rfl).comp both_fst)
    one_ne_zero
  rw [mul_one,div_one] at hn
  apply hn.congr'
  filter_upwards [both_fst.eventually self_mem_nhdsWithin] with p hp
  have hz : p.1 ≠ 0 := hp
  have he : p.1 * f p * dslope sinh 0 (p.1*f p) = sinh (p.1*f p) := by
    simpa only [sub_zero,smul_eq_mul,sinh_zero] using sub_smul_dslope sinh 0 (p.1*f p)
  change f p * dslope sinh 0 (p.1*f p) / (sinh p.1/p.1) = _
  rw [div_div_eq_mul_div,mul_comm _ p.1,←mul_assoc,he]

theorem checked_uniform (M : ℕ) (i j : Fin L) :
    Tendsto (fun p => checkedR M i j p.1 (p.1*p.2)) both (𝓝 1) := by
  have ha : Tendsto (fun p => sinh (p.1*p.2+p.1) / sinh p.1) both (𝓝 1) := by
    have ht := sinh_uniform (both_snd.add_const 1)
    rw [zero_add] at ht
    simpa only [mul_add,mul_one] using ht
  have hb := sinh_uniform both_snd
  apply tendsto_pi_nhds.mpr
  intro s
  apply tendsto_pi_nhds.mpr
  intro t
  rw [←sectorBasis_entry]
  simp only [checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  by_cases h : sectorBits s i = sectorBits s j
  · simp only [ite_eq_left h]
    simpa only [inv_one,one_mul] using
      (ha.inv₀ one_ne_zero).mul (ha.mul (tendsto_const_nhds (x:=basisAmplitude t (sectorBits s))))
  simp only [ite_eq_right h]
  simpa only [inv_one,one_mul,zero_mul,zero_add] using
    (ha.inv₀ one_ne_zero).mul ((hb.mul
      (tendsto_const_nhds (x:=basisAmplitude t (sectorBits s ∘ Equiv.swap i j)))).add
      (tendsto_const_nhds (x:=basisAmplitude t (sectorBits s))))

theorem swap_radius (L M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), SwapRadius L M z (r*‖z‖) := by
  have h : ∀ᶠ p in both, ∀ i j : Fin L, IsUnit (checkedR M i j p.1 (p.1*p.2)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := (continuous_id.matrix_det.tendsto _).comp (checked_uniform M i j)
    filter_upwards [ht.eventually_ne (by simp : (1:Matrix (Sector L M) (Sector L M) ℂ).det ≠ 0)]
      with p hp
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [hU,self_mem_nhdsWithin] with z hz hn i j w hw
  have hz' : z ≠ 0 := hn
  have hv : w/z ∈ V := hb (by
    rw [Metric.mem_ball,dist_zero_right,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hz')]
    linarith)
  have he := hUV (show (z,w/z) ∈ U ×ˢ V from ⟨hz,hv⟩) i j
  change IsUnit (checkedR M i j z (z*(w/z))) at he
  rwa [mul_div_cancel₀ _ hz'] at he

theorem small_shifts (M : ℕ) (L : ℕ) :
    ∀ᶠ θ : Fin L → ℂ in 𝓝 0, ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ∃ r, SwapRadius L M z r ∧ SmallSites r (shifts θ z) := by
  obtain ⟨r,hr,h⟩ := swap_radius L M
  have hs : ∀ᶠ θ : Fin L → ℂ in 𝓝 0, ∀ i, ‖θ i‖ < r := by
    apply eventually_all.mpr
    exact fun i => (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using hr)
  filter_upwards [hs] with θ hθ
  have ht (i) : Tendsto (fun z => shifts θ z i / z) (𝓝[≠] (0:ℂ)) (𝓝 (θ i)) := by
    apply (shift (θ:=θ) i).2.tendsto_slope.congr'
    filter_upwards with z
    rw [slope_def_field,(shift i).1,sub_zero,sub_zero]
  filter_upwards [h,self_mem_nhdsWithin,eventually_all.mpr fun i =>
    (ht i).norm.eventually (gt_mem_nhds (hθ i))] with z hz hn hw
  refine ⟨_,hz,fun i => ?_⟩
  have he : ‖shifts θ z i / z‖ < r := hw i
  rwa [norm_div,div_lt_iff₀ (norm_pos_iff.mpr (show z ≠ 0 from hn))] at he

end XXZ.Step61.Site.XXX

end
