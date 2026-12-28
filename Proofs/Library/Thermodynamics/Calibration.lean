import XXZ.PhaseFourRayPhysical

/-! Free point calibration from a one-sided arithmetic bound.
The bound from the other side follows by integration at the origin.
The normalization Near.W is D n², and not the degree of the polynomial. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic Angles Step65.Ray
variable {b : ℕ → ℝ}

def Constants (b : ℕ → ℝ) : Prop := ∀ᶠ n in atTop,
  ∀ a ∈ Ioo (0:ℝ) 1, Irrational a → normalized n a = Gfinite n a + b n

theorem upper_constant (hc : Constants b) (h : TypicalJ)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, b n < ε := by
  by_contra hn
  obtain ⟨j,hj,hb⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n : ℕ in atTop, ε ≤ b (n+2) from by
      by_contra h'
      have ht : ∀ᶠ n in atTop, b (n+2) < ε := by simpa [Filter.Frequently] using h'
      obtain ⟨k,hk⟩ := eventually_atTop.mp ht
      exact hn (eventually_atTop.mpr ⟨k+2,fun n hnk => by
        simpa only [Nat.sub_add_cancel (show 2≤n by omega)] using hk (n-2) (by omega)⟩))
  have hm (k : ℕ) : density (j k+2) ∈ Icc (1/8:ℝ) 8 := density_mem (by omega)
  obtain ⟨q,hq,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hm
  have hp : 0 < q := lt_of_lt_of_le (by norm_num) hq.1
  obtain ⟨μ,ξ,hξ,hw⟩ := Near.jointLaw_subsequence (j ∘ ψ)
  have hd := hj.tendsto_atTop.comp (hψ.tendsto_atTop.comp hξ.tendsto_atTop)
  let u := fun k => j (ψ (ξ k))+2
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ 2) hd
  have hr := (all_limits hd hw).rootLimit
  have hnone := fun k => xxzPoly_noReal (u k)
  obtain ⟨x,hx,hg,φ,hφ,v,hv⟩ := anchor hr hnone good_ae
  have hu' := hu.comp hφ.tendsto_atTop
  have ht' := (ht.comp hξ.tendsto_atTop).comp hφ.tendsto_atTop
  have hc' : ∀ᶠ n in atTop, calibrated n :=
    hc.mono fun n hn => ⟨b n,hn⟩
  have hk := transfer (pair_limit hc' h) hu' ht' hx hg hv
  have hs : q*v + ε ≤ G (angleOf x) := by
    have hh := ht'.mul (hv.sub (at_origin.comp hu'))
    rw [sub_zero] at hh
    apply le_of_tendsto_of_tendsto (hh.add_const ε) ((point_limit h hx hg).comp hu')
    filter_upwards [hu'.eventually hc,hu'.eventually (eventually_ge_atTop 2)]
      with i hi hi'
    have hx' := hi _ (angleOf_mem hx) (hg hx).1
    rw [Gfinite,point_angleOf (Ioo_subset_Icc_self hx)] at hx'
    change density (u (φ i)) * (V (u (φ i)) x - V (u (φ i)) 0) + ε ≤
      normalized (u (φ i)) (angleOf x)
    change 2 ≤ u (φ i) at hi'
    change normalized (u (φ i)) (angleOf x) = traceValue (u (φ i)) x + b (u (φ i)) at hx'
    rw [←traceValue_eq hi',hx']
    exact add_le_add_right (hb _) _
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hz := (lower_integral hr hnone (x:=0) (at_origin.comp hu)).2.2
  let H := fun y => (G (angleOf y) + (q*v-G (angleOf x)))/q
  have ha : ContinuousAt H 0 :=
    (((continuousOn_G.continuousAt (isOpen_Ioo.mem_nhds (angleOf_mem h0))).comp
      (show ContinuousAt angleOf 0 from (continuous_arccos.div_const _).continuousAt)).add
        continuousAt_const).div_const _
  have hupp := upper (all_limits (hd.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop)).rootLimit
    (fun i => hnone (φ i)) good_ae ha ((isOpen_Ioo.eventually_mem h0).mono hk)
  have hupp' := (le_div_iff₀ hp).mp (hz.trans hupp)
  have he' : angleOf 0 = 1/2 := by rw [angleOf,arccos_zero];field_simp
  rw [he',G_half] at hupp'
  linarith

theorem constant_limit (hc : Constants b) (h : TypicalJ)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε < b n) :
    Tendsto b atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [lo ε he,upper_constant hc h he] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨hn,hn'⟩

end XXZ.Step70.Relative
