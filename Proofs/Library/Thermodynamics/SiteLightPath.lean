import XXZ.PhaseFourSiteLightGradient

/-! Step 70 fusion §1.1. Recover the logarithmic modulus from
the locally uniform convergence of both derivative components,
using straight segments. The endpoint is allowed to move in the
interior of the strip. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {V : ℕ → ℂ → ℝ} {G : ℕ → ℂ → ℂ} {v : ℂ → ℝ} {g : ℂ → ℂ}
  {S K : Set ℂ} {z w : ℂ}

theorem Derivatives.compact (hd : Derivatives V G S) (hk : K⊆S) (hc : IsCompact K) :
    ∀ᶠ n in atTop, ∀ y ∈ K, Directional (V n) (G n) y := by
  choose r hr he using fun y : K => hd y (hk y.2)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun y : K => ball (y:ℂ) (r y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr ⟨y,hy⟩)⟩)
  have hh : ∀ᶠ n in atTop, ∀ y ∈ s, ∀ a ∈ ball (y:ℂ) (r y), Directional (V n) (G n) a :=
    s.finite_toSet.eventually_all.mpr fun y _ => he y
  filter_upwards [hh] with n hn y hy
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hs hy)
  exact hn a ha y h

theorem line_bound {B : ℝ}
    (hc : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → Directional v g (z+t*w))
    (hb : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → ‖g (z+t*w)‖ ≤ B) :
    |v (z+w)-v z| ≤ B * ‖w‖ := by
  let f := fun t : ℝ => v (z+t*w)
  have hd : DifferentiableOn ℝ f (Icc 0 1) := fun t ht =>
    (Directional.along v g z w t (hc t ht)).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f (show (0:ℝ)<1 by norm_num)
    hd.continuousOn (hd.mono Ioo_subset_Icc_self)
  have hm := Ioo_subset_Icc_self ht
  change deriv (fun s : ℝ => v (z+s*w)) t = _ at he
  rw [(Directional.along v g z w t (hc t hm)).deriv] at he
  simp only [f,sub_zero,div_one,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero] at he
  rw [←he]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _ hm) (norm_nonneg _)

theorem Directional.sub {v' : ℂ → ℝ} {g' : ℂ → ℂ} (h : Directional v g z)
    (h' : Directional v' g' z) : Directional (v-v') (g-g') z := by
  intro w
  simp only [Pi.sub_apply,sub_mul,Complex.sub_re]
  exact (h w).sub (h' w)

theorem along_segment (hd : Derivatives V G S) (hg : ∀ u ∈ S, Directional v g u)
    (hl : TendstoLocallyUniformlyOn G g atTop S)
    (hs : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → z+t*w ∈ S)
    (hz : Tendsto (fun n => V n z) atTop (𝓝 (v z))) :
    Tendsto (fun n => V n (z+w)) atTop (𝓝 (v (z+w))) := by
  let f := fun t : ℝ => z+t*w
  let K := f '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image (show Continuous f by unfold f;fun_prop)
  have hk : K⊆S := image_subset_iff.mpr (fun t ht => hs t ht)
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hl.mono hk)
  have hm : Tendsto (fun n => (V n-v) (z+w) - (V n-v) z) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hw : 0 < ‖w‖+1 := by positivity
    let B := ε/(‖w‖+1)
    have hB : 0<B := div_pos hε hw
    filter_upwards [hd.compact hk hK,Metric.tendstoUniformlyOn_iff.mp hU B hB] with n h₀ h₁
    have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z+t*w ∈ K := mem_image_of_mem _ ht
    rw [Real.dist_eq,sub_zero]
    refine (line_bound (g:=G n-g) (B:=B)
      (fun t ht => (h₀ _ (hh t ht)).sub (hg _ (hs t ht))) ?_).trans_lt ?_
    · intro t ht
      rw [Pi.sub_apply,←dist_eq_norm,dist_comm]
      exact (h₁ _ (hh t ht)).le
    exact (mul_lt_mul_of_pos_left (lt_add_one ‖w‖) hB).trans_eq (div_mul_cancel₀ _ hw.ne')
  have hr := hm.add ((hz.sub_const (v z)).add_const (v (z+w)))
  simpa [Pi.sub_apply,←add_assoc] using hr

theorem moving (hd : Derivatives V G S) (hb : Bounded G S) (ho : Oscillation G S)
    (hz : z ∈ S) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) {c : ℝ}
    (hc : Tendsto (fun n => V n z) atTop (𝓝 c)) :
    Tendsto (fun n => V n (u n)) atTop (𝓝 c) := by
  obtain ⟨C,hC⟩ := hb z hz
  obtain ⟨r,hr,he⟩ := hd z hz
  obtain ⟨s,hs,hf⟩ := ho z hz 1 one_pos
  have hm : Tendsto (fun n => V n (u n)-V n z) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => (1+C)*‖u n-z‖) atTop (𝓝 0) := by
      simpa using ((hu.sub_const z).norm.const_mul (1+C))
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hC,he,hf,hu.eventually (ball_mem_nhds _ (lt_min hr hs))] with n hn h₀ h₁ h₂
    have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        dist (z+t*(u n-z)) z < min r s := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by
        rw [←dist_eq_norm];exact mem_ball.mp h₂)
    have he' := line_bound (z:=z) (w:=u n-z) (g:=G n) (v:=V n) (B:=1+C) (fun t ht =>
      h₀ _ (mem_ball.mpr (lt_min_iff.mp (hi t ht)).1)) (fun t ht => by
        have hd' := h₁ _ (mem_ball.mpr (lt_min_iff.mp (hi t ht)).2)
        rw [dist_eq_norm] at hd'
        exact (norm_le_norm_sub_add _ _).trans (add_le_add hd'.le hn))
    simpa [Real.norm_eq_abs] using he'
  simpa using hm.add hc

end XXZ.Step70.Fusion.Band.Single
end

