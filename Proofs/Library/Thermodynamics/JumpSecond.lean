import XXZ.PhaseFourApplied
/-! Convert the derivative jump in angle into a lower bound for
the symmetric second difference in Δ, first for G, then for every
sufficiently long chain at a fixed step size. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace XXZ.Step70.Poisson
open Arithmetic Angles

def second (F : ℝ → ℝ) (x h : ℝ) := F (x+h)+F (x-h)-2*F x

theorem jump_second {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) {L R : ℝ}
    (hl : HasDerivWithinAt G L (Iio (angleOf x)) (angleOf x))
    (hr : HasDerivWithinAt G R (Ioi (angleOf x)) (angleOf x)) :
    Tendsto (fun h => second (G ∘ angleOf) x h / h) (𝓝[>] (0:ℝ))
      (𝓝 ((R-L) / (π * √(1-x^2)))) := by
  have hd : HasDerivAt angleOf (-(1 / √(1 - x ^ 2)) / π) x :=
    (hasDerivAt_arccos hx.1.ne' hx.2.ne).div_const _
  have hp := hl.comp x (hd.hasDerivWithinAt (s:=Ioo x 1)) (by
    intro y hy;exact div_lt_div_of_pos_right (arccos_lt_arccos hx.1.le hy.1 hy.2.le) pi_pos)
  have hm := hr.comp x (hd.hasDerivWithinAt (s:=Ioo (-1) x)) (by
    intro y hy;exact div_lt_div_of_pos_right (arccos_lt_arccos hy.1.le hy.2 hx.2.le) pi_pos)
  have t₁ : Tendsto (fun h => x+h) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have t₂ : Tendsto (fun h => x-h) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have t₃ : Tendsto (fun h => x+h) (𝓝[>] (0:ℝ)) (𝓝[Ioo x 1] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨t₁,?_⟩
    filter_upwards [self_mem_nhdsWithin, t₁.eventually (gt_mem_nhds hx.2)] with h hh hs
    exact ⟨lt_add_of_pos_right _ hh,hs⟩
  have t₄ : Tendsto (fun h => x-h) (𝓝[>] (0:ℝ)) (𝓝[Ioo (-1) x] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨t₂,?_⟩
    filter_upwards [self_mem_nhdsWithin, t₂.eventually (lt_mem_nhds hx.1)] with h hh hs
    exact ⟨hs,sub_lt_self _ hh⟩
  have h₁ := ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hp).comp t₃
  have h₂ := ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hm).comp t₄
  rw [show (R-L)/(π*√(1-x^2)) = L * (-(1/√(1-x^2))/π) - R * (-(1/√(1-x^2))/π) by
    simp only [div_eq_mul_inv,mul_inv]; ring]
  refine (h₁.sub h₂).congr' ?_
  filter_upwards with h
  simp only [Function.comp_apply,slope_def_field,second,add_sub_cancel_left,
    sub_sub_cancel_left,div_neg]
  ring

theorem finite_jump (ht : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {r s : ℕ} (hs : 0 < s) (he : angleOf x * s = r) (hr : Nat.Coprime r s) :
    ∃ c > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, c*h ≤ second (V n) x h := by
  obtain ⟨_,_,_,_,_,_,L,R,hL,hR,hj,hpos⟩ := jump_at_reduced (angleOf_mem hx) hs he hr
  let C := (R-L) / (π*√(1-x^2))
  have hsq : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hC : 0 < C := div_pos (hj.symm ▸ hpos) (by positivity)
  refine ⟨C/16,by positivity,?_⟩
  have he' : ∀ᶠ h in 𝓝[>] (0:ℝ), h < min (1-x) (x+1) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by
      exact lt_min (by linarith [hx.2]) (by linarith [hx.1])))
  filter_upwards [self_mem_nhdsWithin,he',(jump_second hx hL hR).eventually
    (lt_mem_nhds (show C/2 < C by linarith))] with h hh hi hd
  have hh' : 0 < h := hh
  have hv := (lt_div_iff₀ hh').mp hd
  obtain ⟨hplus,hminus⟩ := lt_min_iff.mp hi
  have h₁ : x+h ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith⟩
  have h₂ : x-h ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith [hx.2]⟩
  have he₁ := ((ht _ (angleOf_mem h₁)).add (ht _ (angleOf_mem h₂))).sub
    ((ht _ (angleOf_mem hx)).const_mul 2)
  filter_upwards [he₁.eventually (lt_mem_nhds hv),eventually_ge_atTop 2] with n hn hn'
  change C/2*h < Gfinite n (angleOf (x+h))+Gfinite n (angleOf (x-h))-
    2*Gfinite n (angleOf x) at hn
  simp only [Gfinite,point_angleOf (Ioo_subset_Icc_self h₁),
    point_angleOf (Ioo_subset_Icc_self h₂),point_angleOf (Ioo_subset_Icc_self hx),
    traceValue_eq hn'] at hn
  by_contra! hbad
  have hm := mul_lt_mul_of_pos_left hbad (lt_of_lt_of_le (by norm_num) (density_mem hn').1)
  unfold second at hm
  linarith only [hn,hm,mul_le_mul_of_nonneg_right (density_mem hn').2
    (show 0 ≤ C/16*h by positivity)]

end XXZ.Step70.Poisson
