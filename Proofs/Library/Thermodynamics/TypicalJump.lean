import XXZ.PhaseFourTypicalLimit
import XXZ.PhaseFourJumpSecond
/-! Translate all three points together. For each fixed step one may
choose a centre arbitrarily close to the corner. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace XXZ.Step70.Typical
open Arithmetic Angles Relative Poisson

theorem near_jump (ht : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {r s : ℕ} (hs : 0 < s) (he : angleOf x * s = r) (hr : Nat.Coprime r s) :
    ∃ c > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 x,
      Good y → Good (y+h) → Good (y-h) → ∀ᶠ n in atTop, c*h ≤ second (V n) y h := by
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
  have he (t) (hh : t ∈ Ioo (-1:ℝ) 1) : ContinuousAt (G ∘ angleOf) t :=
    (continuousOn_G.continuousAt (isOpen_Ioo.mem_nhds (angleOf_mem hh))).comp
      (show ContinuousAt angleOf t from (continuous_arccos.div_const _).continuousAt)
  have hn : ContinuousAt (fun y => second (G ∘ angleOf) y h) x :=
    (((he _ h₁).comp (f:=fun y => y+h) (continuousAt_id.add_const h)).add
      ((he _ h₂).comp (f:=fun y => y-h) (continuousAt_id.sub_const h))).sub
        (continuousAt_const.mul (he _ hx))
  filter_upwards [isOpen_Ioo.eventually_mem hx,
    (continuousAt_id.add_const h).eventually (isOpen_Ioo.eventually_mem h₁),
    (continuousAt_id.sub_const h).eventually (isOpen_Ioo.eventually_mem h₂),
    hn.eventually (lt_mem_nhds hv)] with y ha hb hq hy h₀ hp hm
  have he₁ := ((actual ht hb hp).add (actual ht hq hm)).sub ((actual ht ha h₀).const_mul 2)
  filter_upwards [he₁.eventually (lt_mem_nhds hy),eventually_ge_atTop 2] with n hn hn'
  simp only [id_eq,traceValue_eq hn'] at hn
  by_contra! hbad
  have hmul := mul_lt_mul_of_pos_left hbad (lt_of_lt_of_le (by norm_num) (density_mem hn').1)
  unfold second at hmul
  linarith only [hn,hmul,mul_le_mul_of_nonneg_right (density_mem hn').2
    (show 0 ≤ C/16*h by positivity)]

theorem pick {x h : ℝ} {p : ℝ → Prop} (hp : ∀ᶠ y in 𝓝 x, Good y → Good (y+h) →
    Good (y-h) → p y) : ∃ y, p y := by
  have he (t : ℝ) : ∀ᵐ y : ℝ, Good (y+t) :=
    (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae good_ae
  have ha : ∀ᵐ y : ℝ, Good y ∧ Good (y+h) ∧ Good (y-h) := by
    simpa only [sub_eq_add_neg] using good_ae.and ((he h).and (he (-h)))
  obtain ⟨s,hs,hos,hx⟩ := mem_nhds_iff.mp hp
  obtain ⟨y,⟨a,b,c⟩,hy⟩ := (Measure.dense_of_ae ha).exists_mem_open hos ⟨x,hx⟩
  exact ⟨y,hs hy a b c⟩

end XXZ.Step70.Typical
end
