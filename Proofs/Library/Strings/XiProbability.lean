import StringsIX.XiPath
import Mathlib.Topology.Instances.Real.Lemmas

/-! Lemma 5.1. The finite probability law may change with chain length
and with the point of the path. There is no assumption of an analytic
label across the parameter path. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Filter
open scoped Topology
variable {α : Type*} {l : Filter α} [l.NeBot] {s : α → ℝ} {f : α → ℂ}
  {e γ : ℝ}

theorem select (hs : Tendsto s l atTop)
    (hr : Tendsto (fun i => Real.log ‖f i‖ / s i) l (𝓝 e))
    (hc : ∀ᶠ i in l, Close (f i) (Real.exp (-γ*s i))) : Realized γ e := by
  let L := comap s atTop ⊓ comap (fun i => Real.log ‖f i‖ / s i) (𝓝 e) ⊓
    𝓟 {i | Close (f i) (Real.exp (-γ*s i))}
  have hl : l ≤ L := le_inf (le_inf hs.le_comap hr.le_comap) (le_principal_iff.mpr hc)
  haveI : L.NeBot := Filter.NeBot.mono (inferInstance : l.NeBot) hl
  obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto L
  simp only [L,tendsto_inf,tendsto_comap_iff,tendsto_principal] at hu
  exact ⟨s ∘ u,f ∘ u,hu.1.1,hu.1.2,hu.2⟩

theorem simultaneous {p q t : α → ℂ}
    (hs : Tendsto s l atTop) (hg : 0 < γ)
    (hr : Tendsto (fun i => Real.log ‖f i‖ / s i) l (𝓝 e))
    (he : e < 0)
    (hc : ∀ᶠ i in l,
      (p i*(1-f i)-1)*(q i*(1-f i)-1)=t i*f i ∧
      ‖p i-1‖ ≤ Real.exp (-γ*s i) ∧ ‖q i-1‖ ≤ Real.exp (-γ*s i) ∧
      ‖t i-1‖ ≤ Real.exp (-γ*s i)) :
    ∀ᶠ i in l, ‖f i‖ + ‖p i*(1-f i)-1‖ + ‖q i*(1-f i)-1‖ ≤
      42*Real.exp (-γ*s i) := by
  have ha : Tendsto (fun i => Real.exp (-γ*s i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hg) hs)
  have hb : Tendsto (fun i => Real.log ‖f i‖) l atBot := by
    refine (hr.neg_mul_atTop he hs).congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hx := Real.tendsto_exp_atBot.comp hb
  filter_upwards [hc,ha.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
      hx.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi hd hu
  obtain ⟨hid,hp,hq,ht⟩ := hi
  change Real.exp (Real.log ‖f i‖) < 1/2 at hu
  have hn : 0 < ‖f i‖ := (norm_nonneg _).lt_of_ne (by
    intro hz
    rw [← hz, Real.log_zero,Real.exp_zero] at hu
    norm_num at hu)
  rw [Real.exp_log hn] at hu
  have hm : Real.exp (-γ*s i) ≤ 1/2 := by linarith
  have hsmall := (dichotomy hid hp hq ht hm).resolve_right fun hh => by
    have hh' := norm_sub_norm_le (1:ℂ) (f i)
    rw [norm_one] at hh'
    linarith
  have H := Real.exp_pos (-γ*s i)
  nlinarith [side hp hm hsmall,side hq hm hsmall]

#print axioms select
#print axioms simultaneous
end XXZ.StringsIX.Segment
end
