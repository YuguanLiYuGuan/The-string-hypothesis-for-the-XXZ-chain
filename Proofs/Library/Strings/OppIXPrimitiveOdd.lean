import StringsIX.OppIXPrimitiveEdge
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Reflection of the holomorphic function and its primitive on each
component separately. The imaginary part of the spectral variable is
measured relative to the midline. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open scoped ComplexConjugate
variable {F : ℂ → ℂ} {δ : ℝ} {w : ℂ}

theorem reflected (hw : w ∈ band δ) : conj w ∈ band δ := by
  simpa only [band,mem_ofPred_eq,conj_re,conj_im,abs_neg] using hw

theorem frequent_real {A B : ℂ → ℂ} (h : ∀ x : ℝ, x ≠ 0 → A x = B x)
    {x : ℝ} (hx : x ≠ 0) : ∃ᶠ v in 𝓝[≠] (x:ℂ), A v = B v := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact fun he => hv (ofReal_injective he)
  intro hn
  obtain ⟨v,hv,hv'⟩ :=
    ((ht.eventually hn).and ((eventually_ne_nhds hx).filter_mono nhdsWithin_le_nhds)).exists
  exact hv (h v hv')

theorem band_unique {A B : ℂ → ℂ} (ha : DifferentiableOn ℂ A (band δ))
    (hb : DifferentiableOn ℂ B (band δ)) (hm : ∀ x : ℝ, x ≠ 0 → A x = B x)
    (hw : w ∈ band δ) : A w = B w := by
  let U := (fun y : ℝ => w.re + y*I) '' Ioo (-δ) δ
  have hu : IsPreconnected U :=
    isPreconnected_Ioo.image _ (by fun_prop)
  have hs : U ⊆ band δ := by
    rintro _ ⟨y,hy,rfl⟩
    simp only [band,mem_ofPred_eq,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,
      add_im,mul_I_im,zero_add]
    exact ⟨hw.1,abs_lt.mpr hy⟩
  have hδ := lt_of_le_of_lt (abs_nonneg _) hw.2
  have hx : (w.re:ℂ) ∈ U := ⟨0,by simp [hδ],by simp⟩
  have hz : w ∈ U := ⟨w.im,abs_lt.mp hw.2,re_add_im _⟩
  exact ((ha.analyticOnNhd (band_open δ)).mono hs).eqOn_of_preconnected_of_frequently_eq
    ((hb.analyticOnNhd (band_open δ)).mono hs) hu hx (frequent_real hm hw.1) hz

theorem Data.reflect (hf : Data δ F) (hw : w ∈ band δ) : F (conj w) = -conj (F w) := by
  have hd : DifferentiableOn ℂ (conj ∘ F ∘ conj) (band δ) := by
    intro v hv
    apply DifferentiableAt.differentiableWithinAt
    exact differentiableAt_conj_conj_iff.mpr
      (hf.holomorphic.differentiableAt ((band_open δ).mem_nhds (reflected hv)))
  have he : (conj ∘ F ∘ conj) w = (-F) w := by
    apply band_unique hd hf.holomorphic.neg _ hw
    intro x hx
    apply Complex.ext <;> simp [hf.mid x hx]
  simpa only [Function.comp_apply,conj_conj,Pi.neg_apply,map_neg] using congrArg conj he

theorem Data.anti_data (hf : Data δ F) (hδ : 0 < δ) : Data δ (anti F) := by
  refine ⟨fun _ hw => (hf.primitive hw).1.differentiableAt.differentiableWithinAt,?_⟩
  intro x hx
  rw [(hf.primitive (show (x:ℂ) ∈ band δ by simp [band,hx,hδ])).2,profile_mid]

theorem Data.odd (hf : Data δ F) (hw : w ∈ band δ) :
    Primitive.profile F (conj w) = -Primitive.profile F w := by
  have h := hf.anti_data (lt_of_le_of_lt (abs_nonneg _) hw.2)
  rw [← (hf.primitive (reflected hw)).2,← (hf.primitive hw).2,h.reflect hw,neg_re,conj_re]

theorem integrated_odd (hf : Data δ F) (hw : w ∈ band δ) (M : ℕ)
    (t : ℝ) (phaseBit : Bool) :
    integrated M t phaseBit F (conj w) = -integrated M t phaseBit F w := by
  have he := edge_reflect M t phaseBit (conj w)
  rw [conj_conj] at he
  rw [integrated,integrated,edge_reflect,← he,hf.odd hw]
  ring

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.reflected
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.frequent_real
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.band_unique
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.reflect
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.anti_data
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.odd
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.integrated_odd
end XXZ.StringsIX.Resonance.Opp.Primitive
end
