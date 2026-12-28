import StringsIX.OppIXPrimitiveRectangle
import StringsIX.OddGradient
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! A holomorphic function whose real part is the vertical integral of
Im f. The hypothesis on Re f along the midline fixes the real integration
constant separately in each component of the strip. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000

open MeasureTheory InnerProductSpace

def band (δ : ℝ) := {z : ℂ | z.re ≠ 0 ∧ |z.im| < δ}
def side (x : ℝ) := if 0 < x then Ioi (0:ℝ) else Iio (0:ℝ)
def origin (x : ℝ) := if 0 < x then (1:ℂ) else -1
def anti (f : ℂ → ℂ) (z : ℂ) := -wedgeIntegral (origin z.re) z f
def profile (f : ℂ → ℂ) (z : ℂ) : ℝ := ∫ t in (0:ℝ)..z.im, (f (z.re + t*I)).im

variable {f : ℂ → ℂ} {δ : ℝ} {z : ℂ}

theorem band_open (δ : ℝ) : IsOpen (band δ) :=
  (isOpen_ne_fun continuous_re continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)

theorem sides (hz : z ∈ band δ) :
    let X := side z.re
    let Y := Ioo (-δ) δ
    OrdConnected X ∧ (X ×ℂ Y) ∈ 𝓝 z ∧ origin z.re ∈ X ×ℂ Y ∧
      X ×ℂ Y ⊆ band δ ∧ ∀ w ∈ X ×ℂ Y, origin w.re = origin z.re := by
  intro X Y
  have hδ := lt_of_le_of_lt (abs_nonneg _) hz.2
  have hi : z.im ∈ Y := abs_lt.mp hz.2
  by_cases h : 0 < z.re
  · have he : X = Ioi 0 := ite_eq_left h
    rw [he]
    refine ⟨ordConnected_Ioi,(isOpen_Ioi.reProdIm isOpen_Ioo).mem_nhds ⟨h,hi⟩,?_,?_,?_⟩
    · simp [origin,h,mem_reProdIm,Y,hδ]
    · exact fun w hw => ⟨(show 0 < w.re from hw.1).ne',abs_lt.mpr hw.2⟩
    intro w hw
    simp only [origin,ite_eq_left (show 0 < w.re from hw.1),ite_eq_left h]
  have hn : z.re < 0 := lt_of_le_of_ne (not_lt.mp h) hz.1
  have he : X = Iio 0 := ite_eq_right h
  rw [he]
  refine ⟨ordConnected_Iio,(isOpen_Iio.reProdIm isOpen_Ioo).mem_nhds ⟨hn,hi⟩,?_,?_,?_⟩
  · simp [origin,h,mem_reProdIm,Y,hδ]
  · exact fun w hw => ⟨(show w.re < 0 from hw.1).ne,abs_lt.mpr hw.2⟩
  intro w hw
  simp only [origin,ite_eq_right (show w.re < 0 from hw.1).not_gt,ite_eq_right h]

theorem anti_deriv (hf : DifferentiableOn ℂ f (band δ)) (hz : z ∈ band δ) :
    HasDerivAt (anti f) (-f z) z := by
  obtain ⟨hx,hu,ho,hs,he⟩ := sides hz
  have h := path_deriv hx ordConnected_Ioo (hf.mono hs) ho hu
  refine h.neg.congr_of_eventuallyEq ?_
  filter_upwards [hu] with w hw
  simp only [anti,he w hw,Pi.neg_apply]

theorem anti_real (hf : DifferentiableOn ℂ f (band δ))
    (hm : ∀ x : ℝ, x ≠ 0 → (f x).re = 0) (hz : z ∈ band δ) :
    (anti f z).re = profile f z := by
  obtain ⟨hx,hu,ho,hs,_⟩ := sides hz
  have hw := mem_of_mem_nhds hu
  have hc := (hf.mono hs).continuousOn
  let b := origin z.re
  have hi : b.im = 0 := by unfold b origin; split <;> simp
  have hr : (∫ t : ℝ in b.re..z.re, f (t+b.im*I)).re = 0 := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (row_integrable hx hc ho.1 hw.1 ho.2)
    have hzero : (∫ _t : ℝ in b.re..z.re, (0:ℝ)) = 0 := by simp
    rw [← Complex.reCLM_apply,← h,← hzero]
    apply intervalIntegral.integral_congr
    intro t ht
    have hb : b.im ∈ Ioo (-δ) δ := ho.2
    have he : (t:ℂ) ∈ band δ := hs ⟨by simpa using hx.uIcc_subset ho.1 hw.1 ht,
      by change (t:ℂ).im ∈ Ioo (-δ) δ; rw [ofReal_im,← hi]; exact hb⟩
    change (f (t+b.im*I)).re = 0
    simp [hi,hm t (by simpa using he.1)]
  have hv := Complex.imCLM.intervalIntegral_comp_comm
    (column_integrable ordConnected_Ioo hc hw.1 ho.2 hw.2)
  change -(wedgeIntegral b z f).re = _
  rw [wedgeIntegral,smul_eq_mul,add_re,hr,zero_add,I_mul_re,neg_neg]
  rw [← Complex.imCLM_apply,← hv]
  change (∫ t in b.im..z.im, (f (z.re + t*I)).im) = _
  rw [hi,profile]

theorem real_direction {F : ℂ → ℂ} {u : ℂ → ℝ} {c : ℂ}
    (hd : HasDerivAt F c z) (he : ∀ᶠ w in 𝓝 z, (F w).re = u w) (v : ℂ) :
    HasDerivAt (fun t : ℝ => u (z+t*v)) (c*v).re 0 := by
  have h : HasDerivAt (fun t : ℂ => z+t*v) v ((0:ℝ):ℂ) := by
    simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const v).const_add z)
  have h' := (hd.comp_of_eq _ h (by simp)).real_of_complex
  refine h'.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => z+t*v) (𝓝 0) (𝓝 z) := by
    simpa [ContinuousAt] using
      (show Continuous (fun t : ℝ => z+t*v) by fun_prop).continuousAt (x := 0)
  exact (ht.eventually he).mono fun _ e => e.symm

theorem real_gradient {F : ℂ → ℂ} {u : ℂ → ℝ} {c : ℂ}
    (hd : HasDerivAt F c z) (he : ∀ᶠ w in 𝓝 z, (F w).re = u w) : XXZ.StringsIX.Odd.grad u z = c := by
  rw [XXZ.StringsIX.Odd.grad,(real_direction hd he 1).deriv,(real_direction hd he I).deriv,mul_one,mul_I_re]
  apply Complex.ext <;> simp

theorem profile_gradient (hf : DifferentiableOn ℂ f (band δ))
    (hm : ∀ x : ℝ, x ≠ 0 → (f x).re = 0) (hz : z ∈ band δ) :
    XXZ.StringsIX.Odd.grad (profile f) z = -f z :=
  real_gradient (anti_deriv hf hz)
    (((band_open δ).eventually_mem hz).mono fun _ hw => anti_real hf hm hw)

theorem profile_harmonic (hf : DifferentiableOn ℂ f (band δ))
    (hm : ∀ x : ℝ, x ≠ 0 → (f x).re = 0) : HarmonicOnNhd (profile f) (band δ) := by
  have ha : DifferentiableOn ℂ (anti f) (band δ) :=
    fun _ hz => (anti_deriv hf hz).differentiableAt.differentiableWithinAt
  intro z hz
  have he : (fun w => (anti f w).re) =ᶠ[𝓝 z] profile f :=
    ((band_open δ).eventually_mem hz).mono fun _ hw => anti_real hf hm hw
  exact (harmonicAt_congr_nhds he).mp ((ha.analyticOnNhd (band_open δ) z hz).harmonicAt_re)


#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.band_open
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.sides
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.anti_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.anti_real
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.real_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.real_gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.profile_gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.profile_harmonic
end XXZ.StringsIX.Resonance.Opp.Primitive
end
