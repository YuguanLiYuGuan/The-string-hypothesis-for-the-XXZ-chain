import StringsIX.OppIXMidReflect
import StringsIX.OppIXGeneralStrip

/-! On the midline the two actual fused eigenvalues have equal modulus.
First reverse the finite sum away from Baxter zeros. To keep the same
reflection while passing to a zero, perturb u by a real number. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000
open AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond Selection WithLp

variable {per : Bool} {L N : ℕ} {t b g : ℝ} {u : ℂ}
  {V : Frame L N} {f : Values L N} {a : Coeff L N}
open scoped ComplexConjugate
open XXZ.StringsIX.Segment (HalfPeriod)
variable {δ σ : ℂ} {D : ℕ}
variable {M : ℕ} {phaseBit : Bool}

theorem phase_shift (phaseBit : Bool) :
    HalfPeriod (-((Line.phase phaseBit : ℂ)*I)) (if phaseBit then -1 else 1) := by
  apply HalfPeriod.neg
  cases phaseBit
  · constructor <;> simp [Line.phase]
  constructor <;> simp [Line.phase,sinh_add_pi_mul_I,cosh_add_pi_mul_I]

private theorem mid_regular (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (h : HalfPeriod δ σ) (hm : conj u = u + (M+1:ℕ)*(I*t) + δ)
    (hq : ∀ j ≤ M+1+1, vertex per t b g f a i u j ≠ 0) :
    ‖factor per M L t b g (f i) 0 u‖ = ‖factor per M L t b g (f i) 1 u‖ := by
  have he := (mid_reflection hf i hu h hm).reversal (i:=0) (j:=M+1) (by omega) (by omega)
  rw [factor_sum hf i hu hq M 0 (by omega),factor_sum hf i hu hq M 1 (by omega)]
  simpa only [Nat.zero_add,Nat.one_add,Nat.sub_zero,show M+1+1-(M+1)=1 by omega] using he

private theorem real_approach (u : ℂ) :
    Tendsto (fun x : ℝ => u+x) (𝓝[≠] (0:ℝ)) (𝓝[≠] u) := by
  have ht : Tendsto (fun x : ℝ => u+x) (𝓝 (0:ℝ)) (𝓝 u) := by
    simpa using (show Continuous (fun x : ℝ => u+x) by fun_prop).tendsto 0
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  change u+(x:ℂ) ≠ u
  simpa using hx

theorem mid_norm (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (h : HalfPeriod δ σ) (hm : conj u = u + (M+1:ℕ)*(I*t) + δ) :
    ‖factor per M L t b g (f i) 0 u‖ = ‖factor per M L t b g (f i) 1 u‖ := by
  have ht := (real_approach u).mono_right nhdsWithin_le_nhds
  have hv (k : ℕ) : Tendsto (fun x : ℝ => ‖factor per M L t b g (f i) k (u+x)‖)
      (𝓝[≠] (0:ℝ)) (𝓝 ‖factor per M L t b g (f i) k u‖) :=
    ((spec_analytic hu (hf.analytic i) per M L t b g k).continuousAt.tendsto.comp ht).norm
  refine tendsto_nhds_unique_of_eventuallyEq (hv 0) (hv 1) ?_
  filter_upwards [(real_approach u).eventually (vertex_regular hf i (M+1+1) u),
    ht.eventually (Complex.continuous_re.continuousAt.eventually_ne hu)] with x hq hx
  exact mid_regular hf i hx h (by rw [map_add,hm,conj_ofReal]; ring) hq

theorem midline (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (hm : 2*u.im + ((M+1:ℕ):ℝ)*t = Line.phase phaseBit) :
    ‖factor per M L t b g (f i) 0 u‖ = ‖factor per M L t b g (f i) 1 u‖ := by
  apply mid_norm hf i hu (phase_shift phaseBit)
  apply Complex.ext
  · simp
  simp only [conj_im,add_im,neg_im,mul_im,natCast_re,natCast_im,ofReal_re,ofReal_im,
    I_im,I_re]
  linarith

theorem height_zero (hf : Fixed per L N t b g V f a) (i : Sector L N) (hu : u.re ≠ 0)
    (hm : Twisted.height M phaseBit t u = 0) :
    ‖factor per (M+1) L t b g (f i) 0 u‖ = ‖factor per (M+1) L t b g (f i) 1 u‖ := by
  apply midline (phaseBit:=phaseBit) hf i hu
  unfold Twisted.height at hm
  push_cast
  linarith

theorem strip_midline (hf : Fixed per L N t b g V f a) (i : Sector L N)
    {ζ : ℂ} (hz : ζ.re ≠ 0) (hm : ζ.im = Line.phase phaseBit) (M : ℕ) :
    ‖stripFactor per M L t b g (f i) 0 ζ‖ = ‖stripFactor per M L t b g (f i) 1 ζ‖ := by
  apply height_zero (phaseBit:=phaseBit) hf i (strip_off hz M t)
  simp [Twisted.height,Twisted.start,anisotropy,hm]
  ring

open XXZ.StringsIX.Segment.Plane.Origin (center vertical vertical_re)

theorem at_origin (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (M : ℕ) (phaseBit : Bool) :
    let v := center u (Twisted.height M phaseBit t u)
    ‖factor per (M+1) L t b g (f i) 0 v‖ = ‖factor per (M+1) L t b g (f i) 1 v‖ := by
  intro v
  have hv : v.re ≠ 0 := by simpa [v,center] using hu
  apply height_zero (phaseBit:=phaseBit) hf i hv
  simp [v,center,Twisted.height]
  ring

/-- The pointwise hypotheses in the last conjunct of Origin.Difference. -/
theorem vertical_data (hf : Fixed per L N t b g V f a) (i : Sector L N) (hu : u.re ≠ 0)
    (hm : Twisted.height M phaseBit t u = 0) (y : ℝ) :
    let A := factor per (M+1) L t b g (f i) 0
    let B := factor per (M+1) L t b g (f i) 1
    ‖A u‖ = ‖B u‖ ∧ ∀ s ∈ Set.uIcc 0 y,
      AnalyticAt ℂ A (vertical u s) ∧ AnalyticAt ℂ B (vertical u s) ∧
      (product per (M+1) L t b g (vertical u s) (f i) ≠ 0 →
        A (vertical u s) * B (vertical u s) ≠ 0) := by
  refine ⟨height_zero hf i hu hm,fun s _ => ?_⟩
  have hs : (vertical u s).re ≠ 0 := by rwa [vertical_re]
  refine ⟨spec_analytic hs (hf.analytic i) per (M+1) L t b g 0,
    spec_analytic hs (hf.analytic i) per (M+1) L t b g 1,?_⟩
  rw [product_formula]
  exact fun hp => (div_ne_zero_iff.mp hp).1

#print axioms XXZ.StringsIX.Resonance.Opp.General.phase_shift
#print axioms XXZ.StringsIX.Resonance.Opp.General.mid_norm
#print axioms XXZ.StringsIX.Resonance.Opp.General.midline
#print axioms XXZ.StringsIX.Resonance.Opp.General.height_zero
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_midline
#print axioms XXZ.StringsIX.Resonance.Opp.General.at_origin
#print axioms XXZ.StringsIX.Resonance.Opp.General.vertical_data
end XXZ.StringsIX.Resonance.Opp.General
end
