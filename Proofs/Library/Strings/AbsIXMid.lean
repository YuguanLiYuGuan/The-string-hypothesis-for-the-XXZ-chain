import StringsIX.AbsIXActual

/-! Only equality on the real midline almost everywhere is needed in the
odd integral identity. Holomorphy on each side extends this equality to
the strip. These results do not prove the midline input at general field. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

variable {W : ℝ → ℝ}

def MidOdd (c : Model) (b z : ℝ) (W : ℝ → ℝ) :=
  ∀ᵐ x : ℝ ∂volume, returns c b z x = Odd.value ((c.s:ℝ)/2) W x

theorem odd_domain (hs : c.strip) (hw : w ∈ band (Real.pi / c.s)) :
    (((c.s:ℝ)/2:ℝ):ℂ) * w ∈ Odd.strip := by
  have h := to_central.mpr hw
  have hk : (c.onStrip (Primitive.shift Real.pi w) h.1).strip := ⟨hs.1,h.2⟩
  have he := primitive_strip hk
  change (((c.s:ℝ)/2:ℝ):ℂ) * (Primitive.shift Real.pi w-Real.pi*I) ∈ Odd.strip at he
  simpa only [Primitive.shift,add_sub_cancel_right] using he

theorem odd_diff (hs : c.strip) (hW : Integrable W) :
    DifferentiableOn ℂ (Odd.value ((c.s:ℝ)/2) W) (band (Real.pi/c.s)) := by
  have h : DifferentiableOn ℂ (Odd.analyticPrim ((c.s:ℝ)/2) W) (band (Real.pi/c.s)) :=
    fun _ hw => (Odd.analytic_deriv hW (odd_domain hs hw)).differentiableAt.differentiableWithinAt
  apply (h.deriv (band_open _)).congr
  intro v hv
  exact (Odd.analytic_deriv hW (odd_domain hs hv)).deriv.symm

theorem mid_extend {δ : ℝ} (hp : 0 < δ) {F H : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (band δ)) (hh : DifferentiableOn ℂ H (band δ))
    (he : ∀ᵐ x : ℝ ∂volume, F x = H x) :
    EqOn F H (band δ) := by
  let U := {x : ℝ | x ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have hU : MapsTo Complex.ofReal U (band δ) := by
    intro x hx
    exact ⟨hx,by simpa using hp⟩
  have hg : EqOn (F ∘ Complex.ofReal) (H ∘ Complex.ofReal) U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae he) ho
      (hf.continuousOn.comp continuous_ofReal.continuousOn hU)
      (hh.continuousOn.comp continuous_ofReal.continuousOn hU)
  exact fun _ hx => band_unique hf hh (fun x h => hg h) hx

theorem mid_odd_identity (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hW : Integrable W) (ho : MidOdd c b z W) : OddIdentity c b z W := by
  have hs' := c.hs
  have he := mid_extend (show 0 < Real.pi/(c.s:ℝ) by positivity)
    (returns_diff hs hu) (odd_diff hs hW) ho
  intro v hv
  have hh := he (from_central hv)
  rw [returns_on c b z hv] at hh
  exact hh

theorem ae_odd_identity (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hW : Integrable W) (ho : OddAE c b z W) : OddIdentity c b z W := by
  let A := returns c b z ∘ Primitive.coordinate
  let B := Odd.value ((c.s:ℝ)/2) W ∘ Primitive.coordinate
  have hc : Continuous Primitive.coordinate := by unfold Primitive.coordinate; fun_prop
  have hM : MapsTo Primitive.coordinate (central c.s) (band (Real.pi/c.s)) :=
    fun _ h => from_central h
  have hh : A =ᵐ[volume.restrict (central c.s)] B := by
    rw [EventuallyEq,ae_restrict_iff' (open_central _).measurableSet]
    filter_upwards [ho] with v hv hm
    have ha := returns_on c b z hm
    exact ha.trans (hv hm)
  have he : EqOn A B (central c.s) := Measure.eqOn_open_of_ae_eq hh (open_central _)
    ((returns_diff hs hu).continuousOn.comp hc.continuousOn hM)
    ((odd_diff hs hW).continuousOn.comp hc.continuousOn hM)
  intro v hv
  exact (returns_on c b z hv).symm.trans (he hv)

theorem mid_ae (h : OddIdentity c b z W) : MidOdd c b z W := by
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  have hs := c.hs
  have hu : (x:ℂ) ∈ band (Real.pi/c.s) := by
    refine ⟨hx,?_⟩
    rw [ofReal_im,abs_zero]
    positivity
  have hv := to_central.mpr hu
  have he : returns c b z (Primitive.coordinate (Primitive.shift Real.pi x)) =
      Odd.value ((c.s:ℝ)/2) W (Primitive.shift Real.pi x-Real.pi*I) :=
    (returns_on c b z hv).trans (h _ hv)
  simpa only [Primitive.coordinate,Primitive.shift,← sub_eq_add_neg,add_sub_cancel_right] using he

theorem mid_iff (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hW : Integrable W) : MidOdd c b z W ↔ OddAE c b z W :=
  ⟨fun h => odd_ae (mid_odd_identity hs hu hW h),fun h => mid_ae (ae_odd_identity hs hu hW h)⟩

theorem mid_zero (c : Model) (b : ℝ) : MidOdd c b 0 (fun _ => 0) :=
  mid_ae (odd_identity_zero c b)

theorem from_filling {hs : c.strip} (h : Node hs b z ρ) (he : Gap hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) {T l γ : ℝ → ℝ}
    (ht : Integrable T) (hn : ∀ x, 0 ≤ T x) (hl : Measurable l) (hg : Measurable γ)
    (ho : MidOdd c b z (fun x => Odd.W (T x) (l x) (γ x))) :
    Pair hs b z (fun x => Odd.W (T x) (l x) (γ x)) ρ := by
  have hW := Odd.W_integrable ht hn hl hg
  exact absolute_ae h he hu hW ((mid_iff hs hu hW).mp ho)


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.odd_domain
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.odd_diff
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.mid_extend
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.mid_odd_identity
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.ae_odd_identity
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.mid_ae
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.mid_iff
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.mid_zero
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.from_filling
end XXZ.StringsIX.Resonance.Opp.Absolute
end
