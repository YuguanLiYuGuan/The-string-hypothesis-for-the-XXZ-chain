import StringsIX.OppIXPrimitiveRate
import StringsIX.OppIXPrimitiveSplit

/-! The complete strict-strip pullback of the cylinder rate. The
differential identities hold for a single member of any schedule. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

open XXZ.StringsIX.SplitIX InnerProductSpace
open scoped ComplexConjugate


open Segment.Plane
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} {M : ℕ} {phaseBit : Bool} {t δ : ℝ} {w : ℂ} {p : Segment.Plane.Point}
variable {d : Schedule T} {f : T → ℝ} {r : T}

def rate (M : ℕ) (t : ℝ) (phaseBit : Bool) (d : Schedule T) (f : T → ℝ)
    (r : T) (w : ℂ) :=
  physicalRate t d f (M+2) r
    (cylindrical (2*Twisted.start M t (shift (Line.phase phaseBit) w)))

theorem rate_eq (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hw : w ∈ band δ) (d : Schedule T) (f : T → ℝ) (r : T) :
    rate M t phaseBit d f r w =
      integrated M t phaseBit (centred M (interior_of_strip hp) phaseBit (d.coupling r) (f r)) w := by
  let u := Twisted.start M t (shift (Line.phase phaseBit) w)
  obtain ⟨n,h⟩ := cylinder_lift (cylindrical (2*u)) (w := 2*u) rfl rfl
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  exact rate_lift hp hd hw h d f r

theorem rate_near_strip (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hw : w ∈ band δ) (d : Schedule T) (f : T → ℝ) (r : T) :
    rate M t phaseBit d f r =ᶠ[𝓝 w]
      integrated M t phaseBit (centred M (interior_of_strip hp) phaseBit (d.coupling r) (f r)) :=
  ((band_open _).eventually_mem hw).mono fun _ hv => rate_eq hp hd hv d f r

theorem rate_structure (ht : 0 ≤ t)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (d : Schedule T) (f : T → ℝ) (r : T)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos t)) :
    HarmonicOnNhd (rate M t phaseBit d f r) (band δ) ∧
    ∀ w ∈ band δ, rate M t phaseBit d f r (conj w) = -rate M t phaseBit d f r w := by
  constructor
  · intro v hv
    have hh := all_fields ht hp hd hu (lt_of_le_of_lt (abs_nonneg _) hv.2)
    exact (harmonicAt_congr_nhds (rate_near_strip hp hd hv d f r)).mpr
      (integrated_harmonic hh M t phaseBit v hv)
  intro v hv
  have hh := all_fields ht hp hd hu (lt_of_le_of_lt (abs_nonneg _) hv.2)
  rw [rate_eq hp hd (reflected hv),rate_eq hp hd hv,integrated_odd hh hv]

theorem rate_normal_strip (ht : 0 ≤ t)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    {x : ℝ} (hx : (x:ℂ) ∈ band δ) (d : Schedule T) (f : T → ℝ) (r : T)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos t)) :
    rate M t phaseBit d f r x = 0 ∧
    HasDerivAt (fun y : ℝ => rate M t phaseBit d f r (x+y*I))
      ((centred M (interior_of_strip hp) phaseBit (d.coupling r) (f r) x).im -
        (logDeriv (site M t phaseBit (M+2)) x).im) 0 := by
  have hh := all_fields ht hp hd hu (lt_of_le_of_lt (abs_nonneg _) hx.2)
  refine ⟨(rate_eq hp hd hx d f r).trans (integrated_mid ..),?_⟩
  have ht : Tendsto (fun y : ℝ => (x:ℂ)+y*I) (𝓝 0) (𝓝 (x:ℂ)) := by
    simpa using (show Continuous (fun y : ℝ => (x:ℂ)+y*I) by fun_prop).tendsto 0
  exact (integrated_normal hh hx M t phaseBit).congr_of_eventuallyEq
    (ht.eventually (rate_near_strip hp hd hx d f r))

theorem rate_split (ht : 0 ≤ t)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hw : w ∈ band δ) (d : Schedule T) (f : T → ℝ) (r : T)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos t)) :
    let G := logDeriv (stripBulk M t) (shift (Line.phase phaseBit) w)
    let U := centred M (interior_of_strip hp) phaseBit (d.coupling r) (f r) w
    let J := rate M t phaseBit d f r
    Odd.grad (fun v => edge M t phaseBit 0 v + J v) w = G/2-U ∧
    Odd.grad (fun v => edge M t phaseBit (M+2) v - J v) w = G/2+U := by
  have hh := all_fields ht hp hd hu (lt_of_le_of_lt (abs_nonneg _) hw.2)
  obtain ⟨h₁,h₂⟩ := limit_directions hh hw M t phaseBit
  have he := (rate_near_strip hp hd hw d f r).symm
  intro G U J
  constructor
  · apply Direction.gradient
    exact h₁.congr (he.mono fun v e => congrArg (edge M t phaseBit 0 v + ·) e)
  apply Direction.gradient
  exact h₂.congr (he.mono fun v e => congrArg (edge M t phaseBit (M+2) v - ·) e)

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_eq
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_near_strip
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_structure
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_normal_strip
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_split
end XXZ.StringsIX.Resonance.Opp.Primitive
end
