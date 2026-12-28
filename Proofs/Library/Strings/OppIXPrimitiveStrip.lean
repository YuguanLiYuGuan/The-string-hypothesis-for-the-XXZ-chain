import StringsIX.OppIXPrimitiveProfile
import StringsIX.OppIXPrimitiveMid

/-! Pull back the limiting function to the strip centred at y = 0.
There is no rescaling of x or y in this translation. -/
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

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)} {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {M : ℕ} {phaseBit periodic : Bool} {b z ν t a g δ : ℝ}


open XXZ.StringsIX.SplitIX

open InnerProductSpace

def shift (φ : ℝ) (w : ℂ) : ℂ := w + φ * I

def centred (M : ℕ) {t : ℝ} (hi : Product.ScalarQuotient.Interior (M+1) (anisotropy t))
    (phaseBit : Bool) (b z : ℝ) := dLimit M hi b z ∘ shift (Line.phase phaseBit)

/-- Only two properties of the Gibbs limit enter the analytic construction. -/
structure Data (δ : ℝ) (F : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F (band δ)
  mid : ∀ x : ℝ, x ≠ 0 → (F x).re = 0

theorem inside {w : ℂ} :
    shift (Line.phase phaseBit) w ∈ Twisted.domain phaseBit δ ↔ w ∈ band δ := by
  simp [shift,Twisted.domain,band]

theorem shift_deriv (φ : ℝ) (w : ℂ) : HasDerivAt (shift φ) 1 w :=
  (hasDerivAt_id' w).add_const _

theorem strict_data (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    (hδ : 0 < δ) :
    Data δ (centred M (interior_of_strip hp) phaseBit b z) := by
  have th := thermal ht' h hm hp hd hu hν hν' ht hz
  constructor
  · exact th.holomorphic.comp
      (fun w _ => (shift_deriv _ w).differentiableAt.differentiableWithinAt)
      (fun _ hw => inside.mpr hw)
  intro x hx
  have he : (x:ℂ) ∈ band δ := by simp [band,hx,hδ]
  exact midline ht' h hm hp hd hu hν hν' ht hz (inside.mpr he) (by simp [shift])

variable {F : ℂ → ℂ} {w : ℂ}

theorem Data.primitive (h : Data δ F) (hw : w ∈ band δ) :
    HasDerivAt (anti F) (-F w) w ∧ (anti F w).re = profile F w :=
  ⟨anti_deriv h.holomorphic hw,anti_real h.holomorphic h.mid hw⟩

theorem Data.direction (h : Data δ F) (hw : w ∈ band δ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => profile F (w + t*v)) (-F w*v).re 0 :=
  real_direction (h.primitive hw).1
    (((band_open δ).eventually_mem hw).mono fun _ hv => (h.primitive hv).2) v

theorem Data.gradient (h : Data δ F) (hw : w ∈ band δ) :
    XXZ.StringsIX.Odd.grad (profile F) w = -F w :=
  profile_gradient h.holomorphic h.mid hw

theorem Data.harmonic (h : Data δ F) : HarmonicOnNhd (profile F) (band δ) :=
  profile_harmonic h.holomorphic h.mid

theorem Data.vertical (h : Data δ F) (hw : w ∈ band δ) :
    HasDerivAt (fun t : ℝ => profile F (w + t*I)) (F w).im 0 := by
  simpa only [mul_I_re,neg_im,neg_neg] using h.direction hw I

theorem profile_mid (F : ℂ → ℂ) (x : ℝ) : profile F x = 0 := by
  simp [profile]

theorem strict_gradient (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    {w : ℂ} (hw : w ∈ band δ) :
    XXZ.StringsIX.Odd.grad (profile (centred M (interior_of_strip hp) phaseBit b z)) w =
      -dLimit M (interior_of_strip hp) b z (shift (Line.phase phaseBit) w) :=
  (strict_data ht' h hm hp hd hu hν hν' ht hz (lt_of_le_of_lt (abs_nonneg _) hw.2)).gradient hw

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.inside
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.shift_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.strict_data
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.primitive
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.harmonic
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.Data.vertical
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.profile_mid
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.strict_gradient
end XXZ.StringsIX.Resonance.Opp.Primitive
end
