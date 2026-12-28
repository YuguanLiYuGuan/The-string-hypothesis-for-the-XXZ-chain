import StringsIX.OppIXPrimitiveModel
import StringsIX.OppIXPrimitiveOdd

/-! The full gradient at the closest edge, for any prescribed Gibbs
law satisfying the pressure and bulk state assumptions. -/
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
  {c : Model} {b z ν : ℝ}


open XXZ.StringsIX.SplitIX Product.ScalarQuotient

open Prob
variable {periodic : Bool} {a g : ℝ}

theorem sector_size {L N : ℕ} [Nonempty (Sector L N)] : N ≤ L := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Sector L N))
  have h := Finset.card_le_univ i.val
  rwa [i.property,Fintype.card_fin] at h

theorem field_data (hs : c.strip)
    (hf : ∀ L, Fixed periodic L (m L) c.t a g (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t)) :
    Data (Real.pi/c.s) (field hs b z) :=
  strict_data (angle_nonneg c.two_le c.hp) hf (fun _ => sector_size)
    (terminal_sign c.two_le hs.1 c.hp) (terminal_distance c.two_le hs.1 c.hp)
    hu hν hν' ht hz (width_pos c.two_le)

theorem closest_gradient (hs : c.strip)
    (hf : ∀ L, Fixed periodic L (m L) c.t a g (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t)) :
    XXZ.StringsIX.Odd.grad (correction hs b z) c.w = -hs.meanOpp b z ∧
    XXZ.StringsIX.Odd.grad (potential hs b z) c.w = c.jSite - hs.meanOpp b z := by
  have hd := field_data hs hf hν hν' ht hz hu
  exact ⟨(correction_direction hs hd).gradient,(potential_direction hs hd).gradient⟩

theorem closest_normal (hs : c.strip)
    (hf : ∀ L, Fixed periodic L (m L) c.t a g (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t)) :
    HasDerivAt (fun y : ℝ => correction hs b z (c.w+y*I)) (hs.meanOpp b z).im 0 := by
  have hd := field_data hs hf hν hν' ht hz hu
  simpa only [neg_im,neg_neg] using (correction_direction hs hd).vertical

theorem closest_mid (hs : c.strip)
    (hf : ∀ L, Fixed periodic L (m L) c.t a g (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t))
    (hw : c.w.im = Real.pi) :
    (hs.meanOpp b z).re = 0 ∧ correction hs b z c.w = 0 := by
  have hd := field_data hs hf hν hν' ht hz hu
  have he : coordinate c.w = (c.w.re:ℂ) := by
    apply Complex.ext <;> simp [coordinate,hw]
  rw [← field_eq hs,correction_eq,he,profile_mid]
  exact ⟨hd.mid c.w.re c.hw,rfl⟩

theorem logarithmic_gradient_limit (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-I*c.t) ≠ 0) :
    Tendsto (fun x : Sigma (fun L => Sector L (m L)) => c.evaluated q x.1 x.2)
      (large (c.sectorLaw m V b))
      (𝓝 (c.terminalMean b z (XXZ.StringsIX.Odd.grad (potential hs b z) c.w))) := by
  rw [(closest_gradient hs (fun L => (hf L).fixed c.hn) hν (by linarith) ht hz hU).2]
  exact hs.logarithmic_limit hr hf hν hν' ht hz hU hn

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.sector_size
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.field_data
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.closest_gradient
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.closest_normal
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.closest_mid
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.logarithmic_gradient_limit
end XXZ.StringsIX.Resonance.Opp.Primitive
end
