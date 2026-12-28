import StringsIX.OppIXPrimitiveGibbs
import StringsIX.NodeIXTogetherHalf

/-! The derivative of the expression in (abs) at the closest edge,
conditional on the odd return identity. At zero field this condition
is discharged by spin reversal. -/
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

def minusPotential (hs : c.strip) (b z : ℝ) (W : ℝ → ℝ) (w : ℂ) :=
  (physicalHeight w + correction hs b z w)/2 -
    Odd.potential ((c.s:ℝ)/2) W (coordinate w)

def plusPotential (hs : c.strip) (b z : ℝ) (W : ℝ → ℝ) (w : ℂ) :=
  (physicalHeight w - correction hs b z w)/2 -
    Odd.potential ((c.s:ℝ)/2) W (coordinate w)

theorem potentials_sub (hs : c.strip) (b z : ℝ) (W : ℝ → ℝ) (w : ℂ) :
    minusPotential hs b z W w - plusPotential hs b z W w = correction hs b z w := by
  unfold minusPotential plusPotential
  ring

theorem odd_direction (hs : c.strip) {W : ℝ → ℝ} (hw : MeasureTheory.Integrable W) :
    Direction (fun w => Odd.potential ((c.s:ℝ)/2) W (coordinate w))
      (Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*I) / 2) c.w := by
  apply Direction.translate (u := Odd.potential ((c.s:ℝ)/2) W) (a := -((Real.pi:ℂ)*I))
  intro d
  rw [← sub_eq_add_neg,div_mul_eq_mul_div]
  simpa using Odd.directional hw (primitive_strip hs) d

theorem minus_direction (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b z))
    {W : ℝ → ℝ} (hw : MeasureTheory.Integrable W)
    (ho : c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*I)) :
    Direction (minusPotential hs b z W) (target b z c hs) c.w := by
  rw [target_of_odd hs hw ho,Odd.primitive hw (primitive_strip hs)]
  exact (potential_direction hs hd).half.sub (odd_direction hs hw)

theorem plus_direction (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b z))
    {W : ℝ → ℝ} (hw : MeasureTheory.Integrable W)
    (ho : c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*I)) :
    Direction (plusPotential hs b z W) (target b z c hs + hs.meanOpp b z) c.w := by
  rw [← sub_neg_eq_add]
  refine ((minus_direction hs hd hw ho).sub (correction_direction hs hd)).congr
    (Eventually.of_forall ?_)
  intro w
  dsimp only
  rw [← potentials_sub hs b z W w,sub_sub_cancel]

theorem target_gradients (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b z))
    {W : ℝ → ℝ} (hw : MeasureTheory.Integrable W)
    (ho : c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*I)) :
    Odd.grad (minusPotential hs b z W) c.w = target b z c hs ∧
    Odd.grad (plusPotential hs b z W) c.w = target b z c hs + hs.meanOpp b z :=
  ⟨(minus_direction hs hd hw ho).gradient,(plus_direction hs hd hw ho).gradient⟩

theorem zero_direction (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b 0)) :
    Direction (fun w => potential hs b 0 w / 2) (target b 0 c hs) c.w := by
  rw [target_zero]
  exact (potential_direction hs hd).half

theorem logarithmic_minus_limit (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-I*c.t) ≠ 0)
    {W : ℝ → ℝ} (hw : MeasureTheory.Integrable W)
    (ho : c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*I)) :
    Tendsto (fun x : Sigma (fun L => Sector L (m L)) => c.evaluated q x.1 x.2)
      (large (c.sectorLaw m V b)) (𝓝 (Odd.grad (minusPotential hs b z W) c.w)) := by
  have hd := field_data hs (fun L => (hf L).fixed c.hn) hν (by linarith) ht hz hU
  rw [(minus_direction hs hd hw ho).gradient]
  exact hs.logarithmic_limit hr hf hν hν' ht hz hU hn

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.potentials_sub
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.odd_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.minus_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.plus_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.target_gradients
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.zero_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.logarithmic_minus_limit
end XXZ.StringsIX.Resonance.Opp.Primitive
end
