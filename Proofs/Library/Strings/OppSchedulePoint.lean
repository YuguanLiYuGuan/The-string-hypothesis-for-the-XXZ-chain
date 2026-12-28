import StringsIX.OppScheduleCut
import StringsIX.OppIXTemp
import StringsIX.OppUnshift

/-! The integral defining the height at the left edge uses the same
thermal response for both boundary conditions. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Model

open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Segment.Plane.Origin Gibbs.Centered Model
variable [TopologicalSpace T] {d : Schedule T} {z ν : T → ℝ} {r₀ : T}
variable {p : Point} {M : ℕ}
namespace Cut
variable (X : Cut t p M)

theorem pass {s : ℝ} (hs : s ∈ Set.uIcc 0 X.y) :
    vertical X.v s ∈ Twisted.strip M X.side t X.width :=
  pass_segment X.inside hs

theorem continuity (h : Thermal d r₀ t z ν)
    (hc : (∀ r, BergamaschiChen (linkTemperature (d.coupling r) (z r) (Real.cos t))) ∨
      d.coupling = fun _ => 0) :
    ContinuousOn (fun q : T × ℝ => (X.D (d.coupling q.1) (z q.1) q.2).im)
      (Set.univ ×ˢ Set.uIcc 0 X.y) := by
  rintro ⟨r,s⟩ hq
  have hw := X.pass hq.2
  let v := vertical X.v s
  have hv : v.re ≠ 0 := hw.1
  have ha := admissible_width (Nat.succ_pos M) X.sine X.dist hw.2
  rcases hc with hc|hz
  case inr =>
    have hb : uniformBulk 0 (z r) (Real.cos t) := by simpa only [hz] using h.bulk r
    have he := centre_strict_joint X.hi hb ha
      (show 2*v.re ≠ 0 from mul_ne_zero two_ne_zero hv)
    rw [Twisted.recover_point M X.side t v] at he
    let F := fun q : T × ℝ => (vertical X.v q.2,z q.1)
    have hf : Continuous F := Continuous.prodMk (by unfold vertical; fun_prop)
      (h.field.comp continuous_fst)
    rw [hz]
    exact (Complex.continuous_im.continuousAt.comp
      (he.comp (f:=F) (x:=(r,s)) hf.continuousAt)).continuousWithinAt
  have he := centre_temp_strict X.hi (hc r) ha
    (show 2*v.re ≠ 0 from mul_ne_zero two_ne_zero hv)
  rw [Twisted.recover_point M X.side t v] at he
  let F := fun q : T × ℝ => (vertical X.v q.2,d.coupling q.1,z q.1)
  have hf : Continuous F := by
    exact Continuous.prodMk (by unfold vertical; fun_prop)
      ((h.c.comp continuous_fst).prodMk (h.field.comp continuous_fst))
  have he' : ContinuousAt
      (fun q : ℂ × ℝ × ℝ => centre X.hi q.1 q.2.1 (Real.cos t) q.2.2) (F (r,s)) := he
  have hc' := he'.comp (f:=F) (x:=(r,s)) hf.continuousAt
  exact (Complex.continuous_im.continuousAt.comp hc').continuousWithinAt

theorem start_value (h : Thermal d r₀ t z ν) {s : ℝ} (hs : s ∈ Set.uIcc 0 X.y) :
    (X.D (d.coupling r₀) (z r₀) s).im =
      (Origin.insertion (M+1) (anisotropy t) (vertical X.v s)).im := by
  rw [D,h.init,h.begin_field,centre_origin X.hi (scalar_ne (X.pass hs).1 (M+1) t)]

omit [TopologicalSpace T] in
theorem rate_eq (h : Nonempty (Cut t p M)) (d : Schedule T) (z : T → ℝ) (u : T) :
    physicalRate t d z (M+2) u p = h.some.rate (d.coupling u) (z u) := by
  simp only [physicalRate,Nat.add_sub_cancel,dite_eq_left h]

#print axioms continuity
#print axioms start_value
#print axioms rate_eq
end Cut
end XXZ.StringsIX.Resonance.Opp.General
end
