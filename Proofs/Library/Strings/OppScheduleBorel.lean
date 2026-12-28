import StringsIX.OppSchedulePoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The choice in physicalRate has no regularity assumption. A strict
segment picks a unique lift and midline. On one strip integrate the
response up to the varying height. This is the step needed for the
area average in §5.1. -/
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
open Segment.Plane.Origin Set MeasureTheory
variable {p q : Point} {M : ℕ} {b z : ℝ}

namespace Cut
variable (X : Cut t p M)

theorem width_le : X.width ≤ Real.pi/2 := by
  have he := X.dist 1 one_pos (Nat.succ_pos M) (round (t / Real.pi))
  rw [Nat.cast_one,one_mul] at he
  exact he.trans (nearest_pi t).1

theorem same (X Y : Cut t p M) :
    X.side = Y.side ∧ X.n = Y.n ∧ X.w = Y.w := by
  have hs : X.side = Y.side := by
    have h := X.sine 1 one_pos (Nat.succ_pos M)
    have k := Y.sine 1 one_pos (Nat.succ_pos M)
    cases hx : X.side <;> cases hy : Y.side <;>
      simp [hx,hy,Line.phase] at * <;> nlinarith
  have hx := abs_lt.mp (X.inside.2.trans_le X.width_le)
  have hy := abs_lt.mp (Y.inside.2.trans_le Y.width_le)
  unfold Twisted.height at hx hy
  rw [hs] at hx
  have hw := X.lift_eq.symm.trans Y.lift_eq
  have him := congrArg Complex.im hw
  simp at him
  have hxy : ∀ i j : ℤ, i < j → (i:ℝ)*Real.pi + Real.pi ≤ j*Real.pi := by
    intro i j hij
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j by omega)) Real.pi_pos.le
  have hn : X.n = Y.n := by
    rcases lt_trichotomy X.n Y.n with h|h|h
    · linarith [hxy _ _ h,Real.pi_pos]
    · exact h
    · linarith [hxy _ _ h,Real.pi_pos]
  rw [hn] at hw
  exact ⟨hs,hn,add_right_cancel hw⟩

def back (X : Cut t p M) (ζ : ℂ) := ζ-(X.n:ℂ)*(Real.pi:ℂ)*Complex.I
def here := X.back ⁻¹' Twisted.strip M X.side t X.width
theorem here_open : IsOpen X.here :=
  (Twisted.strip_open M X.side t X.width).preimage (by unfold back; fun_prop)
theorem here_mem : Segment.Plane.spectral p ∈ X.here := by
  simpa [here,back,X.lift_eq] using X.inside

def transport (h : Segment.Plane.spectral q ∈ X.here) : Cut t q M where
  w := X.back (Segment.Plane.spectral q)
  n := X.n
  side := X.side
  width := X.width
  lift_eq := (sub_add_cancel ..).symm
  inside := h
  sine := X.sine
  dist := X.dist

def primitive (b z : ℝ) (u : ℂ) :=
  let y := Twisted.height M X.side t u
  ∫ r in (0:ℝ)..y, (centre X.hi (vertical (Origin.center u y) r) b (Real.cos t) z).im

theorem primitive_cont (hc : uniformBulk b z (Real.cos t)) :
    ContinuousOn (X.primitive b z) (Twisted.strip M X.side t X.width) := by
  let S := Twisted.strip M X.side t X.width
  let y (u : S) := Twisted.height M X.side t u
  let pointAt (u : S) (r : ℝ) := vertical (Origin.center u (y u)) (max (min 0 (y u)) (min r (max 0 (y u))))
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hc₁ : Continuous (fun p : S × ℝ => pointAt p.1 p.2) := by
    unfold pointAt vertical Origin.center
    fun_prop
  let f (u : S) (r : ℝ) := (centre X.hi (pointAt u r) b (Real.cos t) z).im
  have he : Continuous (Function.uncurry f) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u,r⟩
    have hw : pointAt u r ∈ Twisted.strip M X.side t X.width := by
      apply pass_segment u.property
      exact ⟨le_max_left ..,max_le (le_trans (min_le_left ..) (le_max_left ..)) (min_le_right ..)⟩
    have hv : (pointAt u r).re ≠ 0 := hw.1
    have ha := admissible_width (Nat.succ_pos M) X.sine X.dist hw.2
    have he := centre_strict_joint X.hi hc ha
      (show 2*(pointAt u r).re ≠ 0 from mul_ne_zero two_ne_zero hv)
    rw [Twisted.recover_point M X.side t (pointAt u r)] at he
    let F (p : S × ℝ) := (pointAt p.1 p.2,z)
    have hf : Continuous F := hc₁.prodMk continuous_const
    exact Complex.continuous_im.continuousAt.comp
      (he.comp (f:=F) (x:=(u,r)) hf.continuousAt)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=f) (a₀:=0) (μ:=volume) he hy).congr ?_
  intro u
  apply intervalIntegral.integral_congr
  intro r hr
  change r ∈ Set.uIcc 0 (y u) at hr
  dsimp only [f,pointAt]
  rw [min_eq_left hr.2,max_eq_right hr.1]

#print axioms same
#print axioms primitive_cont
end Cut
end XXZ.StringsIX.Resonance.Opp.General
end
