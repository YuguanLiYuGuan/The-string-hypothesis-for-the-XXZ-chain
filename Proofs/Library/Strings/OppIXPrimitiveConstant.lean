import StringsIX.OppIXPrimitiveDirection
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! When two real potentials have the same directional derivatives, the
constant can be chosen separately on the positive and negative halves.
We use the horizontal and vertical real mean value theorems. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


variable {u v : ℂ → ℝ} {a d c : ℂ} {δ : ℝ}

theorem along_line {x : ℝ} (h : Direction u c (a+x*d)) :
    HasDerivAt (fun t : ℝ => u (a+t*d)) (c*d).re x := by
  have h₀ : HasDerivAt (fun t : ℝ => u (a+x*d+t*d)) (c*d).re (x-x) := by
    rw [sub_self]
    exact h d
  have h₁ := h₀.comp_sub_const x x
  refine h₁.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro t
  dsimp only
  rw [ofReal_sub]
  congr 1
  ring

theorem line_constant {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    (hu : ∀ x ∈ J, Direction u 0 (a+x*d)) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    u (a+x*d) = u (a+y*d) := by
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun r : ℝ => u (a+r*d)) 0 t := by
    simpa only [zero_mul,zero_re] using along_line (hu t ht)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv) hx hy

theorem band_constant (hu : ∀ w ∈ band δ, Direction u 0 w)
    {w : ℂ} (hw : w ∈ band δ) : u w = u (origin w.re) := by
  obtain ⟨_,hn,ho,hs,_⟩ := sides hw
  have hδ := lt_of_le_of_lt (abs_nonneg _) hw.2
  have hv : ∀ y ∈ Ioo (-δ) δ, Direction u 0 (w.re+y*I) := by
    intro y hy
    exact hu _ (by simpa [band,abs_lt] using And.intro hw.1 hy)
  have he := line_constant isOpen_Ioo isPreconnected_Ioo hv (abs_lt.mp hw.2)
    (show (0:ℝ) ∈ Ioo (-δ) δ by simp [hδ])
  rw [re_add_im,ofReal_zero,zero_mul,add_zero] at he
  have hx : ∀ x ∈ side w.re, Direction u 0 (0+x*1) := by
    intro x h
    apply hu
    apply hs
    simpa only [mem_reProdIm,mul_one,zero_add,ofReal_re,ofReal_im] using
      And.intro h (show (0:ℝ) ∈ Ioo (-δ) δ by simp [hδ])
  have hside : IsOpen (side w.re) ∧ IsPreconnected (side w.re) := by
    unfold side
    split
    · exact ⟨isOpen_Ioi,isPreconnected_Ioi⟩
    exact ⟨isOpen_Iio,isPreconnected_Iio⟩
  have ha := line_constant hside.1 hside.2 hx (mem_of_mem_nhds hn).1 ho.1
  rw [mul_one,mul_one,zero_add,zero_add] at ha
  have ho' : ((origin w.re).re:ℂ) = origin w.re := by unfold origin; split <;> simp
  rw [ho'] at ha
  exact he.trans ha

theorem band_difference (h : ∀ w ∈ band δ, ∃ c : ℂ, Direction u c w ∧ Direction v c w) :
    ∃ C : Bool → ℝ, ∀ w ∈ band δ, u w = v w + C (decide (0 < w.re)) := by
  let A := fun w => u w - v w
  have hA : ∀ w ∈ band δ, Direction A 0 w := by
    intro w hw
    obtain ⟨c,hu,hv⟩ := h w hw
    simpa only [sub_self] using hu.sub hv
  refine ⟨fun b => A (if b then 1 else -1),?_⟩
  intro w hw
  have e := band_constant hA hw
  rw [← sub_eq_iff_eq_add']
  simpa only [A,origin,decide_eq_true_eq] using e

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.along_line
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.line_constant
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.band_constant
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.band_difference
end XXZ.StringsIX.Resonance.Opp.Primitive
end
